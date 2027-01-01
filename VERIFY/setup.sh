set -Eeuo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd -P)"
LOGS="$(mktemp -d -p "$(mkdir -p verification-runs && realpath verification-runs)" "$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")"
echo "Logs in $LOGS"
exec > >(tee "$LOGS/run.log") 2>&1
trap 'code=$?; printf "%s\n" "$code" > "$LOGS/exit-code.txt"; exit "$code"' EXIT
[[ $(cat lean-toolchain) == leanprover/lean4:v4.37.1 ]]
tools="${MULTIBROT_TOOLS:-$ROOT/.verify-tools}"
if [[ -n "${LEAN_BIN:-}" ]]; then
  export PATH="$LEAN_BIN:$PATH"
elif ! command -v lean >/dev/null; then
  [[ $(uname -sm) == "Linux x86_64" ]] || { echo "Install the pinned Lean toolchain first."; exit 2; }
  mkdir -p "$tools"
  release=lean-4.37.1-linux
  if [[ ! -x "$tools/$release/bin/lean" ]]; then
    file="$tools/$release.tar.zst"
    curl -fLsS --retry 3 -o "$file" "https://github.com/leanprover/lean4/releases/download/v4.37.1/$release.tar.zst"
    printf '%s  %s\n' dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1 "$file" | sha256sum -c -
    tar --zstd -xf "$file" -C "$tools"
  fi
  export PATH="$tools/$release/bin:$PATH"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version | tee "$LOGS/lean-version.txt"
grep -q '4\.37\.1,.*6be762c4573d467cf3159beda61a8e74cc269a36' "$LOGS/lean-version.txt"
lake --version
python3 VERIFY/prepare-dependencies.py | tee "$LOGS/dependencies.txt"
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf ]]
cmp lean-toolchain .lake/packages/mathlib/lean-toolchain
lake exe cache get Mathlib
audit() {
  local source="VERIFY/$1.lean" report="$LOGS/$1.log"
  lake env lean -DautoImplicit=false "$source" | tee "$report"
  python3 VERIFY/check-axioms.py "$source" "$report"
}
