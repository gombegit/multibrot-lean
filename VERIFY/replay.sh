#!/usr/bin/env bash
# Replay proof terms from the pinned toolchain. Requires the selected build to be complete.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  reduction)
    mod=GeneralMultibrot.AllDegrees
    names=(GeneralMultibrot.localConnectivity_allDegrees_iff GeneralMultibrot.multibrotSet_eq_nonescape
           GeneralMultibrot.multibrot_zero_locallyConnected GeneralMultibrot.multibrot_one_locallyConnected) ;;
  attracting)
    mod=GeneralMultibrot.ActualParameterCensus
    names=(GeneralMultibrot.ActualParameterCensus.actual_hyperbolic_connectedNeighborhoods
           GeneralMultibrot.ActualParameterCensus.actual_parameter_census
           GeneralMultibrot.ActualParameterCensus.actual_multibrot_lc_of_remaining_classes) ;;
  local-cases)
    mod=GeneralMultibrot.ActualRepellingPairFiniteCutReduction
    names=(GeneralMultibrot.ActualIrrationalNeutralMLC.actual_irrational_neutral_connectedNeighborhoods
           GeneralMultibrot.ActualRepellingPairFiniteCutReduction.actual_bad_repelling_pair
           GeneralMultibrot.ActualRepellingPairFiniteCutReduction.actual_multibrot_lc_of_repelling_finite_cut_separation) ;;
  analytic)
    mod=GeneralMultibrot.SeveralVariables
    names=(GeneralMultibrot.SeveralVariables.analytic_of_diff) ;;
  banach)
    mod=GeneralMultibrot.BanachAnalytic
    names=(GeneralMultibrot.BanachAnalytic.analytic_of_diff) ;;
  mixed)
    mod=GeneralMultibrot.ActualB13MixedTailRetainsPrimitiveWitness
    names=(GeneralMultibrot.ActualNormalizedFilledEnd.actual_marked_mixed_infinite_marked_primitive_or_exact_raw_physical_tower) ;;
  unbounded)
    mod=GeneralMultibrot.ActualUnboundedTailCopyShrinkage
    names=(GeneralMultibrot.ActualUnboundedTailCopyShrinkage.actual_unbounded_satellite_tower_singleton) ;;
  full)
    mod=Solution
    names=(MultibrotDensity.density_of_hyperbolicity_general_exponent MultibrotDensity.density_of_hyperbolicity) ;;
  *) echo 'Usage: bash VERIFY/replay.sh reduction|attracting|local-cases|analytic|banach|mixed|unbounded|full' >&2; exit 2 ;;
esac
if [[ -n "${LEAN_BIN:-}" ]]; then
  export PATH="$LEAN_BIN:$PATH"
elif ! command -v lean >/dev/null; then
  export PATH="${MULTIBROT_TOOLS:-$PWD/.verify-tools}/lean-4.37.1-linux/bin:$PATH"
fi
lean --version | grep '4\.37\.1,.*6be762c4573d467cf3159beda61a8e74cc269a36'
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" LEAN_ABORT_ON_PANIC=1
mkdir -p verification-runs
out=$(mktemp -d "$PWD/verification-runs/$1-replay-XXXXXXXX")
exec > >(tee "$out/replay.log") 2>&1
clean_export() {
  code=$?
  echo "$code" > "$out/exit-code.txt"
  if [[ "${REPLAY_RETAIN:-0}" != 1 ]]; then
    rm -f "$out/proof.ndjson" "$out/proof.ndjson.zst" "$out/challenge.ndjson" "$out/nanoda.json" "$out/ProofExport.olean" "$out/ProofExport.c" "$out/proofexport"
  fi
  exit "$code"
}
trap clean_export EXIT
printf 'Scope %s\n' "$1"
printf 'Declaration %s\n' "${names[@]}"
lake --no-ansi build "+$mod:olean"
decls=(Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice
       Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
       Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
       List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
# The two isolated statements are exported separately from the solution.
# The comparison also checks the solution proof terms in verified mode.
if [[ "$1" == full ]]; then
  lake --no-ansi build +Challenge:olean
  lake env leanexport Challenge -- "${decls[@]}" > "$out/challenge.ndjson"
  sha256sum "$out/challenge.ndjson"
fi
# The optional front end maps the private proof data of every local module
# but omits run-time IR. It uses the same LeanExport.dumpEnv implementation.
exporter=leanexport
if [[ "${REPLAY_PROOF_ONLY:-0}" == 1 ]]; then
  echo "Using LeanExport.dumpEnv with local .olean parts and no local executable IR"
  lean -o "$out/ProofExport.olean" -c "$out/ProofExport.c" VERIFY/ProofExport.lean
  leanc -O2 -o "$out/proofexport" "$out/ProofExport.c" -lLeanExport
  exporter="$out/proofexport"
fi
export REPLAY_STREAM="${REPLAY_STREAM:-0}"
if [[ "$REPLAY_STREAM" == 1 ]]; then
  lake env "$exporter" "$mod" -- "${decls[@]}" | zstd -T1 -2 -q -o "$out/proof.ndjson.zst"
else
  lake env "$exporter" "$mod" -- "${decls[@]}" > "$out/proof.ndjson"
fi
cd "$out"
read_export() {
  if [[ "$REPLAY_STREAM" == 1 ]]; then
    zstd -qdc proof.ndjson.zst
  else
    cat proof.ndjson
  fi
}
read_export | sha256sum | sed 's/  -$/  proof.ndjson/'
read_export | wc -lc
python3 - "${names[@]}" <<'PY'
import json, pathlib,sys,os,subprocess
stream = os.environ["REPLAY_STREAM"] == "1"
path = pathlib.Path("proof.ndjson").resolve()
# Reject a missing declaration even if the export tool skipped it.
names = set(sys.argv[1:])
seen = {0: ""}
pending = set(names)
if stream:
    proc = subprocess.Popen(["zstd", "-qdc", str(path)+".zst"],stdout=subprocess.PIPE,text=True)
with (proc.stdout if stream else path.open()) as f:
    for line in f:
        if not (line.startswith('{"in":') or line.startswith('{"thm":')): continue
        rec = json.loads(line)
        if "str" in rec and "in" in rec:
            prefix = seen.get(rec["str"]["pre"],"")
            seen[rec["in"]] = (prefix+"." if prefix else "")+rec["str"]["str"]
        if "thm" in rec:
            pending.discard(seen.get(rec["thm"]["name"]))
if stream and proc.wait(): raise SystemExit("Failed to decompress proof")
if pending: raise SystemExit("Missing exported theorems: "+str(sorted(pending)))
pathlib.Path("nanoda.json").write_text(json.dumps(dict(use_stdin=stream, export_file_path=None if stream else str(path),
    permitted_axioms=["propext","Quot.sound","Classical.choice"],
    unpermitted_axiom_hard_error=True,num_threads=2,nat_extension=True,string_extension=True)))
PY
if [[ "$REPLAY_STREAM" == 1 ]]; then
  read_export | leanchecker --silent --from-export /dev/stdin
else
  leanchecker --silent --from-export proof.ndjson
fi
echo 'PASS leanchecker'
check_export() {
  local proof="$1" decl
  if [[ "$mod" == Solution ]]; then
    con-ron --verified --jobs="${LEAN_NUM_THREADS}" --compare challenge.ndjson "$proof" 2>&1 | tee con-ron.log
    for decl in "${names[@]}"; do
      grep -Fqx "con-ron: theorem $decl justified by the solution" con-ron.log
    done
  else
    con-ron --verified --jobs="${LEAN_NUM_THREADS}" "$proof"
  fi
}
if [[ "$REPLAY_STREAM" == 1 ]]; then
  # con-ron requires a seekable file. Only this stage needs the uncompressed data.
  (
    plain=$(mktemp -d "${REPLAY_WORKDIR:-${TMPDIR:-/tmp}}/multibrot.XXXXXXXX")
    trap 'rm -f "$plain/proof.ndjson"; rmdir "$plain"' EXIT
    read_export > "$plain/proof.ndjson"
    check_export "$plain/proof.ndjson"
  )
else
  check_export proof.ndjson
fi
echo 'PASS con-ron'
if [[ "$REPLAY_STREAM" == 1 ]]; then
  read_export | nanoda_bin nanoda.json
else
  nanoda_bin nanoda.json
fi
echo 'PASS NanoDa'
