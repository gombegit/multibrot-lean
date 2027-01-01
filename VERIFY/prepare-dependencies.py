"""Materialize only exact, public manifest-pinned Git commits; never alter an existing checkout."""
import concurrent.futures, json, pathlib, re, subprocess, tempfile
root = pathlib.Path.cwd()
base = root / ".lake" / "packages"
base.mkdir(parents=True, exist_ok=True)
allowed = {
    "mathlib":"leanprover-community/mathlib4", "plausible":"leanprover-community/plausible",
    "LeanSearchClient":"leanprover-community/LeanSearchClient","importGraph":"leanprover-community/import-graph",
    "proofwidgets":"leanprover-community/ProofWidgets4","aesop":"leanprover-community/aesop",
    "Qq":"leanprover-community/quote4","batteries":"leanprover-community/batteries","Cli":"leanprover/lean4-cli"}
entries = json.loads((root / "lake-manifest.json").read_text())["packages"]
if {x["name"] for x in entries} != set(allowed) or len(entries) != len(allowed):
    raise SystemExit("Unexpected dependency inventory; inspect manually.")
def get(p):
    n,u,r = p["name"],p["url"],p["rev"]
    if u.removesuffix(".git") != "https://github.com/"+allowed[n] or not re.fullmatch("[0-9a-f]{40}",r):
        raise ValueError((n,u,r))
    dst = base/n
    def git(*args):
        return subprocess.check_output(["git","-C",str(dst),*args],text=True).strip()
    if dst.exists():
        if git("rev-parse","HEAD") != r or git("status","--porcelain","--untracked-files=no"):
            raise RuntimeError(f"{dst} exists but differs from pinned state; not touching it")
    else:
        final = dst
        with tempfile.TemporaryDirectory(prefix=".fetch-",dir=base) as staging:
            dst = pathlib.Path(staging)/n
            dst.mkdir()
            git("init","--quiet")
            git("remote","add","origin",u)
            git("fetch","--quiet","--depth=1","origin",r)
            git("checkout","--quiet","--detach","FETCH_HEAD")
            if git("rev-parse","HEAD") != r: raise RuntimeError("Wrong HEAD")
            if final.exists(): raise RuntimeError(f"{final} appeared during download")
            dst.rename(final)
        dst = final
    if git("rev-parse","HEAD") != r: raise RuntimeError("Wrong HEAD")
    print(f"{n} {r}",flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as pool: list(pool.map(get,entries))
