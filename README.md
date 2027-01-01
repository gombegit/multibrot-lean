# Hyperbolicity and parameter fibers of Multibrot sets

For $f_c(z)=z^d+c$ with $d \ge 2$, write $M_d$ for the set of complex
parameters for which the orbit of zero stays bounded. This branch
contains two results in Lean 4.37.1. Both include the Mandelbrot set at $d=2$.

| Result | What it says | Source | Local checks |
| --- | --- | --- | --- |
| [Density of hyperbolicity](DENSITY.md) | Every neighborhood of a point of $M_d$ contains a parameter with an attracting cycle. | [DensityProof.lean](GeneralMultibrot/DensityProof.lean) | [15 axiom reports](evidence/density/CheckDensity.log) · [compiled declarations](evidence/density/ScanProofs.log) |
| [Triviality of full fibers](FIBERS.md) | Each pair of distinct parameters in $M_d$ can be separated by rational rays, with an interior arc when needed. | [FullFiberFinalCandidate.lean](GeneralMultibrot/FullFiberFinalCandidate.lean) | [4 axiom reports](evidence/fibers/CheckFullFiber.log) · [compiled declarations](evidence/fibers/ScanProofs.log) |

## How the results fit together

[Schleicher, Corollary 3.6](https://arxiv.org/pdf/math/9902155#page=11)
relates local connectivity, singleton fibers and density of hyperbolicity.
The Lean proofs here draw on the [earlier local connectivity development](https://github.com/gombegit/multibrot-lean/tree/b4f2547edcda1cade9055abbab00c50b564c3471).
The density proof uses its boundary rigidity argument. The fiber proof uses
the identification of the interior with the hyperbolic locus from the density
proof, alongside a separate rigidity argument for rational ray pairs.
Neither theorem has a local connectivity assumption.

## Reproduce the checks

On Linux, from the repository root, run

```bash
python3 VERIFY/preflight.py
bash VERIFY/density.sh
```

The [GitHub Actions workflow](.github/workflows/density.yml) runs on pushes to
the `density` branch. It builds both theorem modules. It then checks their
statements and allowed axioms in separate Lean files. Run `bash VERIFY/run.sh`
for the broader base-project checks and a scan of the compiled proof modules.
The scripts use the pinned Lean release and Mathlib revision in this repository.

The local record uses the existing compiled base and newly compiled extension
modules. [Challenge](Challenge.lean), [Solution](Solution.lean) and
[comparator.json](comparator.json) on this branch select the general and
quadratic **density** statements. The [type comparison](evidence/density/CompareTypes.log)
is a local kernel check of the types. See [the registration scope](PALOMAR.md).
No Palomar acceptance, independent kernel replay of these extensions or
independent human review is claimed.

## Authorship, automation and sources

**gombegit** is the human initiator and maintainer. AI systems produced the
mathematical exposition and Lean development for both extensions, building
on the credited works. See [contributions](CONTRIBUTIONS.md),
[the base project's sources](SOURCES.md), [ported code](ported/CHANGES.md)
and the [Apache 2.0 license](LICENSE).

## 日本語

次数2以上のすべてのマルチブロ集合について、双曲性の稠密性と
各パラメータのファイバーが一点になることを扱います。上の表から
それぞれの定理と検査記録を確認できます。公開名義と AI の役割は
[貢献の記録](CONTRIBUTIONS.md)にまとめています。
