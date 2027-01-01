# Density of hyperbolicity in the unicritical family

Fix an integer $d \ge 2$. For $f_c(z)=z^d+c$, let $M_d$ be the set of complex
parameters for which the orbit of zero is bounded. Let $H_d$ consist of
parameters for which some point $z$ satisfies $f_c^m(z)=z$ and
$|(f_c^m)'(z)|<1$ for some positive integer $m$.

The two conclusions are
$$\operatorname{int}(M_d)=H_d,\qquad M_d\subseteq\overline{H_d}.$$
Thus every neighborhood of every parameter in $M_d$ contains a parameter
with an attracting cycle. Degree two gives the Mandelbrot set. The scope is
this one-parameter family in each degree.

## Lean statements

[DensityProof.lean](GeneralMultibrot/DensityProof.lean) proves the following.

- `GeneralMultibrot.interior_multibrotSet_eq_hyperbolicLocus`
- `Mandelbrot.density_of_hyperbolicity_general_exponent`
- `Mandelbrot.density_of_hyperbolicity`

The second and third statements follow the [Formal Conjectures benchmarks](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Mandelbrot.lean).
[DensityBenchmarkDefinitions.lean](GeneralMultibrot/DensityBenchmarkDefinitions.lean)
retains the attribution for the definitions reproduced under Apache-2.0.
[DensityBenchmarkAdapter.lean](GeneralMultibrot/DensityBenchmarkAdapter.lean)
identifies nonescape with a bounded critical orbit and relates the derivative
test to the cycle multiplier. The [independent type check](VERIFY/CheckDensity.lean)
also spells out the orbit and attracting-cycle predicates directly.

## Proof outline

1. The base project gives approximation by centers on the parameter boundary.
   [DensityBoundaryCenters.lean](GeneralMultibrot/DensityBoundaryCenters.lean)
   derives approximation by parameters with an attracting cycle.
2. [DensityHyperbolicComponents.lean](GeneralMultibrot/DensityHyperbolicComponents.lean)
   identifies every hyperbolic component with an entire component of the interior.
   Suppose an interior parameter has no attracting cycle and consider its
   interior component. Its boundary is uncountable.
3. [DensityContactCountable.lean](GeneralMultibrot/DensityContactCountable.lean)
   controls contacts with nonrepelling parameters. After discarding the
   countable exceptional sets, choose two distinct boundary parameters
   with all periodic points repelling and infinite critical orbit.
4. [DensityFiniteCutInterior.lean](GeneralMultibrot/DensityFiniteCutInterior.lean)
   shows that the finite cuts used in the base development cannot distinguish
   these two points. [DensityBoundaryRigidity.lean](GeneralMultibrot/DensityBoundaryRigidity.lean)
   extracts the boundary rigidity argument from the local connectivity proof.
   It forces the points to be equal.
5. [DensityReduction.lean](GeneralMultibrot/DensityReduction.lean) formalizes
   this contradiction. The final proof supplies both local connectivity and
   rigidity, leaving only the degree bound in the density theorem.

## Verification

Base commit [b4f2547](https://github.com/gombegit/multibrot-lean/commit/b4f2547edcda1cade9055abbab00c50b564c3471).
The local check used Lean 4.37.1, the manifest-pinned dependencies and existing
compiled modules of the matching base. All eleven extension modules were compiled
from source. A separate Lean invocation imported the results and checked the
expanded type and [15 axiom reports](evidence/density/CheckDensity.log). The
[compiled module scan](evidence/density/ScanProofs.log) covered the eleven new
modules. This evidence is local. Check the Actions run for the exact branch
commit to see the outcome on a fresh runner.

From the repository root on Linux, run

```bash
python3 VERIFY/preflight.py
bash VERIFY/density.sh
```

The [branch workflow](.github/workflows/density.yml) runs on pushes to the
`density` branch. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. The [comparison targets](PALOMAR.md) expand the benchmark
definitions under the namespace `MultibrotDensity`. The root metadata
covers density. The local connectivity evidence predates both extensions.

## Provenance

AI systems wrote the mathematical exposition and Lean proofs for this
extension. The human project initiator requested this direction and directed
the work. The base project's [source credits](SOURCES.md) and
[Apache-2.0 license](LICENSE) apply. No claim of priority or external
endorsement is made.
