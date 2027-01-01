# Palomar scope for this branch

The [Comparator configuration](comparator.json) selects two density
declarations in [Solution.lean](Solution.lean).

| Declaration in the comparison | Mathematical scope |
| --- | --- |
| `MultibrotDensity.density_of_hyperbolicity_general_exponent` | Unicritical polynomials of every integer degree at least two |
| `MultibrotDensity.density_of_hyperbolicity` | The quadratic Mandelbrot set |

Both conclusions say that parameters with an attracting cycle are dense
in the corresponding nonescape locus. A positive period and derivative
of modulus less than one are required. [Challenge.lean](Challenge.lean)
expresses these conditions using only Mathlib, with the two comparison
placeholders. Solution imports the density development and supplies the
proofs. Neither theorem depends on the fiber extension. The separate
[fiber result](FIBERS.md) is not part of this comparison.

## Correspondence and context

See [DENSITY.md](DENSITY.md) for the argument. The [Formal Conjectures
file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Mandelbrot.lean)
states these two questions. The wrappers use a distinct namespace and
expand the definitions. [Schleicher, Corollary 3.6](https://arxiv.org/pdf/math/9902155#page=11)
gives the classical implication from local connectivity. Our formal proof
uses both local connectivity and an explicit rigidity lemma derived from
the earlier proof. The identification of the whole interior is essential
because approximation on the boundary alone would miss a hypothetical
nonhyperbolic component.

## Evidence and submission

[Local type comparison](evidence/density/CompareTypes.log),
[general theorem](evidence/density/CheckSolution.log) and
[quadratic theorem](evidence/density/CheckAllDegrees.log) record the
checks for the new targets. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. The metadata in
[formalization.yaml](formalization.yaml) describes the scope and the
[human and AI roles](CONTRIBUTIONS.md). Older files directly under
`evidence/` document the local connectivity project only.

Use the full 40-character commit ID of a published revision containing
these targets and the configuration path `comparator.json`. Density is
a separate result from the local connectivity entry. Do not use a local
connectivity ID for density. The local checks do not establish a registry
outcome.
