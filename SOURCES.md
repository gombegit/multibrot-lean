# Sources for the base local connectivity proof

For the additional statements, see [density](DENSITY.md), [full fibers](FIBERS.md)
and [the contribution record](CONTRIBUTIONS.md).

The theorem concerns local connectivity at every parameter of every Multibrot set.
This document records provenance and scope. It offers no claim of priority.
It describes the intended uses of sources without certifying that the current
proofs implement every argument in them.

## Statement and quadratic development

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Mandelbrot.lean)
uses a critical orbit that does not tend to infinity. Compare
[Base](GeneralMultibrot/Base.lean), [LowDegree](GeneralMultibrot/LowDegree.lean)
and [AllDegrees](GeneralMultibrot/AllDegrees.lean). At exponent zero the orbit
is constant after its first step. At exponent one the only bounded orbit of zero
has parameter zero. The elementary cases justify quantification over all natural
exponents. The case $d \ge 2$ is proved in the [main development](GeneralMultibrot.lean).

[Kaarel Kurik's quadratic formalization](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296)
has [a Palomar record for the Mandelbrot set](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1).
That record covers degree two. The present code adapts material including
[the continuum argument](GeneralMultibrot/ContinuumBadSet.lean) and
[the weighted maximum argument](GeneralMultibrot/ActualPrimitiveWeightedQuotientMaximum.lean).
The degree-dependent argument concludes in the [final case split](GeneralMultibrot/ActualGeneralMultibrotLocalConnectedDirect.lean).
The [dependency record](ported/CHANGES.md) covers Tau Ceti, NoWanderingDomains
and Carleson. The underlying sources include Mathlib and the cited authors'
earlier work.

## Parameter plane and dynamical plane

- Dierk Schleicher, [On Fibers and Local Connectivity of Mandelbrot and Multibrot Sets](https://arxiv.org/abs/math/9902155), addresses Misiurewicz parameters and hyperbolic component boundaries. Related work on [fibers and renormalization](https://arxiv.org/abs/math/9902156) supplies context for [rational fibers](GeneralMultibrot/ActualRationalFibers.lean).
- Avila, Kahn, Lyubich and Shen, [Combinatorial rigidity for unicritical polynomials](https://arxiv.org/abs/math/0507240), establish rigidity and parameter local connectivity under at most finite renormalizability and repelling periodic points. The intended result here must also handle infinitely renormalizable parameters. See [the recurrent branch](GeneralMultibrot/ActualAKLSRecurrentOriginalPlane.lean).
- Kahn and Lyubich, [Local connectivity of Julia sets for unicritical polynomials](https://arxiv.org/abs/math/0505194), concern the dynamical plane. A claim about Julia sets alone does not establish a claim about the parameter locus.
- [Rational Parameter Rays of The Multibrot Sets](https://arxiv.org/abs/1410.6729) is cited in the [portrait analysis](GeneralMultibrot/ActualNeutralPrimitivePortrait.lean).

## Infinitely renormalizable parameters

The initial manuscript and code cite Manvir Jaswal's [preprints](https://hexagonmath.org/users/user_1551e047-7e62-41ba-8e1c-43a5bdf2acbd).
The quadratic papers on primitive copies (2612.06496v1) and satellite nests
with unbounded denominators (2612.06501v1) address different subcases.
Nearly neutral cycles of unicritical polynomials (2612.06494v1) concerns
multiplier estimates. Their existence does not certify this port.

The code also explicitly cites Jaswal's [degree-general primitive-copy preprint](https://doi.org/10.5281/zenodo.25428419)
in [ActualPrimitiveGlobalLinkedGraphUpperCore](GeneralMultibrot/ActualPrimitiveGlobalLinkedGraphUpperCore.lean).
Its abstract treats parameters in infinitely many primitive copies, including
intervening satellite copies. That hypothesis leaves open the need to address
other itineraries in an all-parameter proof. The project separates
[the primitive branch](GeneralMultibrot/ActualPrimitiveStandaloneActualGeneratorRigidity.lean),
[unbounded satellite tails](GeneralMultibrot/ActualUnboundedTailCopyShrinkage.lean)
and [the bounded branch](GeneralMultibrot/ActualH4BalancedRawTailDirectRigidity.lean).
Lean has checked all three branches. Their correspondence with the
unpublished manuscript has not been independently reviewed.

Section 8, page 23 of Jaswal's [The Mandelbrot set is locally connected](https://hexagonmath.org/pdf/2612.06189v1#page=23)
asks specifically about the higher-degree case with a tail of satellite
levels and unbounded relative periods. The proof in
[ActualUnboundedTailCopyShrinkage](GeneralMultibrot/ActualUnboundedTailCopyShrinkage.lean)
needs both the shrinking estimates and the construction of the prescribed tower
for any pair to which the argument is applied. The cited question is evidence
of the distinction between cases at the time of writing. It does not establish
the current priority or validity of the proposed proof.

The input included a separate AI-generated mathematical draft. It is archived
outside this repository in the handover bundle. Its statements about
internal review have not been independently corroborated. The exact role of
each cited estimate and the correspondence with the final Lean code still
need review before registration.
