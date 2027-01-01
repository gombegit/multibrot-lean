# Trivial full parameter fibers

For every integer $d \ge 2$ and every $c\in M_d$, the full parameter fiber
of $c$ is $\{c\}$. In particular, any two distinct parameters in $M_d$
lie on opposite sides of some separation line that avoids both.

## What counts as a separation line

[FullParameterFiber.lean](GeneralMultibrot/FullParameterFiber.lean)
uses the canonical exterior chart. A rational external angle is represented
by a point of finite order on the unit circle. A line consists of either

- two distinct rational rays landing at the same point, including that point, or
- two distinct rational rays and a simple arc joining their distinct landing
  points on the boundary of one interior component. The open arc lies inside
  that component.

The two parameters must lie in different connected components of the
complement of the line. The fiber consists of all parameters of $M_d$ that
cannot be separated from the base point this way. Compare
[Schleicher, Definitions 3.1 and 3.2](https://arxiv.org/pdf/math/9902155#page=9).

## Proof and scope

The [final theorem](GeneralMultibrot/FullFiberFinalCandidate.lean) is
`GeneralMultibrot.FullFiberFinalCandidate.canonicalFullFiber_singleton`.
Its hypotheses are the degree bound and membership in the Multibrot set.

1. [FullFiberCanonicalPair.lean](GeneralMultibrot/FullFiberCanonicalPair.lean)
   fixes the exterior normalization for rational ray pairs.
   [FullFiberSpecializedLeaves.lean](GeneralMultibrot/FullFiberSpecializedLeaves.lean)
   and [FullFiberSpecializedDispatch.lean](GeneralMultibrot/FullFiberSpecializedDispatch.lean)
   specialize the boundary argument to this relation.
2. [FullFiberClosureReduction.lean](GeneralMultibrot/FullFiberClosureReduction.lean)
   uses the countable family of hyperbolic component closures and their
   possible intersections to reduce separation to the repelling case or
   a common closed hyperbolic component.
3. [FullFiberHyperbolicCrosscuts.lean](GeneralMultibrot/FullFiberHyperbolicCrosscuts.lean)
   separates points on a closed component using the disk chart and rational
   parameter rays. [FullFiberAssembly.lean](GeneralMultibrot/FullFiberAssembly.lean)
   uses the identification of the interior from [DensityProof.lean](GeneralMultibrot/DensityProof.lean).
   The final module supplies the boundary lemma.

## Verification

[CheckFullFiber.lean](VERIFY/CheckFullFiber.lean) imports the final module
and derives separation for arbitrary distinct parameters directly from the
singleton theorem. See [the four axiom reports](evidence/fibers/CheckFullFiber.log)
and the [compiled scan](evidence/fibers/ScanProofs.log). Run the checks in
the [README](README.md) to verify the complete dependency chain. The Palomar
configuration on this branch selects density only.
