# Source credits and changes in the V3 input

The following comparisons concern the original V3 input, before any later compatibility edits. The licence files in this directory accompany the named third-party sources. They do not set the licence for the entire project.

## The quadratic development and its ports

The source headers in `GeneralMultibrot/` identify adaptations of Kaarel Kurik's [mandelbrot-mlc at commit 1927e00d](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296), including changes to support the family of degrees in this project. See `LICENSE-Kurik-Apache-2.0`.

The upstream [porting record](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/ported/CHANGES.md) documents changes made for the quadratic development. The selected sources originated in [NoWanderingDomains](https://github.com/will1491/no-wandering-domains) and [Carleson](https://github.com/fpvandoorn/carleson). See `LICENSE-NoWanderingDomains` and `LICENSE-Carleson` and the author credits in each source file.

Of the 147 Lean files in the V3 `ported/` directory, 146 matched the Git blobs at the corresponding paths under that commit's `lean/ported/`. In `Carleson/ToMathlib/MeasureTheory/Measure/NoAtoms/Basics.lean` the local version names the previously anonymous instance `instSupSetPFun`.

## Tau Ceti

The directory `GeneralMultibrot/TauCeti/` contains selected material from [Tau Ceti at commit d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). Its upstream licence is included as `LICENSE-TauCeti`. The project places the imports under `GeneralMultibrot.TauCeti` and restores `autoImplicit true` in some modules.

After reversing those prefix and option changes, 573 of the 575 Lean files in that V3 directory matched the corresponding upstream Git blobs. The two remaining files divide the upstream `Analysis/Complex/Conformal/Caratheodory.lean` into `CaratheodoryContinuity.lean` and `Caratheodory.lean` with adjusted headers and imports.

The comparison describes source provenance. It does not verify the mathematics. For publication, retain the file-level credits and document any additional changes made during the current port.

## Changes in the Lean 4.37.1 port

The working tree retains the imports needed by the public root and adds an
all-degrees equivalence. The handover excludes 138 unrelated Lean sources from
the proposed repository and records the filenames separately. Version-specific
proof repairs include explicit conversions to continuous maps and ring
homomorphisms, renamed analysis and algebra declarations, new imports, and
changes to finite-measure side conditions in the Lp API. At exponent zero the
new MemLp predicate imposes a support condition. Where the old estimate alone
is available the port states the finite norm estimate separately and supplies
the nonzero-exponent argument at its use. The two target statements are
specified independently in Challenge.lean.

The 575 Tau Ceti modules and 147 modules in the other two ported trees
carry notices of modification. Additional changed modules containing
upstream credits also carry notices. Existing source credits and the
four upstream license files are retained.

Historical headers describing a private development, a reference checkout
or source-only status refer to earlier drafts. The reference license for
the quadratic adaptations is [Kurik's Apache 2.0 license](LICENSE-Kurik-Apache-2.0).
The reference in `RigidityWeyl.lean` refers to the
[NoWanderingDomains license](LICENSE-NoWanderingDomains).
The [current verification record](../evidence/checks.log) describes the
revised public sources.

## Interpretive repairs

The following changes required reading the surrounding proofs and call sites.
They are particularly relevant to reviewing fidelity to the original draft.
Module names below refer to files in `GeneralMultibrot/`.

- `ActualB13MappedAccessMeridian` uses a punctured ball where the set
  difference operator was missing. `ActualDLRawSpiralZeroExclusion` expands
  an undefined `TK` to the difference of the two sets. The two missing
  differences in `ActualB13H4ActualSelectedContactWords` remove the image
  of a compact set from its ambient domain.
- `ActualSatelliteSelectedLiftClosed` restores the set image in the statement
  of an inclusion. `ActualPrimitiveRelativeMarkedQCLift` supplies the tangent
  condition by applying the lift lemma with the endpoint condition.
- In `ActualPrimitiveEligibleNormalizedHybridRoom` and its Full variant
  the specified cap uses the inverse map. In
  `ActualB13LiteralLagMarkedWidthComparison` each inequality has its own
  quantifier before the two inequalities are combined.
- `ActualB13ShiftedModelTowerExactAnchor` transports a specified point along
  an equality of indices. The two downstream statements are preserved.
  `ActualALGlobalCanonicalStarDictionary` now tracks the provenance of the
  constructed data and recovers the earlier existence statement.
- `ActualB13CompleteRecordAtFixedLag` renames a field from `rec` to
  `selection` to avoid a clash with a generated recursor.

New auxiliary proofs in `SeveralVariables`, `BanachAnalytic` and
`CompactFilter` cover differentiability on complex normed spaces,
Banach-space-valued analytic expansions and a compactness argument for
general filters. Formal checking applies to these revised statements.
It does not certify every interpretation of the draft.
