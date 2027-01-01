/-
Private general-degree Multibrot.
Complete exact finite topological count in a collared planar covering
surface, from actual subgroup covering, Riemann surface bounded disk
covering, Blaschke and proper-line topology, and the carried arc rank
count. This is not a claim that the analytic lamination extraction
hypotheses in the Multibrot application have been discharged.
-/
module
public import GeneralMultibrot.RouteArcCount
public import GeneralMultibrot.RouteSfM
public import GeneralMultibrot.RouteSubgroupCover
public import GeneralMultibrot.RoutePunctD
public import GeneralMultibrot.RouteOrderVerified

@[expose] public section

namespace GeneralMultibrot.RouteCountChecked
open GeneralMultibrot.RouteOrder

/-- Actual finite topological count: disjoint properly nonparallel
marked arcs, carried by v disjoint pieces of rank ≤ r and e fixed
edges, in a collared planar covering surface. Exact polynomial bound,
no abstract CountFor assumption. -/
theorem route_count_checked : CountFor fun r v e => 3 * (v*r+2+e) + 3 :=
  GeneralMultibrot.RouteArcCount.countFor_of
    (GeneralMultibrot.RouteArcCount.arcFor
      GeneralMultibrot.RouteSf.arcBound_all
      GeneralMultibrot.RouteArcCount.punctRank)
    GeneralMultibrot.RouteOrder.covFact

/-- Existential finite bound in exactly the interface used by the source
canonical route-class counting and buffer trimming. -/
theorem exists_count_checked : ∃ T₀ : ℕ → ℕ → ℕ → ℕ, CountFor T₀ :=
  ⟨_,route_count_checked⟩

end GeneralMultibrot.RouteCountChecked
