/- The planar hole in McMullen's connectedness principle, derived
from the actual Janiszewski theorem and compact fullness. -/
module
public import GeneralMultibrot.LittleCycleFullness
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic
import GeneralMultibrot.TauCeti.Topology.ConnectedComponents
@[expose] public section
open Set Filter Topology Metric Complex
open GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionHole
noncomputable section
set_option maxHeartbeats 1200000

/-- A disconnected intersection forces a genuine bounded open hole
with an exposed frontier point of the first continuum off the second.
The hole itself lies in every bounded full carrier of the two
continua, and the frontier is exactly a subset of their union. -/
theorem actual_disconnected_intersection_hole {K L C:Set ℂ}
    (hK:IsCompact K)(hL:IsCompact L)(hKc:IsPreconnected K)(hLc:IsPreconnected L)
    (hLf:IsPreconnected Lᶜ)(hCb:Bornology.IsBounded C)(hCf:IsPreconnected Cᶜ)
    (hKC:K⊆C)(hLC:L⊆C)(hBad:¬IsPreconnected (K∩L)) :
    ∃a:ℂ,∃W:Set ℂ,W=connectedComponentIn (K∪L)ᶜ a∧IsOpen W∧IsPreconnected W∧W.Nonempty∧Bornology.IsBounded W∧
      W⊆(K∪L)ᶜ∧W⊆C∧frontier W⊆K∪L∧
      ∃x∈frontier W,x∈K∧x∉L := by
  have hnC:¬IsPreconnected (K∪L)ᶜ:=
    TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter hK.isClosed hL.isClosed
      hKc hLc (hK.isBounded.subset inter_subset_left) hBad
  have hb:(K∪L).Nonempty→∃a∉K∪L,Bornology.IsBounded (connectedComponentIn (K∪L)ᶜ a):=by
    intro _
    by_contra! hg
    exact hnC (compl_preconnected_of_all_components_unbounded (hK.union hL).isBounded hg)
  have hne: (K∪L).Nonempty:=by
    by_contra h
    have he:K∪L=∅:=not_nonempty_iff_eq_empty.mp h
    exact hnC (by rw[he,compl_empty];exact isPreconnected_univ)
  obtain ⟨a,ha,hWb⟩:=hb hne
  let W:=connectedComponentIn (K∪L)ᶜ a
  have hWo:IsOpen W:=(hK.union hL).isClosed.isOpen_compl.connectedComponentIn
  have haW:a∈W:=mem_connectedComponentIn ha
  have hWs:W⊆(K∪L)ᶜ:=connectedComponentIn_subset _ _
  have hfr:frontier W⊆K∪L:=by
    simpa only [compl_compl,W] using
      TauCeti.frontier_connectedComponentIn_subset_compl (hK.union hL).isClosed.isOpen_compl a
  have hWC:W⊆C:=by
    have h:=TauCeti.subset_filledHull_of_frontier_subset hWb (hfr.trans (union_subset hKC hLC))
    rwa [TauCeti.filledHull_eq_self hCf (unbounded_compl_of_bounded hCb)] at h
  refine ⟨a,W,rfl,hWo,isPreconnected_connectedComponentIn,⟨a,haW⟩,hWb,hWs,hWC,hfr,?_⟩
  by_contra! hno
  have hfrL:frontier W⊆L:=by
    intro x hx
    rcases hfr hx with hxK|hxL
    · exact hno x hx hxK
    · exact hxL
  have hWL:=TauCeti.subset_filledHull_of_frontier_subset hWb hfrL
  rw [TauCeti.filledHull_eq_self hLf (unbounded_compl_of_bounded hL.isBounded)] at hWL
  exact hWs haW (Or.inr (hWL haW))
end
end GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionHole
