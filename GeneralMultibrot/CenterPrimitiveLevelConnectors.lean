/-
SPDX-License-Identifier: Apache-2.0
The genuine all-generation finite connector (Dk, Ed) structure for
primitive centers. No combinatorial copy, no abstract disjointness
assumption at inverse levels.
-/
module
public import GeneralMultibrot.CenterPrimitivePreimageDisjoint

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitivePreimageDisjoint
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveLevelConnectors
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
include hd hc M

theorem actual_preVertices_data (m : ℕ) : Fin' K M.φ 0 (preVertices d p c m) :=
  ⟨M.cont,jordanFact,arcFact,zeroFill hd hc,orbit_all_in_vertices hd hc M m,
    preVertices_fill hd hc M m,preVertices_finite hd hc M m⟩

theorem preDiskUnion_closed (m : ℕ) : IsClosed (preDiskUnion d p c m) :=
  (prePhases_finite hd hc M m).isClosed_biUnion fun _ _=>isClosed_closure

theorem preDiskUnion_fill (m : ℕ) : preDiskUnion d p c m⊆K := by
  intro w hw
  obtain ⟨V,hV,hw⟩ := mem_iUnion₂.1 hw
  exact M.cont.cl_sub hV.1 hw

variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

/-- Each connected component of the true union of inverse closed
phase disks is itself precisely one physical closed Fatou disk. -/
theorem preDisk_component (m : ℕ) {V : Set ℂ} (hV : V∈prePhases d p c m)
    {w : ℂ} (hw : w∈closure V) :
    connectedComponentIn (preDiskUnion d p c m) w=closure V := by
  let E := preDiskUnion d p c m
  let B := ⋃ W∈{W∈prePhases d p c m | W≠V},closure W
  have hBc : IsClosed B := ((prePhases_finite hd hc M m).subset
    (show {W∈prePhases d p c m | W≠V}⊆prePhases d p c m from fun _ h=>h.1)).isClosed_biUnion
      fun _ _=>isClosed_closure
  have hSplit : E=closure V∪B := by
    ext z;constructor
    · intro hz
      obtain ⟨W,hW,hz⟩ := mem_iUnion₂.1 hz
      by_cases he : W=V
      · subst W;exact Or.inl hz
      · exact Or.inr (mem_iUnion₂.2 ⟨W,⟨hW,he⟩,hz⟩)
    · rintro (hz|hz)
      · exact mem_iUnion₂.2 ⟨V,hV,hz⟩
      · obtain ⟨W,hW,hz⟩ := mem_iUnion₂.1 hz
        exact mem_iUnion₂.2 ⟨W,hW.1,hz⟩
  have hAB : Disjoint (closure V) B := by
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨W,hW,hzW⟩ := mem_iUnion₂.1 hz'
    exact Set.disjoint_left.mp (prephase_closures_pairwise hd hc M hDisj m hV hW.1 (Ne.symm hW.2)) hz hzW
  have hsub : closure V⊆E := fun z hz=>mem_iUnion₂.2 ⟨V,hV,hz⟩
  apply Subset.antisymm _ (hV.1.conn.closure.subset_connectedComponentIn hw hsub)
  intro z hz
  by_contra hn
  have hzE := connectedComponentIn_subset E w hz
  rw [hSplit] at hzE
  obtain ⟨v,hv,hvA,hvB⟩ := isPreconnected_closed_iff.1
    (show IsPreconnected (connectedComponentIn E w) from isPreconnected_connectedComponentIn)
    (closure V) B isClosed_closure hBc
    ((connectedComponentIn_subset _ _).trans hSplit.le)
    ⟨w,mem_connectedComponentIn (hsub hw),hw⟩ ⟨z,hz,hzE.resolve_left hn⟩
  exact Set.disjoint_left.mp hAB hvA hvB

/-- Exact Dk hypotheses in the physical plane for each finite generation. -/
theorem actual_primitive_level_connector_data (m : ℕ) :
    Dk K M.φ 0 (preVertices d p c m) (preDiskUnion d p c m) := by
  refine ⟨actual_preVertices_data hd hc M m,preDiskUnion_closed hd hc M m,
    preDiskUnion_fill hd hc M m,?_,?_⟩
  · intro u hu v hv
    obtain ⟨V,hV,hu⟩ := mem_iUnion₂.1 hu
    rw [preDisk_component hd hc M hDisj m hV hu] at hv
    exact fun z hz=>mem_iUnion₂.2 ⟨V,hV,segV M hV.1 hu hv hz⟩
  · intro u hu
    obtain ⟨V,hV,hu⟩ := mem_iUnion₂.1 hu
    let B := ⋃ W∈{W∈prePhases d p c m | W≠V},closure W
    have hBc : IsClosed B := ((prePhases_finite hd hc M m).subset
      (show {W∈prePhases d p c m | W≠V}⊆prePhases d p c m from fun _ h=>h.1)).isClosed_biUnion
        fun _ _=>isClosed_closure
    have huB : u∉B := by
      intro h
      obtain ⟨W,hW,hUW⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.mp
        (prephase_closures_pairwise hd hc M hDisj m hV hW.1 (Ne.symm hW.2)) hu hUW
    refine ⟨Bᶜ,hBc.isOpen_compl.mem_nhds huB,?_⟩
    intro w hw
    rw [preDisk_component hd hc M hDisj m hV hu]
    obtain ⟨W,hW,hwW⟩ := mem_iUnion₂.1 hw.2
    by_cases h : W=V
    · subst W;exact hwW
    · exact False.elim (hw.1 (mem_iUnion₂.2 ⟨W,⟨hW,h⟩,hwW⟩))

end
end GeneralMultibrot.CenterPrimitiveLevelConnectors
