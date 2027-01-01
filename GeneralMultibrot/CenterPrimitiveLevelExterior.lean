/-
SPDX-License-Identifier: Apache-2.0
Actual exterior chart of every finite primitive inverse hull, with
genuine prephase Jordan disks and finite trimmed regulated subarcs.
No MLC input, no ad hoc collar chart assumptions.
-/
module
public import GeneralMultibrot.CenterPrimitiveAlignedGraph
public import GeneralMultibrot.CenterPrimitiveHullExterior
public import GeneralMultibrot.ActualPreimageFullness

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.CenterPrimitivePreimageDisjoint GeneralMultibrot.CenterPrimitiveHullExterior
open GeneralMultibrot.CenterPrimitiveHullFull GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterComponentDynamics
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitiveFiniteRegulatedHull GeneralMultibrot.PrimitivePathArcs
open GeneralMultibrot.PrimitiveArcTrim GeneralMultibrot.FiniteHullBoundary
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualMarkedPreimageIsolation
open TauCeti
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveLevelExterior
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "⟦" x ", " y "⟧" => seg K M.φ x y
local notation "Q(" m ")" => hull K M.φ 0 (preVertices d p c m)
local notation "D(" m ")" => preDiskUnion d p c m
local notation "Tₘ(" m ")" => F^[m] ⁻¹' T
include hd hc M

/-- Ambient disk model of every actual Fatou component at a center,
not only the periodic components. -/
theorem actual_all_fatou_ambient {V : Set ℂ} (hV : Comp K V) :
    ∃ e : ℂ≃ₜℂ,e '' ball 0 1=V∧e '' closedBall 0 1=closure V∧IsJordanCurve (frontier V) := by
  obtain ⟨P⟩ := actual_marked_phase_family hd hc
  obtain ⟨J⟩ := actual_entry_chart hd hc P hV
  let G := J.G
  have hCont : ContinuousOn G.H (closure (ball (0:ℂ) 1)) := by rw [closure_ball _ one_ne_zero];exact G.cont
  have he := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball G.holo G.bijInner.injOn
    hCont (fun _ _=>rfl)
  rw [frontier_ball _ one_ne_zero,G.bijInner.image_eq] at he
  have hC : IsJordanCurve (frontier V) := he ▸ (isJordanCurve_sphere (0:ℂ) one_pos).image
    (G.cont.mono sphere_subset_closedBall) (G.bijClosed.injOn.mono sphere_subset_closedBall)
  have hVb := M.cont.compact.isBounded.subset hV.sub
  have hEq : V=filledHull (frontier V)\frontier V := hC.eq_filledHull_sdiff_of_isOpen_of_isBounded hV.isOpen hVb
  obtain ⟨z,hz⟩ := hV.nonempty
  obtain ⟨e,he0,heS,heB,heC⟩ := hC.exists_homeomorph_image_sphere_of_mem (hEq ▸ hz)
  have hclEq : closure V=filledHull (frontier V) := (congrArg closure hEq).trans hC.closure_filledHull_sdiff
  exact ⟨e,hEq.symm ▸ heB,hclEq.symm ▸ heC,hC⟩

theorem level_disks_compact (m : ℕ) : IsCompact D(m) :=
  (prePhases_finite hd hc M m).isCompact_biUnion fun V hV=>
    M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV.1)

theorem actual_level_hull_compact (m : ℕ) : IsCompact Tₘ(m) := by
  rw [actual_preimage_hull_eq hd hc M]
  exact (level_disks_compact hd hc M m).union (actual_preVertices_data hd hc M m).compact

theorem actual_level_hull_fill (m : ℕ) : Tₘ(m)⊆K := by
  intro w hw
  have h : w∈F^[m] ⁻¹' K := trFill hd hc M hw
  rwa [filled_preimage_iterate hd hc M] at h

theorem prephase_meets_rootedHull (m : ℕ) {V : Set ℂ} (hV : V∈prePhases d p c m) :
    (closure V∩Q(m)).Nonempty := by
  obtain ⟨hV,i,hi⟩ := hV
  have hz : Z d c i∈U d c i := mem_connectedComponentIn (zInt hd hc i)
  obtain ⟨w,hw,he⟩ := hi.symm ▸ hz
  have hwY : w∈preVertices d p c m := by
    change F^[m] w∈orbitVertices d p c
    rw [he]
    exact orbit_all_in_vertices hd hc M i
  exact ⟨w,subset_closure hw,(actual_preVertices_data hd hc M m).Y_sub hwY⟩

theorem actual_level_hull_connected (m : ℕ) : IsPreconnected Tₘ(m) := by
  rw [actual_preimage_hull_eq hd hc M]
  have A := actual_preVertices_data hd hc M m
  refine isPreconnected_of_forall (0:ℂ) fun w hw=>?_
  rcases hw with h|h
  · obtain ⟨V,hV,hwV⟩ := mem_iUnion₂.1 h
    obtain ⟨v,hv,hvQ⟩ := prephase_meets_rootedHull hd hc M m hV
    refine ⟨closure V∪Q(m),union_subset_union (fun z hz=>mem_iUnion₂.2 ⟨V,hV,hz⟩) subset_rfl,
      Or.inr A.o_mem,Or.inl hwV,?_⟩
    exact hV.1.conn.closure.union v hv hvQ A.conn
  · exact ⟨Q(m),subset_union_right, A.o_mem,h,A.conn⟩

theorem actual_level_hull_interior_zero (m : ℕ) : (0:ℂ)∈interior Tₘ(m) := by
  have hU : (0:ℂ)∈U d c 0 := mem_connectedComponentIn (zInt hd hc 0)
  have hSub : U d c 0⊆D(0) := by
    rw [disks_level_zero hd hc M]
    exact fun w hw=>mem_iUnion.2 ⟨⟨0,hc.periodic.1⟩,subset_closure hw⟩
  have hT : D(m)⊆Tₘ(m) := by rw [actual_preimage_hull_eq hd hc M];exact subset_union_left
  exact interior_maximal (hSub.trans ((show D(0)⊆D(m) by simpa using disks_mono hd hc M 0 m).trans hT))
    (compU hd hc 0).isOpen hU

theorem actual_level_hull_full (m : ℕ) : IsPreconnected (Tₘ(m))ᶜ := by
  have hz := interior_subset (actual_level_hull_interior_zero hd hc M m)
  have he : connectedComponentIn Tₘ(m) 0=Tₘ(m) :=
    (connectedComponentIn_subset _ _).antisymm ((actual_level_hull_connected hd hc M m).subset_connectedComponentIn hz subset_rfl)
  have hB := (actual_level_hull_compact hd hc M m).isBounded
  rw [←he] at hB ⊢
  exact compact_preimage_component_full ((by unfold criticalIter;fun_prop : Continuous F).iterate m)
    (iterate_isOpenMap hd c m) (trCompact hd hc M) (actual_center_hull_full hd hc M) hB

variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

theorem actual_level_hull_arc_pieces (m : ℕ) :
    ∃ L : Set (Set ℂ),L.Finite ∧
      (∀ B∈L,(∀ V∈prePhases d p c m,Disjoint (interior (closure V)) B) ∧ ∃ x y : ℂ,Arc x y B) ∧
      Tₘ(m)=D(m)∪⋃ B∈L,B := by
  let V : prePhases d p c m→Set ℂ := fun j=>j
  let Y := preVertices d p c m
  haveI : Finite (prePhases d p c m) := (prePhases_finite hd hc M m).to_subtype
  haveI : Finite Y := (preVertices_finite hd hc M m).to_subtype
  have hC (i : prePhases d p c m) : Comp K (V i) := i.property.1
  have hL (y : Y) : ∃ L : Set (Set ℂ),L.Finite ∧
      (∀ B∈L,B⊆⟦0,(y:ℂ)⟧ ∧ (∀ j : prePhases d p c m,Disjoint (interior (closure (V j))) B)∧∃ x y : ℂ,Arc x y B) ∧
      ⟦0,(y:ℂ)⟧⊆(⋃ j,closure (V j))∪⋃ B∈L,B :=
    finite_trimmed_subarcs M.cont (M.cont.seg_spec arcFact (zeroFill hd hc) (preVertices_fill hd hc M m y.property)).1
      (fun _ hw=>segK M (zeroFill hd hc) (preVertices_fill hd hc M m y.property) hw) V hC
  choose L hFin hPieces hCover using hL
  have hD : D(m)=⋃ j,closure (V j) := by
    ext w;constructor
    · rintro h
      obtain ⟨V,hV,hw⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨⟨V,hV⟩,hw⟩
    · rintro h
      obtain ⟨j,hj⟩ := mem_iUnion.1 h
      exact mem_iUnion₂.2 ⟨j,j.property,hj⟩
  refine ⟨⋃ y,L y,finite_iUnion hFin,?_,?_⟩
  · intro B hB
    obtain ⟨y,hy⟩ := mem_iUnion.1 hB
    exact ⟨fun V hV=>(hPieces y B hy).2.1 ⟨V,hV⟩,(hPieces y B hy).2.2⟩
  · rw [actual_preimage_hull_eq hd hc M]
    ext w;constructor
    · rintro (h|h)
      · exact Or.inl h
      · obtain ⟨y,hy,hw⟩ := mem_iUnion₂.1 h
        rcases hCover ⟨y,hy⟩ hw with h|h
        · exact Or.inl (hD.symm ▸ h)
        · obtain ⟨B,hB,hwB⟩ := mem_iUnion₂.1 h
          exact Or.inr (mem_iUnion₂.2 ⟨B,mem_iUnion.2 ⟨⟨y,hy⟩,hB⟩,hwB⟩)
    · rintro (h|h)
      · exact Or.inl h
      · obtain ⟨B,hB,hw⟩ := mem_iUnion₂.1 h
        obtain ⟨y,hy⟩ := mem_iUnion.1 hB
        exact Or.inr (mem_iUnion₂.2 ⟨y,y.property,(hPieces y B hy).1 hw⟩)

/-- Genuine frontier LC and connectivity for every actual inverse hull
from its finite physical disk and trimmed arc decomposition. -/
theorem actual_level_hull_boundary (m : ℕ) :
    LocallyConnectedSpace (frontier Tₘ(m)) ∧ IsPreconnected (frontier Tₘ(m)) := by
  obtain ⟨L,hL,hPiece,hEq⟩ := actual_level_hull_arc_pieces hd hc M hDisj m
  letI : Finite L := hL.to_subtype
  letI : Finite (prePhases d p c m) := (prePhases_finite hd hc M m).to_subtype
  let C : prePhases d p c m→Set ℂ := fun i=>closure (i:Set ℂ)
  let A : L→Set ℂ := fun j=>j
  have hCj (i : prePhases d p c m) : IsJordanCurve (frontier (C i)) := by
    obtain ⟨e,heB,heC,hJ⟩ := actual_all_fatou_ambient hd hc M i.property.1
    change IsJordanCurve (frontier (closure (i:Set ℂ)))
    rw [←heC,←e.image_frontier,frontier_closedBall _ one_ne_zero]
    rw [←heB,←e.image_frontier,frontier_ball _ one_ne_zero] at hJ
    exact hJ
  have hCcl (i : prePhases d p c m) : IsClosed (C i) := isClosed_closure
  have hCd (i j : prePhases d p c m) (hne : i≠j) : Disjoint (C i) (C j) :=
    prephase_closures_pairwise hd hc M hDisj m i.property j.property (fun he=>hne (Subtype.ext he))
  have hArc (j : L) : ∃ x y : ℂ,Arc x y (A j) := (hPiece _ j.property).2
  have hAP (j : L) : LocallyConnectedSpace (A j) ∧ IsConnected (A j) ∧ interior (A j)=∅ := by
    obtain ⟨x,y,h⟩ := hArc j
    exact arc_lc_thin h
  have hAc (j : L) : IsClosed (A j) := by
    obtain ⟨x,y,h⟩ := hArc j
    exact h.isCompact.isClosed
  have hAv (i : prePhases d p c m) (j : L) : Disjoint (interior (C i)) (A j) :=
    (hPiece _ j.property).1 i i.property
  have hEq' : Tₘ(m)=(⋃ i,C i)∪⋃ j,A j := by
    rw [hEq]
    congr 1
    · ext w;constructor
      · rintro h
        obtain ⟨V,hV,hw⟩ := mem_iUnion₂.1 h
        exact mem_iUnion.2 ⟨⟨V,hV⟩,hw⟩
      · rintro h
        obtain ⟨j,hj⟩ := mem_iUnion.1 h
        exact mem_iUnion₂.2 ⟨j,j.property,hj⟩
    · ext w;constructor
      · rintro h
        obtain ⟨V,hV,hw⟩ := mem_iUnion₂.1 h
        exact mem_iUnion.2 ⟨⟨V,hV⟩,hw⟩
      · rintro h
        obtain ⟨j,hj⟩ := mem_iUnion.1 h
        exact mem_iUnion₂.2 ⟨j,j.property,hj⟩
  have hLC := locallyConnected_frontier_finite_disk_arc_hull C A hCcl hCd hAc
    (fun j=>(hAP j).2.2) hAv (fun i=>(hCj i).locallyConnectedSpace) (fun j=>(hAP j).1)
  have hConn := preconnected_frontier_disk_arc_hull C A hCcl hCd hAc
    (fun j=>(hAP j).2.2) hAv (fun i=>(hCj i).isConnected) (fun j=>(hAP j).2.1)
    (hEq' ▸ actual_level_hull_connected hd hc M m)
  rw [hEq']
  exact ⟨hLC,hConn⟩

theorem actual_level_exterior (m : ℕ) : Nonempty (ActualHullExterior Tₘ(m)) := by
  obtain ⟨hLC,hFront⟩ := actual_level_hull_boundary hd hc M hDisj m
  exact actual_hull_exterior (actual_level_hull_compact hd hc M m)
    (actual_level_hull_interior_zero hd hc M m) (actual_level_hull_full hd hc M m) hLC hFront

end
end GeneralMultibrot.CenterPrimitiveLevelExterior
