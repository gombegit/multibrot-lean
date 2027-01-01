/-
SPDX-License-Identifier: Apache-2.0
True exterior uniformization of the actual general-degree primitive
center hull. Finite trimmed regulated connector arcs, genuine compact
phase disks and crosscut neighborhoods are in the physical plane.
-/
module
public import GeneralMultibrot.CenterPrimitiveHullFull
public import GeneralMultibrot.PrimitiveArcTrim
public import GeneralMultibrot.PrimitiveHullExterior

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitiveArcTrim GeneralMultibrot.FiniteHullBoundary
open GeneralMultibrot.CenterPrimitiveHullFull GeneralMultibrot.PrimitiveHullExterior
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveHullExterior
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- A compact actual regulated arc, allowing a degenerate singleton,
is locally connected, preconnected and has empty planar interior. -/
theorem arc_lc_thin {x y : ℂ} {A : Set ℂ} (hA : Arc x y A) :
    LocallyConnectedSpace A ∧ IsConnected A ∧ interior A=∅ := by
  obtain ⟨γ,a,b,hab,hc,hi,rfl,rfl,rfl⟩ := hA
  let δ : unitInterval→ℂ := fun t=>γ (a+(b-a)*(t:ℝ))
  have hArg (t : unitInterval) : a+(b-a)*(t:ℝ)∈Icc a b := by
    constructor
    · linarith [mul_nonneg (sub_nonneg.2 hab) t.property.1]
    · have h := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.2 hab)
      linarith
  have hδ : Continuous δ := continuousOn_univ.1
    (hc.comp (by fun_prop) (fun t _=>hArg t))
  have hRange : range δ=γ '' Icc a b := by
    ext u
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,hArg t,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      by_cases heb : b=a
      · have he : v=a := le_antisymm (heb ▸ hv.2) hv.1
        subst v
        refine ⟨⟨0,by norm_num⟩,?_⟩
        simp [δ]
      · have hpos : 0<b-a := sub_pos.2 (lt_of_le_of_ne hab (fun h=>heb h.symm))
        have hvI : (v-a)/(b-a)∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hv.1) hpos.le,
          (div_le_iff₀ hpos).2 (by linarith [hv.2])⟩
        refine ⟨⟨_,hvI⟩,?_⟩
        change γ (a+(b-a)*((v-a)/(b-a)))=γ v
        congr 1
        field_simp
        <;> ring
  haveI : LocallyConnectedSpace (range δ) := locallyConnected_parametrized_interval hδ
  have hLC : LocallyConnectedSpace (γ '' Icc a b) := hRange ▸ inferInstance
  have hCon : IsConnected (γ '' Icc a b) := hRange ▸ isConnected_range hδ
  refine ⟨hLC,hCon,?_⟩
  by_cases heb : b=a
  · rw [heb,Icc_self,image_singleton,interior_singleton]
  · have hpos : 0<b-a := sub_pos.2 (lt_of_le_of_ne hab (fun h=>heb h.symm))
    have hinj : Injective δ := by
      intro s t h
      apply Subtype.ext
      have he := hi (hArg s) (hArg t) h
      exact mul_left_cancel₀ hpos.ne' (add_left_cancel he)
    rw [←hRange]
    exact simple_arc_interior_empty hδ hinj

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

include hd hc M

/-- Exact finite physical decomposition of the actual orbit hull,
with no opaque connector family hypothesized. Every constituent arc
is a real subarc of a rooted regulated segment and avoids all closed
phase disk interiors. Degenerate singleton subarcs are permitted. -/
theorem actual_hull_arc_pieces :
    ∃ L : Set (Set ℂ),L.Finite ∧
      (∀ B∈L,(∃ i : Fin p,B⊆⟦0,Z d c i⟧) ∧
        (∀ j : Fin p,Disjoint (interior (closure (U d c j))) B) ∧ ∃ x y : ℂ,Arc x y B) ∧
      T=(⋃ i : Fin p,closure (U d c i))∪⋃ B∈L,B := by
  let V : Fin p→Set ℂ := fun i=>U d c i
  have hV (i : Fin p) : Comp K (V i) := compU hd hc i
  have hL (i : Fin p) : ∃ L : Set (Set ℂ), L.Finite ∧
      (∀ B∈L,B⊆⟦0,Z d c i⟧ ∧ (∀ j : Fin p,Disjoint (interior (closure (V j))) B) ∧
        ∃ x y : ℂ,Arc x y B) ∧ ⟦0,Z d c i⟧⊆(⋃ j : Fin p,closure (V j))∪⋃ B∈L,B :=
    finite_trimmed_subarcs M.cont (M.cont.seg_spec arcFact (zeroFill hd hc) (zFill hd hc i)).1
      (fun _ hw=>segK M (zeroFill hd hc) (zFill hd hc i) hw) V hV
  choose L hLf hLp hLc using hL
  refine ⟨⋃ i,L i,finite_iUnion hLf,?_,?_⟩
  · intro B hB
    obtain ⟨i,hi⟩ := mem_iUnion.1 hB
    have h := hLp i B hi
    exact ⟨⟨i,h.1⟩,h.2.1,h.2.2⟩
  · ext w
    constructor
    · intro hw
      rw [trFinite hc M] at hw
      rcases hw with hw|hw
      · obtain ⟨i,hi,hw⟩ := mem_iUnion₂.1 hw
        exact Or.inl (mem_iUnion.2 ⟨⟨i,Finset.mem_range.mp hi⟩,hw⟩)
      · obtain ⟨i,hi,hw⟩ := mem_iUnion₂.1 hw
        rcases hLc ⟨i,Finset.mem_range.mp hi⟩ hw with h|h
        · exact Or.inl h
        · obtain ⟨B,hB,hwB⟩ := mem_iUnion₂.1 h
          exact Or.inr (mem_iUnion₂.2 ⟨B,mem_iUnion.2 ⟨⟨i,Finset.mem_range.mp hi⟩,hB⟩,hwB⟩)
    · rintro (h|h)
      · obtain ⟨i,hi⟩ := mem_iUnion.1 h
        exact Or.inl ⟨i,hi⟩
      · obtain ⟨B,hB,hwB⟩ := mem_iUnion₂.1 h
        obtain ⟨i,hi⟩ := mem_iUnion.1 hB
        exact Or.inr ⟨i,(hLp i B hi).1 hwB⟩

/-- Every true orbit-phase disk frontier is the actual phase Jordan
boundary; taking its closure does not create extra interior. -/
theorem actual_closed_phase_boundary (j : ℕ) (hj : j<p) :
    frontier (closure (U d c j))=frontier (U d c j) := by
  obtain ⟨e,_,hB,hC⟩ := center_phase_ambient_disks hd hc j hj
  change e '' ball 0 1=U d c j at hB
  change e '' closedBall 0 1=closure (U d c j) at hC
  rw [←hC,←hB,←e.image_frontier,←e.image_frontier,frontier_closedBall _ one_ne_zero,frontier_ball _ one_ne_zero]

/-- True primitive center hull has a connected locally connected
physical frontier, proved only from actual finite trimmed subarcs and
actual phase Jordan disks. -/
theorem actual_primitive_hull_boundary
    (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j))) :
    LocallyConnectedSpace (frontier T) ∧ IsPreconnected (frontier T) := by
  obtain ⟨L,hL,hPiece,hEq⟩ := actual_hull_arc_pieces hd hc M
  letI : Finite L := hL.to_subtype
  let C : Fin p→Set ℂ := fun i=>closure (U d c i)
  let A : L→Set ℂ := fun j=>j
  have hLCC (i : Fin p) : LocallyConnectedSpace (frontier (C i)) := by
    change LocallyConnectedSpace (frontier (closure (U d c i)))
    rw [actual_closed_phase_boundary hd hc M i i.isLt]
    exact (center_phase_jordan_curves hd hc _ i.isLt).locallyConnectedSpace
  have hBC (i : Fin p) : IsConnected (frontier (C i)) := by
    change IsConnected (frontier (closure (U d c i)))
    rw [actual_closed_phase_boundary hd hc M i i.isLt]
    exact (center_phase_jordan_curves hd hc _ i.isLt).isConnected
  have hCcl (i : Fin p) : IsClosed (C i) := isClosed_closure
  have hCd (i j : Fin p) (h : i≠j) : Disjoint (C i) (C j) :=
    hDisj i i.isLt j j.isLt (fun he=>h (Fin.ext he))
  have hArc (j : L) : ∃ x y : ℂ,Arc x y (A j) := (hPiece _ j.property).2.2
  have hArcProp (j : L) : LocallyConnectedSpace (A j) ∧ IsConnected (A j) ∧ interior (A j)=∅ := by
    obtain ⟨x,y,h⟩ := hArc j
    exact arc_lc_thin h
  have hACl (j : L) : IsClosed (A j) := by
    obtain ⟨x,y,h⟩ := hArc j
    exact h.isCompact.isClosed
  have hAvoid (i : Fin p) (j : L) : Disjoint (interior (C i)) (A j) := (hPiece _ j.property).2.1 i
  have hEq' : T=(⋃ i,C i)∪⋃ j,A j := by
    rw [hEq]
    congr 1
    ext w;constructor
    · intro h
      obtain ⟨B,hB,hw⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨⟨B,hB⟩,hw⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.1 h
      exact mem_iUnion₂.2 ⟨j,j.property,hj⟩
  have hLC := locallyConnected_frontier_finite_disk_arc_hull C A hCcl hCd hACl
    (fun j=>(hArcProp j).2.2) hAvoid hLCC (fun j=>(hArcProp j).1)
  have hConnected := preconnected_frontier_disk_arc_hull C A hCcl hCd hACl
    (fun j=>(hArcProp j).2.2) hAvoid hBC (fun j=>(hArcProp j).2.1)
    (hEq' ▸ actual_center_hull_connected hd hc M)
  rw [hEq']
  exact ⟨hLC,hConnected⟩

/-- No conformal uniformization, hull fullness, or hull boundary LC
premises remain: the exterior logarithmic chart of the actual
primitive center hull exists for every d≥2. -/
theorem actual_primitive_center_exterior
    (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j))) :
    Nonempty (ActualHullExterior T) := by
  have h0U : (0:ℂ)∈U d c 0 := mem_connectedComponentIn (zInt hd hc 0)
  have h0 : (0:ℂ)∈interior T :=
    interior_maximal (fun z hz=>Or.inl ⟨0,subset_closure hz⟩) (compU hd hc 0).isOpen h0U
  obtain ⟨hLC,hFront⟩ := actual_primitive_hull_boundary hd hc M hDisj
  exact actual_hull_exterior (trCompact hd hc M) h0 (actual_center_hull_full hd hc M) hLC hFront

end
end GeneralMultibrot.CenterPrimitiveHullExterior
