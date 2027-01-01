/-
SPDX-License-Identifier: Apache-2.0
Actual primitive critical-value phase exterior access class.
All geometric premises of leaf_accesses_from_actual_exterior are
derived for the true center orbit hull in arbitrary degree.
-/
module
public import GeneralMultibrot.CenterPrimitiveHullExterior
public import GeneralMultibrot.CenterPrimitiveConnector
public import GeneralMultibrot.CenterPrimitiveAttachment
public import GeneralMultibrot.PhysicalDiskCollar

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveAttachment
open GeneralMultibrot.CenterPrimitiveHullExterior GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterFatouNull GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PhysicalDiskCollar
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveLeafAccess
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "D" => phaseDisks d p c
local notation "C" => closure (U d c 1)
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hd hc M hDisj

/-- The closed critical-value leaf-deleted actual hull is connected in
the sense needed for exterior angular interval comparison. -/
theorem actual_primitive_leaf_remainder (hp : 2≤p) : IsPreconnected (T\C) := by
  have hLeaf := leafOne hd hc M hDisj hp
  have h0n := zero_not_phase hd hc M hDisj (by norm_num : 0<1) (by omega : 1<p)
  have h0 : (0:ℂ)∈T\C := ⟨Or.inl ⟨0,zV hd hc 0⟩,h0n⟩
  refine isPreconnected_of_forall (0:ℂ) fun w hw=>?_
  obtain ⟨hA,_⟩ := M.cont.seg_spec arcFact (zeroFill hd hc) (trFill hd hc M hw.1)
  exact ⟨⟦0,w⟧,fun t ht=>⟨trSeg hd hc M h0.1 hw.1 ht,hLeaf 0 h0.1 w hw.1 h0.2 hw.2 t ht⟩,hA.left_mem,hA.right_mem,hA.isPreconnected⟩

/-- A physical point of the critical phase (not the leaf phase) lies
on the actual hull frontier. This gives a gap in the leaf angular interval. -/
theorem actual_primitive_leaf_off_boundary (hp : 2≤p) :
    ∃ z∈frontier T,z∉C := by
  obtain ⟨G⟩ := actual_center_all_phase_charts hd hc 0 hc.periodic.1
  have hS : (1:ℂ)∈sphere 0 1 := by simp [mem_sphere_zero_iff_norm]
  let z := G.H 1
  have hzU : z∈frontier (U d c 0) := by
    change z∈frontier (FatouComponentCover.fatouComponent d c ((criticalIter d c)^[0] 0))
    rw [←chart_frontier G]
    exact mem_image_of_mem _ hS
  have hzJ := fatou_frontier_in_julia hd (compU hd hc 0) hzU
  have hzT : z∈T := Or.inl ⟨0,hzU.1⟩
  have hTK : T⊆K := fun w h=>trFill hd hc M h
  have hNot : z∉C := fun h=>Set.disjoint_left.mp
    (hDisj 0 hc.periodic.1 1 (by omega) (by omega)) hzU.1 h
  exact ⟨z,⟨subset_closure hzT,fun h=>hzJ.2 (interior_mono hTK h)⟩,hNot⟩

/-- Actual lower collar about the critical-value primitive disk,
relative to the union of every true phase disk. -/
theorem actual_primitive_leaf_collar (hp : 2≤p) :
    ∃ N : Set ℂ,Nonempty (PhysicalLowerCollar C D N) := by
  let i₀ : Fin p := ⟨1,by omega⟩
  let C' : Fin p→Set ℂ := fun i=>closure (U d c i)
  obtain ⟨e,_,_,hC⟩ := center_phase_ambient_disks hd hc 1 (by omega)
  have hCD : C' i₀=e '' closedBall 0 1 := hC.symm
  have hC' (i : Fin p) : IsCompact (C' i) := Vcompact hd hc M i
  have hCDisj (i j : Fin p) (hne : i≠j) : Disjoint (C' i) (C' j) :=
    hDisj i i.isLt j j.isLt (fun h=>hne (Fin.ext h))
  exact exists_physical_lower_collar i₀ C' hC' hCDisj e hCD

/-- All cut-avoiding actual vertical arcs starting on the real
critical-value phase are properly homotopic in the complement of the
actual phase union. Every geometric premise of this leaf comparison
has now been derived from an arbitrary-degree primitive exact center. -/
theorem actual_primitive_leaf_accesses_homotopic (hp : 2≤p)
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h0 : γ 0∈C) (h1 : γ' 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1,γ t∉T) (ha' : ∀ t∈Ioo (0:ℝ) 1,γ' t∉T) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨X⟩ := actual_primitive_center_exterior hd hc M hDisj
  obtain ⟨N,⟨A⟩⟩ := actual_primitive_leaf_collar hd hc M hDisj hp
  have hCD : C⊆D := phaseDiskInUnion hd hc M ⟨1,by omega⟩
  have hDT : D⊆T := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw
    exact Or.inl ⟨i,hi⟩
  exact leaf_accesses_from_actual_exterior X A (trCompact hd hc M).isClosed
    (Vcompact hd hc M 1) (compU hd hc 1).conn.closure hCD hDT
    (actual_primitive_leaf_remainder hd hc M hDisj hp)
    (actual_primitive_leaf_off_boundary hd hc M hDisj hp) g g' h0 h1 ha ha'

end
end GeneralMultibrot.CenterPrimitiveLeafAccess
