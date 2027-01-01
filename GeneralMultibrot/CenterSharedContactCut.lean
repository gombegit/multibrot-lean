/-
SPDX-License-Identifier: Apache-2.0
Every genuine shared center-phase contact separates the two actual
orbit centers in the true filled Julia set, for all degrees. Uses
actual regulated arcs, without any ray count or tuning hypothesis.
-/
module
public import GeneralMultibrot.CenterPrimitiveHull
public import GeneralMultibrot.CenterContactClassification

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitiveRegulatedTopology GeneralMultibrot.PrimitivePathArcs

namespace GeneralMultibrot.CenterSharedContactCut
noncomputable section
set_option maxHeartbeats 5000000

/-- A true contact between two distinct physical closed orbit phases
is a Julia cut point, separating their actual center orbit points. -/
theorem actual_shared_contact_cut {d p : ℕ} (hd : 2≤d) {c q : ℂ} (hc : IsCenter d c p)
    (M : MarkedCoordinates d p c) {i j : ℕ} (hi : i<p) (hj : j<p) (hne : i≠j)
    (hqi : q∈closure (U d c i)) (hqj : q∈closure (U d c j)) :
    q∈frontier (filledJuliaSet d c) ∧
      Z d c j∉connectedComponentIn (filledJuliaSet d c\{q}) (Z d c i) ∧
      ¬IsPreconnected (filledJuliaSet d c\{q}) := by
  let K := filledJuliaSet d c
  have hiK := zFill hd hc i
  have hjK := zFill hd hc j
  have hqK := Vfill hd hc M hqi
  have hNe : U d c j≠U d c i := center_actual_phase_distinct hd hc hj hi hne.symm
  have hqJ := actual_phase_contact_frontier hd hc
    (i:=i) (show q∈phaseContacts d c p i from ⟨hqi,j,hj,hNe,hqj⟩)
  have hqni : q≠Z d c i := fun h=>hqJ.2 (h ▸ zInt hd hc i)
  have hqnj : q≠Z d c j := fun h=>hqJ.2 (h ▸ zInt hd hc j)
  let A := seg K M.φ (Z d c i) q
  let B := seg K M.φ q (Z d c j)
  obtain ⟨hA,hAR⟩ := M.cont.seg_spec arcFact hiK hqK
  obtain ⟨hB,hBR⟩ := M.cont.seg_spec arcFact hqK hjK
  have hAs : A⊆closure (U d c i) := fun w hw=>segV M (compU hd hc i) (zV hd hc i) hqi hw
  have hBs : B⊆closure (U d c j) := fun w hw=>segV M (compU hd hc j) hqj (zV hd hc j) hw
  have hInt : A∩B={q} := by
    apply Subset.antisymm
    · intro w hw
      exact (M.cont.cl_inter (compU hd hc i) (compU hd hc j) hNe.symm) ⟨hAs hw.1,hBs hw.2⟩ ⟨hqi,hqj⟩
    · intro w hw
      have he : w=q := hw
      subst w
      exact ⟨hA.right_mem,hB.left_mem⟩
  have hArc := hA.concat hB hInt
  have hReg := hAR.union hBR
  have hEq := M.cont.seg_eq jordanFact arcFact hArc hReg
  have hqSeg : q∈seg K M.φ (Z d c i) (Z d c j) := hEq.symm ▸ Or.inl hA.right_mem
  have hSep := M.cont.lemma_A_2a' jordanFact arcFact hiK hjK hqSeg hqJ hqni hqnj
  have hi' : Z d c i∈K\{q} := ⟨hiK,hqni.symm⟩
  have hj' : Z d c j∈K\{q} := ⟨hjK,hqnj.symm⟩
  exact ⟨hqJ,hSep,fun h=>hSep (h.subset_connectedComponentIn hi' Subset.rfl hj')⟩

/-- Contact-set form used by the exact satellite ray witness. -/
theorem actual_phase_contact_is_cut {d p : ℕ} (hd : 2≤d) {c q : ℂ} (hc : IsCenter d c p)
    (M : MarkedCoordinates d p c) {i : ℕ} (hi : i<p) (hq : q∈phaseContacts d c p i) :
    ¬IsPreconnected (filledJuliaSet d c\{q}) := by
  obtain ⟨hqi,j,hj,hne,hqj⟩ := hq
  have hij : i≠j := by intro h;subst j;exact hne rfl
  exact (actual_shared_contact_cut hd hc M hi hj hij hqi hqj).2.2

end
end GeneralMultibrot.CenterSharedContactCut
