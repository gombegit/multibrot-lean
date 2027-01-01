/-
Private general-degree Multibrot. Every actual positive parent
residue has all q actual child gaps and both-side filled approach.
This generalizes the local critical-zero version from the checked
generic true child gap theorem and actual shifted phase invariance.
-/
module
public import GeneralMultibrot.ActualChildReturnGapAssignment

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualSatelliteChildGapAssignment GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualShiftedChildGapAssignment
set_option maxHeartbeats 1700000

theorem actual_shifted_child_return_assigns_all_gaps_and_two_sides {d p q i j:ℕ}
    (hd:2≤d) (hq:2≤q) {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hRep:1<‖cycleMultiplier d c b p‖) (hj:j<p)
    (Lold:LittleReturn d c p) (Lchild:LittleReturn d c (p*q))
    (hChildU:Lchild.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' Lchild.V) 0)
    (hChildVc:IsPreconnected Lchild.V) (hChildVb:Bornology.IsBounded Lchild.V)
    (hChildVf:IsPreconnected Lchild.Vᶜ)
    (hChildSkip : ∀ z ∈ Lchild.U, ∀ k : ℕ, 0 < k → k < p*q → (criticalIter d c)^[k] z ≠ 0)
    (hChild0:(0:ℂ)∈littleFill Lchild)
    (hbChild:b∈(criticalIter d c)^[i] '' littleFill Lchild)
    (hChildIn:((criticalIter d c)^[i] '' littleFill Lchild)⊆((criticalIter d c)^[j] '' littleFill Lold))
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k) :
    let C:=(criticalIter d c)^[i] '' littleFill Lchild
    let K:=(criticalIter d c)^[j] '' littleFill Lold
    (∃ L R:Fin q → ℝ,(∀ j,NextGap (landingAngles d hd c b) (L j) (R j) ∧ R j<L j+1) ∧
      Injective (fun j=>phaseAngle (L j)) ∧
      (∀ j,(((criticalIter d c)^[p*j.val] '' C)\{b}).Nonempty ∧
        (((criticalIter d c)^[p*j.val] '' C)\{b})⊆connectedComponentIn
          (actualClosedRay hd c (L j) b∪actualClosedRay hd c (R j) b)ᶜ
          (physicalStrip hd c (1,(L j+R j)/2))) ∧
      (∀ A∈landingAngles d hd c b,∃ j,phaseAngle A=phaseAngle (L j))) ∧
    ∀ A B:ℝ,NextGap (landingAngles d hd c b) A B→B<A+1→
      b∈closure (K∩inside hd c b A B) ∧ b∈closure (K∩outside hd c b A B) := by
  let C:=(criticalIter d c)^[i] '' littleFill Lchild
  let K:=(criticalIter d c)^[j] '' littleFill Lold
  have hKG:K⊆filledJuliaSet d c := by
    rintro z ⟨w,hw,rfl⟩
    exact littleCycle_subset_filled hp.1 Lold (mem_littleCycle.2 ⟨j,hj,w,hw,rfl⟩)
  have hFK:MapsTo ((criticalIter d c)^[p]) K K := by
    rintro z ⟨w,hw,rfl⟩
    refine ⟨(criticalIter d c)^[p] w,littleFill_return_invariant Lold hw,?_⟩
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  have hFix:(criticalIter d c)^[p] b=b := hp.periodic.2
  have hGeo:=actual_relative_child_all_phases_noncut hd hp.1 (by omega:0<q) hc hFix Lchild
    hChildU hChildVc hChildVb hChildVf hChildSkip hChild0 hbChild ha0 hAP
  have hCC:IsPreconnected C := by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.1
  have hNE:(C\{b}).Nonempty := by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.2.1
  have hNC:∀ j<q,IsPreconnected (((criticalIter d c)^[p*j] '' C)\{b}) := fun j _=>(hGeo j).2.2.2.2
  refine ⟨actual_assign_satellite_children_to_distinct_gaps hd hq hc hp hRep ha0 hAP hAM hKG hFK hCC hbChild hNE hChildIn hNC,?_⟩
  intro A B hG hB1
  exact actual_every_adjacent_gap_two_sided_approach hd hq hc hp hRep ha0 hAP hAM hKG hFK hCC hbChild hNE hChildIn hNC hG hB1

end GeneralMultibrot.ActualShiftedChildGapAssignment
