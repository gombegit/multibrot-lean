/-
Actual full q-child sector assignment and two-sided material
accumulation from genuine parent/child return data and the true
fixed-return access, without a stipulated punctured-connectivity
hypothesis for the satellite child phases.
-/
module
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualSatelliteChildGapAssignment
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualSatelliteChildGapAssignment
open GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualChildReturnGapAssignment
set_option maxHeartbeats 1600000

theorem actual_child_return_assigns_all_gaps_and_two_sides {d p q i:ℕ}
    (hd:2≤d) (hq:2≤q) {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hRep:1<‖cycleMultiplier d c b p‖)
    (Lold:LittleReturn d c p) (Lchild:LittleReturn d c (p*q))
    (hChildU:Lchild.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' Lchild.V) 0)
    (hChildVc:IsPreconnected Lchild.V) (hChildVb:Bornology.IsBounded Lchild.V)
    (hChildVf:IsPreconnected Lchild.Vᶜ)
    (hChildSkip : ∀ z ∈ Lchild.U, ∀ k : ℕ, 0 < k → k < p*q → (criticalIter d c)^[k] z ≠ 0)
    (hChild0:(0:ℂ)∈littleFill Lchild)
    (hbChild:b∈(criticalIter d c)^[i] '' littleFill Lchild)
    (hChildIn:((criticalIter d c)^[i] '' littleFill Lchild)⊆littleFill Lold)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k) :
    let C:=(criticalIter d c)^[i] '' littleFill Lchild
    let K:=littleFill Lold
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
  let K:=littleFill Lold
  have hKG:K⊆filledJuliaSet d c := by
    intro z hz
    exact littleCycle_subset_filled hp.1 Lold (mem_littleCycle.2 ⟨0,hp.1,z,hz,rfl⟩)
  have hFK:MapsTo ((criticalIter d c)^[p]) K K := fun _ hz=>littleFill_return_invariant Lold hz
  have hFix:(criticalIter d c)^[p] b=b := hp.periodic.2
  have hGeo:=actual_relative_child_all_phases_noncut hd hp.1 (by omega:0<q) hc hFix Lchild
    hChildU hChildVc hChildVb hChildVf hChildSkip hChild0 hbChild ha0 hAP
  have hCC:IsPreconnected C := by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.1
  have hNE:(C\{b}).Nonempty := by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.2.1
  have hNC:∀ j<q,IsPreconnected (((criticalIter d c)^[p*j] '' C)\{b}) := fun j _=>(hGeo j).2.2.2.2
  refine ⟨actual_assign_satellite_children_to_distinct_gaps hd hq hc hp hRep ha0 hAP hAM hKG hFK hCC hbChild hNE hChildIn hNC,?_⟩
  intro A B hG hB1
  exact actual_every_adjacent_gap_two_sided_approach hd hq hc hp hRep ha0 hAP hAM hKG hFK hCC hbChild hNE hChildIn hNC hG hB1

end GeneralMultibrot.ActualChildReturnGapAssignment
