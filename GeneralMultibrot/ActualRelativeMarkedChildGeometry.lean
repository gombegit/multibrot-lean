/-
Private general-degree Multibrot. Genuine full child gap assignment
and nested little fills at each actual parent residue, with the
global characteristic marker transported by the actual orbit and all
q relative children including the critical one. No chosen labels.
-/
module
public import GeneralMultibrot.ActualAllResidueParentChart
public import GeneralMultibrot.ActualShiftedChildGapAssignment
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
public import GeneralMultibrot.ActualSharedChildGapMark

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualShiftedChildGapAssignment
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualPositivePhaseAttachment
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.ActualRelativeMarkedChildGeometry
set_option maxHeartbeats 2200000

theorem actual_relative_marked_children_geometry {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
    {c y:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (hOldU:Lold.U=connectedComponentIn (((criticalIter d c)^[p]) ⁻¹' Lold.V) 0)
    (hOldVc:IsPreconnected Lold.V) (hOldVb:Bornology.IsBounded Lold.V)
    (hOld0:(0:ℂ)∈littleFill Lold)
    (hNewU:Lnew.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' Lnew.V) 0)
    (hNewVc:IsPreconnected Lnew.V) (hNewVb:Bornology.IsBounded Lnew.V) (hNewVf:IsPreconnected Lnew.Vᶜ)
    (hNewSkip:∀z∈Lnew.U,∀k:ℕ,0<k→k<p*q→(criticalIter d c)^[k] z≠0)
    (hNew0:(0:ℂ)∈littleFill Lnew)
    (hSub:littleFill Lnew⊆littleFill Lold)
    (hy:y∈criticalIter d c '' littleFill Lnew)
    {A:ℝ} (hA:A∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k) :
    let K:=(criticalIter d c)^[i+1] '' littleFill Lold
    let C:=fun j:Fin q=>(criticalIter d c)^[j.val*p+i+1] '' littleFill Lnew
    let b:=(criticalIter d c)^[i] y
    (∀j,C j⊆K ∧ b∈C j ∧ IsCompact (C j) ∧ IsPreconnected (C j) ∧ (C j\{b}).Nonempty)∧
    (∃ L R:Fin q→ℝ,(∀j,NextGap (landingAngles d hd c b) (L j) (R j)∧R j<L j+1)∧
      Injective (fun j=>phaseAngle (L j))∧(∀θ∈landingAngles d hd c b,∃j,phaseAngle θ=phaseAngle (L j))∧
      (∀j,C j\{b}⊆inside hd c b (L j) (R j)))∧
    (∀A B:ℝ,NextGap (landingAngles d hd c b) A B→B<A+1→
      b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B)) := by
  dsimp only
  let f:=criticalIter d c
  let K:=(f^[i+1]) '' littleFill Lold
  let C:=fun j:Fin q=>(f^[j.val*p+i+1]) '' littleFill Lnew
  let b:=f^[i] y
  have hp:0<p:=hPer.1
  have hP:ExactPeriodicPoint d c b p:=exact_periodic_shift hPer i
  have hRep:1<‖cycleMultiplier d c b p‖:=hc.2.1 _ _ hP.periodic
  have hyRep:1<‖cycleMultiplier d c y p‖:=hc.2.1 _ _ hPer.periodic
  have hb0:b∈f^[i+1] '' littleFill Lnew:=by
    obtain ⟨z,hz,rfl⟩:=hy
    exact ⟨z,hz,by simp only [b,iterate_succ_apply];rfl⟩
  have hAB: (d:ℝ)^i*A∈landingAngles d hd c b:=actual_shifted_angle_lands (k:=i) hd hc.1 hA
  obtain ⟨hAP',hAM'⟩:=actual_orbit_angle_exact_period hd hc.1 hPer
    (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne')) (Nat.mul_pos hp (by omega)) hA hAP hAM i hAB
  let r:ℕ:=(i+1)%p
  have hr:r<p:=Nat.mod_lt _ hp
  have hKmod:K=f^[r] '' littleFill Lold:=actual_little_phase_image_mod hd Lold hOldU hOldVc hOldVb hOld0 (i+1)
  have hC0K:f^[i+1] '' littleFill Lnew⊆f^[r] '' littleFill Lold:=by
    rw [←hKmod];exact image_mono hSub
  have hGeo:=actual_relative_child_all_phases_noncut hd hp (by omega:0<q) hc.1 hP.periodic.2
    Lnew hNewU hNewVc hNewVb hNewVf hNewSkip hNew0 hb0 hAB hAP'
  have hCEq(j:Fin q):C j=f^[p*j.val] '' (f^[i+1] '' littleFill Lnew):=by
    dsimp [C];rw [image_image]
    congr 1;funext z
    change f^[j.val*p+i+1] z=f^[p*j.val] (f^[i+1] z)
    rw [←iterate_add_apply]
    congr 1
    rw [Nat.mul_comm p j.val]
    omega
  have hKI:MapsTo (f^[p]) K K:=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨f^[p] z,littleFill_return_invariant Lold hz,by rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]⟩
  have hCIn(j:Fin q):C j⊆K:=by
    rw [hCEq]
    have hI:MapsTo ((f^[p])^[j.val]) K K:=hKI.iterate _
    exact image_subset_iff.mpr (fun z hz=>by
      rw [←iterate_mul] at hI
      exact hI (image_mono hSub hz))
  have hCgeo(j:Fin q):b∈C j∧IsCompact (C j)∧IsPreconnected (C j)∧(C j\{b}).Nonempty:=by
    rw [hCEq];exact ⟨(hGeo j.val).1,(hGeo j.val).2.1,(hGeo j.val).2.2.1,(hGeo j.val).2.2.2.1⟩
  obtain ⟨⟨L,R,hGap,hInj,hSide,hCov⟩,hApproach⟩:=
    actual_shifted_child_return_assigns_all_gaps_and_two_sides hd hq hc.1 hP hRep hr
      Lold Lnew hNewU hNewVc hNewVb hNewVf hNewSkip hNew0 hb0 hC0K hAB hAP' hAM'
  refine ⟨fun j=>⟨hCIn j,hCgeo j⟩,⟨L,R,hGap,hInj,hCov,?_⟩,?_⟩
  · intro j
    change C j\{b}⊆inside hd c b (L j) (R j)
    rw [hCEq];exact (hSide j).2
  · intro P Q hG hQ1
    change b∈closure (K∩inside hd c b P Q)∧b∈closure (K∩outside hd c b P Q)
    rw [hKmod];exact hApproach P Q hG hQ1

end GeneralMultibrot.ActualRelativeMarkedChildGeometry
