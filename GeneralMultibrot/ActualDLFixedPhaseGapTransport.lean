/- Actual ordinary degree-d model gap transport over a full relative
satellite cycle. Every intermediate sector is the genuine adjacent
image; the last relative phase enters the critical gap. -/
module
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualSatelliteTwoSidedChild
public import GeneralMultibrot.ActualOldAttachmentTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualFixedCharacteristicSectorDiagram GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualDLFixedPhaseGapTransport
set_option maxHeartbeats 1400000

theorem actual_fixed_model_intermediate_gaps {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c a:ℂ}(hc:c∈multibrotSet d)(hFix:criticalIter d c a=a)
    (hRep:1<‖cycleMultiplier d c a 1‖)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c a) A B)(hB1:B<A+1)
    (hcS:c∈inside hd c a A B)
    (hAM:∀ k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k):
    ∀i<q,∃X Y:ℝ,NextGap (landingAngles d hd c a) X Y∧Y<X+1∧
      phaseAngle X=(phaseAngle A)^(d^i)∧
      BijOn ((criticalIter d c)^[i]) (inside hd c a A B) (inside hd c a X Y):=by
  let f:=criticalIter d c
  let S:=inside hd c a A B
  obtain ⟨α,β,hCrit,hLarge,hαβ,hBig,hLen,hβ,hα,h0,hComp,hBijC,hMap⟩:=
    actual_fixed_portrait_sector_diagram hd hc hFix hRep hG hB1 hcS
  intro i hi
  induction i with
  | zero=>
    refine ⟨A,B,hG,hB1,by simp,?_⟩
    simpa only [iterate_zero] using (bijOn_id S)
  | succ i ih=>
    obtain ⟨X,Y,hXY,hY1,hX,hBij⟩:=ih (by omega)
    have hXne:phaseAngle X≠phaseAngle β:=by
      intro he
      have hP:(phaseAngle A)^(d^(i+1))=phaseAngle A:=by
        rw[pow_succ,pow_mul,←hX,he,hβ]
      exact (not_le_of_gt hi) (hAM (i+1) (by omega) hP)
    obtain ⟨_,P,Q,hPQ,hQ1,_,hP,_,_,hStep⟩:=hMap X Y hXY hY1 hXne
    have hPhase:phaseAngle P=(phaseAngle A)^(d^(i+1)):=by rw[pow_succ,pow_mul,←hX,hP]
    have hEq:f^[i+1]=f ∘ f^[i]:=by rw[iterate_succ']
    exact ⟨P,Q,hPQ,hQ1,hPhase,hEq.symm ▸ (hStep.comp hBij)⟩

/-- Every nonvalue petal of a true normalized model is outside the
actual characteristic sector, with no degree-general cyclic
rotation assertion beyond exact real ray period. -/
theorem actual_fixed_model_nonvalue {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c a:ℂ}(hc:c∈multibrotSet d)(hFix:criticalIter d c a=a)
    (hRep:1<‖cycleMultiplier d c a 1‖)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c a) A B)(hB1:B<A+1)
    (hcS:c∈inside hd c a A B)
    (hAM:∀ k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)(hCl:K⊆closure (inside hd c a A B)):
    ∀i:ℕ,0 < i→i<q→Disjoint ((criticalIter d c)^[i] ''K) (inside hd c a A B):=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 a):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 a):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have haN:a∉inside hd c a A B:=fun h=>connectedComponentIn_subset _ _ h
    (show a∈cut hd c a A B from Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  have hPart:K\{a}⊆inside hd c a A B:=by
    intro w hw
    rcases closure_comp hLine.1 _ (hCl hw.1) with h|h
    · exact h
    · exact (hw.2 (hLine.2 ▸ (show w∈filledJuliaSet d c∩cut hd c a A B from ⟨hK hw.1,h⟩))).elim
  intro i hi hiq
  obtain ⟨X,Y,hXY,hY1,hX,hMap⟩:=actual_fixed_model_intermediate_gaps hd hq hc hFix hRep hG hB1 hcS hAM i hiq
  have hNe:phaseAngle A≠phaseAngle X:=fun he=>(not_le_of_gt hiq) (hAM i hi (hX.symm.trans he.symm))
  have hOpp:=other_adjacent_gap_in_opposite_side hd hc hG hB1 hXY hY1 hNe
  have he:outside hd c a A B=(closure (inside hd c a A B))ᶜ:=by
    exact (show inside hd c a B (A+1)=outside hd c a A B from opposite_sector_eq hd c a A B).symm.trans
      (opposite_sector_compl_closure hd hc hG.2.2.1 hB1 hG.1 hG.2.1)
  change inside hd c a X Y⊆outside hd c a A B at hOpp
  rw[he] at hOpp
  refine disjoint_left.2 ?_
  rintro z ⟨w,hw,rfl⟩ hz
  by_cases h:w=a
  · rw[h,Function.iterate_fixed hFix i] at hz
    exact haN hz
  · exact hOpp (hMap.mapsTo (hPart ⟨hw,h⟩)) (subset_closure hz)

end GeneralMultibrot.ActualDLFixedPhaseGapTransport
