/- Physical narrow-puzzle exterior strip census independent of the
parameter. The canonical sample selects the connected raw core by
actual angular paths; exact d labels then transfer across the same
old portrait. -/
module
public import GeneralMultibrot.ActualNarrowCoreTransport
public import GeneralMultibrot.ActualNarrowSelectionStability
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowCoreTransport
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualNarrowRawFiberCount
open GeneralMultibrot.ActualNarrowSelectionStability GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualSectorSample
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNarrowFixedStrips
set_option maxHeartbeats 2300000

variable {d n:ℕ}{hd:2≤d}{c q:ℂ}{A B H:ℝ}{P V:Set ℂ}

/-- The complete canonical left exterior substrip belongs to the
selected physical raw return core, without any global regularity
assumption on the old mark. -/
theorem Gate.canonical_left_strip (G:Gate (n:=n) hd c q A B H P V):
    physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^n) ×ˢ Ioo A (A+(B-A)/(d:ℝ)^n)) ⊆
      backwardSource d c n 0 V q∩(((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B H q):=by
  let D:ℝ:=(d:ℝ)^n
  let E:=physicalStrip hd c '' (Ioo 0 (H/D) ×ˢ Ioo A (A+(B-A)/D))
  let W:=backwardSource d c n 0 V q
  have hD:0<D:=by dsimp [D];positivity
  have hDA:phaseAngle (D*A)=phaseAngle A:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow];exact G.hAP
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDA
  have hMap(s θ:ℝ)(hs:0<s):(criticalIter d c)^[n] (physicalStrip hd c (s,θ))=
      physicalStrip hd c (D*s,A+D*(θ-A)):=by
    rw [physicalStrip_iterate hd G.hc hs n]
    change physicalStrip hd c (D*s,D*θ)=_
    have h:=physical_turn hd c (D*s) (A+D*(θ-A)) j
    rw [show A+D*(θ-A)+(j:ℝ)=D*θ by nlinarith] at h
    exact h
  have hEcon:IsPreconnected E:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd G.hc).mono (fun _ h=>h.1.1))
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hER:E⊆((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B H q:=by
    rintro _ ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩
    change (criticalIter d c)^[n] (physicalStrip hd c (s,θ))∈sectorBelow hd c A B H q
    rw [hMap _ _ hs.1]
    have hS:0<D*s:=mul_pos hD hs.1
    refine ⟨hLeft ⟨(D*s,A+D*(θ-A)),⟨hS,?_⟩,rfl⟩,?_⟩
    · constructor
      · linarith [mul_pos hD (sub_pos.mpr hθ.1)]
      · have h:θ-A<(B-A)/D:=by linarith [hθ.2]
        have he: (θ-A)*D<B-A:=(lt_div_iff₀ hD).1 h
        nlinarith
    · change greenPotential d c (physicalStrip hd c (D*s,A+D*(θ-A)))<H
      rw [physicalStrip_green hd G.hc hS]
      simpa [mul_comm] using (lt_div_iff₀ hD).1 hs.2
  obtain ⟨s,hs,e,he,hS⟩:=actual_right_ray_sample hd G.hc (div_pos G.hH hD)
    (div_pos (sub_pos.mpr G.hAB) hD) G.landingA (G.phase_open 0)
    (show q∈W by simpa [orbitPoint] using G.phase_mark (k:=0) (by omega))
  have hzE:physicalStrip hd c (s,A+e)∈E:=⟨(s,A+e),⟨hs,⟨by linarith [he.1],by linarith [he.2]⟩⟩,rfl⟩
  have hEV:E⊆((criticalIter d c)^[n])⁻¹' V:=fun _ h=>G.hRV (hER h)
  have hEW:E⊆W:=by
    have hh:=hEcon.subset_connectedComponentIn hzE hEV
    have hEq:W=connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) (physicalStrip hd c (s,A+e)):=by
      change connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) q=_
      exact connectedComponentIn_eq hS
    rwa [←hEq] at hh
  exact fun _ h=>⟨hEW h,hER h⟩

/-- The actual narrow puzzle is exactly the raw core selected by the
canonical old vertex and physical source. -/
theorem Gate.narrowPuzzle_eq (G:Gate (n:=n) hd c q A B 1 P V):
    narrowPuzzle hd c n A B=backwardSource d c n 0 V q∩(((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B 1 q):=by
  let F:=(criticalIter d c)^[n]
  let R:=sectorBelow hd c A B 1 q
  let W:=backwardSource d c n 0 V q
  let S:=narrowSample hd c n A B
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by dsimp [D];positivity
  have hSsub:S∈physicalStrip hd c '' (Ioo 0 (1/D)×ˢ Ioo A (A+(B-A)/D)):=by
    refine ⟨(1/(2*D),narrowAngle d n A B),⟨⟨by positivity,?_⟩,?_⟩,rfl⟩
    · rw [div_lt_div_iff₀ (by positivity) hD];nlinarith
    · dsimp [narrowAngle,D]
      have hδ:0<(B-A)/(d:ℝ)^n:=by positivity [sub_pos.mpr G.hAB]
      rw [show (B-A)/(2*(d:ℝ)^n)=(B-A)/(d:ℝ)^n/2 by field_simp]
      constructor <;> linarith
  have hS:S∈W∩F⁻¹' R:=Gate.canonical_left_strip G hSsub
  rw [actual_narrow_puzzle_eq_raw_component hd G.hc G.hAB G.hB1 G.hA G.hB G.hAP]
  change connectedComponentIn (F⁻¹' R) S=W∩F⁻¹' R
  apply subset_antisymm
  · intro z hz
    have hCon:IsPreconnected (connectedComponentIn (F⁻¹' R) S):=isPreconnected_connectedComponentIn
    have hSub:connectedComponentIn (F⁻¹' R) S⊆F⁻¹' V:=fun _ h=>G.hRV (connectedComponentIn_subset (F⁻¹' R) S h)
    have hEq:W=connectedComponentIn (F⁻¹' V) S:=connectedComponentIn_eq hS.1
    exact ⟨hEq.symm ▸ hCon.subset_connectedComponentIn (mem_connectedComponentIn hS.2) hSub hz,connectedComponentIn_subset _ _ hz⟩
  · exact (G.core_preconnected G.hn).subset_connectedComponentIn hS inter_subset_right

/-- Precisely d distinct exterior inverse strips occur in the actual
canonical narrow puzzle at every positive target height and direction
in the characteristic sector. -/
theorem actual_narrow_selected_labels_count (G:Gate (n:=n) hd c q A B 1 P V)
    {s θ:ℝ}(hs:s∈Ioo 0 1)(hθ:θ∈Ioo A B):
    Nat.card {j:Fin (d^n)//highLift hd c n s θ j∈narrowPuzzle hd c n A B}=d:=by
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hw:physicalStrip hd c (s,θ)∈sectorBelow hd c A B 1 q:=by
    refine ⟨hLeft ⟨(s,θ),⟨hs.1,hθ⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (s,θ))<1
    rw [physicalStrip_green hd G.hc hs.1]
    exact hs.2
  have hMem(j:Fin (d^n)):highLift hd c n s θ j∈narrowPuzzle hd c n A B↔
      highLift hd c n s θ j∈backwardSource d c n 0 V q:=by
    rw [Gate.narrowPuzzle_eq G]
    constructor
    · exact fun h=>h.1
    · intro h
      refine ⟨h,?_⟩
      change (criticalIter d c)^[n] (highLift hd c n s θ j)∈sectorBelow hd c A B 1 q
      rw [highLift_return hd G.hc hs.1];exact hw
  exact (Nat.card_congr (Equiv.subtypeEquivRight hMem)).trans
    (actual_selected_high_lifts_card hd G.hn G.hc G.hVo G.hVc G.hVb G.hcV G.hqV G.hFix G.hTail hs.1 (G.hRV hw))

/-- Actual selected strip labels are identical between all parameters
with the same old portrait. No family of abstract copies is invoked.
-/
theorem actual_narrow_selected_labels_same {c' q':ℂ}{P' V':Set ℂ}
    (G:Gate (n:=n) hd c q A B 1 P V)(G':Gate (n:=n) hd c' q' A B 1 P' V')
    {s θ:ℝ}(hs:0<s)(j:Fin (d^n)):
    highLift hd c n s θ j∈narrowPuzzle hd c n A B ↔ highLift hd c' n s θ j∈narrowPuzzle hd c' n A B:=by
  rw [Gate.narrowPuzzle_eq G,Gate.narrowPuzzle_eq G']
  change _↔_
  have hP:0<s/(d:ℝ)^n:=by positivity
  simpa only [highLift,Nat.sub_zero] using
    (show (physicalStrip hd c (s/(d:ℝ)^n,(θ+(j.val:ℝ))/(d:ℝ)^n)∈
      backwardSource d c n 0 V q∩(((criticalIter d c)^[n-0])⁻¹' sectorBelow hd c A B 1 q))↔
      (physicalStrip hd c' (s/(d:ℝ)^n,(θ+(j.val:ℝ))/(d:ℝ)^n)∈
      backwardSource d c' n 0 V' q'∩(((criticalIter d c')^[n-0])⁻¹' sectorBelow hd c' A B 1 q')) from
      ⟨core_strip_transport G G' G.hn hP,core_strip_transport G' G G'.hn hP⟩)

end GeneralMultibrot.ActualNarrowFixedStrips
