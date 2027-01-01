/-
Actual characteristic pair on an arbitrary positive old phase. The genuine phase
bijection and exact physical/model little-fill side correspondence
transport the selected source critical-value sector. Its image has no
inside intrinsic landed phase, contains the actual model parameter,
and is the actual shortest characteristic sector. The model multiplier
and exact ray period follow from the same true hybrid chart.
-/
module
public import GeneralMultibrot.ActualHybridMarkedGapCharacteristic
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualHybridSelectedGap
public import GeneralMultibrot.ActualOldCriticalGate

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridSatellitePhaseBijection
open GeneralMultibrot.ActualHybridMarkedGapCharacteristic GeneralMultibrot.ActualHybridSectorCorrespondence
open GeneralMultibrot.ActualHybridSelectedGap GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualDLValueGapTransport
set_option maxHeartbeats 2400000

/- Genuine full adjacent sector transfer at any periodic or nonperiodic landed mark, without assuming the mark is fixed. -/
theorem actual_value_chart_adjacent_pair {d:ℕ} (hd:2≤d)
    {c a b v:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {K V:Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)(hb:b∈K)
    (hV:IsOpen V)(hvK:v∈K)
    {J H:ℂ→ℂ} (hJcrit:J v=a) (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hOpen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hKVL:K⊆V)
    (hBij:BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)))
    (hPhase:∀u∈actualLandedPhases d hd c b,
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)))
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hCrit:v∈gapSector hd c b A B)
    (hSides:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (K∩U).Nonempty ∧ (K∩W).Nonempty) :
    ∃ P Q:ℝ,NextGap (landingAngles d hd a (J b)) P Q ∧ Q<P+1 ∧
      ((H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
       (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P)) ∧
      J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q ∧
      a∈gapSector hd a (J b) P Q := by
  have hAB:=hG.2.2.1
  have hA:=hG.1
  have hB:=hG.2.1
  have hSrc(s:ℝ) (hs:s∈landingAngles d hd c b):phaseAngle s∈actualLandedPhases d hd c b := ⟨norm_phaseAngle s,hs⟩
  have hTar(s:ℝ) (hs:s∈landingAngles d hd c b):H (phaseAngle s)∈actualLandedPhases d hd a (J b) := hBij.mapsTo (hSrc s hs)
  have hLand(s:ℝ) (hs:s∈landingAngles d hd c b):Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 b) := by
    simp only [physicalStrip_eq_angle_ray];exact hs
  have hModelLand(s:ℝ) (hs:s∈landingAngles d hd a (J b)):Tendsto (fun t=>physicalStrip hd a (t,s)) (𝓝[>] 0) (𝓝 (J b)) := by
    simp only [physicalStrip_eq_angle_ray];exact hs
  have hCircle(s:ℝ) (hs:s∈landingAngles d hd c b):Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,s)))) (𝓝[>] 0) (𝓝 (H (phaseAngle s))) := by
    simp only [physicalStrip_eq_angle_ray];exact hPhase _ (hSrc s hs)
  have hOnto:∀θ∈landingAngles d hd a (J b),∃s∈landingAngles d hd c b,
    Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,s)))) (𝓝[>] 0) (𝓝 (phaseAngle θ)) := by
    intro θ hθ
    obtain ⟨u,hu,he⟩:=hBij.surjOn (show phaseAngle θ∈actualLandedPhases d hd a (J b) from ⟨norm_phaseAngle θ,hθ⟩)
    obtain ⟨s,hs⟩:=exists_real_angle hu.1
    have hsL:s∈landingAngles d hd c b := by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle s)) (𝓝[>] 0) (𝓝 b)
      rw [hs];exact hu.2
    refine ⟨s,hsL,?_⟩
    have hh:=hCircle s hsL
    rwa [hs,he] at hh
  obtain ⟨P,hP⟩:=exists_real_angle (hTar A hA).1
  obtain ⟨Q0,hQ0⟩:=exists_real_angle (hTar B hB).1
  obtain ⟨k,hk0,hk1⟩:=normalize_angle_interval P Q0
  let Q:=Q0+(k:ℝ)
  have hQ:phaseAngle Q=H (phaseAngle B) := (phaseAngle_add_int Q0 k).trans hQ0
  have hPQ:P<Q := by
    apply lt_of_le_of_ne hk0
    intro he
    have hNe:=phaseAngle_ne_of_strict_turn hAB hB1
    exact hNe (hBij.injOn (hSrc A hA) (hSrc B hB) (hP.symm.trans ((congrArg phaseAngle he).trans hQ)))
  have hPL:P∈landingAngles d hd a (J b) := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle P)) (𝓝[>] 0) (𝓝 (J b));rw [hP];exact (hTar A hA).2
  have hQL:Q∈landingAngles d hd a (J b) := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Q)) (𝓝[>] 0) (𝓝 (J b));rw [hQ];exact (hTar B hB).2
  have hPLim:=hCircle A hA
  rw [←hP] at hPLim
  have hQLim:=hCircle B hB
  rw [←hQ] at hQLim
  have hCorr:=actual_hybrid_sector_correspondence hd hc ha hAB hB1 hPQ hk1 (hLand A hA) (hLand B hB)
    hK hb hKG hV hKVL hJc hJi hOpen hImg (hModelLand P hPL) (hModelLand Q hQL) hPLim hQLim hSides
  have hFinish (P Q:ℝ) (hPQ:P<Q) (hQ1:Q<P+1)
      (hPL:P∈landingAngles d hd a (J b)) (hQL:Q∈landingAngles d hd a (J b))
      (hEnds:(H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
          (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P))
      (hSel:J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q) :
      NextGap (landingAngles d hd a (J b)) P Q ∧
      a∈gapSector hd a (J b) P Q := by
    have hF0Image:J v∈J '' (K∩gapSector hd c b A B) := mem_image_of_mem J ⟨hvK,hCrit⟩
    rw [hJcrit,hSel] at hF0Image
    have haS:=hF0Image.2
    have hPart:(J '' (K∩gapSector hd c b A B)∩gapSector hd a (J b) P Q).Nonempty := by
      refine ⟨a,?_,haS⟩
      rw [hSel];exact hF0Image
    have hNo:=actual_selected_model_sector_has_no_inside_phase hd hc ha hAB hB1 hPQ hQ1 hA hB hG.2.2.2.2
      hK hb hKG hV hKVL hJc hJi hOpen hImg hPL hQL hEnds
      (hCircle A hA) (hCircle B hB) hOnto hPart
    have hNext:NextGap (landingAngles d hd a (J b)) P Q := ⟨hPL,hQL,hPQ,hQ1.le,hNo⟩
    exact ⟨hNext,haS⟩
  rcases hCorr with h|h
  · have hSel:J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q := h.1
    have hEnds:(H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
        (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P) := Or.inl ⟨hP.symm,hQ.symm⟩
    obtain ⟨hNext,haS⟩:=hFinish P Q hPQ hk1 hPL hQL hEnds hSel
    exact ⟨P,Q,hNext,hk1,hEnds,hSel,haS⟩
  · have hP1:phaseAngle (P+1)=phaseAngle P := by simpa only [Int.cast_one] using phaseAngle_add_int P (1:ℤ)
    have hRayTurn:actualClosedRay hd a (P+1) (J b)=actualClosedRay hd a P (J b) := by rw [closedRay_phase_eq,closedRay_phase_eq,hP1]
    have hSel:J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) Q (P+1) := by
      simp only [gapSector,hRayTurn]
      rw [union_comm (actualClosedRay hd a Q (J b)) (actualClosedRay hd a P (J b)),show (Q+(P+1))/2=(Q+P+1)/2 by ring]
      exact h.1
    have hP1L:P+1∈landingAngles d hd a (J b) := by simpa only [Int.cast_one] using landingAngles_add_int hPL (1:ℤ)
    have hEnds:(H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle (P+1))∨
        (H (phaseAngle A)=phaseAngle (P+1) ∧ H (phaseAngle B)=phaseAngle Q) := Or.inr ⟨hP.symm.trans hP1.symm,hQ.symm⟩
    obtain ⟨hNext,haS⟩:=hFinish Q (P+1) hk1 (by linarith) hQL hP1L hEnds hSel
    exact ⟨Q,P+1,hNext,by linarith,hEnds,hSel,haS⟩


end GeneralMultibrot.ActualDLValueGapTransport
