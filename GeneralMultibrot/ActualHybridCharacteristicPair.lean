/-
Actual local characteristic pair identification. The genuine phase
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
namespace GeneralMultibrot.ActualHybridCharacteristicPair
set_option maxHeartbeats 2400000

/-- Characteristic identification from a single genuine constructed
chart. Exact old local critical value must lie in the selected physical
adjacent gap; the correspondence proves not only endpoint marking but
the exact image of the selected filled-sector piece. -/
theorem actual_hybrid_characteristic_pair_of_chart {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    {J H:ℂ→ℂ} (hJ0:J 0=0) (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀ W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {V0:Set ℂ} (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hBij:BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)))
    (hPhase:∀u∈actualLandedPhases d hd c b,
      H (u^(d^n))=(H u)^d ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)))
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n*q≤k)
    (hCrit:(criticalIter d c)^[n] 0∈gapSector hd c b A B)
    (hSides:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (littleFill L∩U).Nonempty ∧ (littleFill L∩W).Nonempty) :
    ∃ P Q:ℝ,NextGap (landingAngles d hd a (J b)) P Q ∧ Q<P+1 ∧
      ((H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
       (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P)) ∧
      J '' (littleFill L∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q ∧
      a∈gapSector hd a (J b) P Q ∧ 1<‖cycleMultiplier d a (J b) 1‖ ∧
      (phaseAngle P)^(d^q)=phaseAngle P ∧ (∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k) ∧
      ∀s t:ℝ,s∈landingAngles d hd a (J b)→t∈landingAngles d hd a (J b)→s<t→t<s+1→Q-P≤t-s := by
  let K:=littleFill L
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hKVL:K⊆L.V := (littleFill_subset_U L).trans hUV
  have hKG:K⊆filledJuliaSet d c := by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hμ:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hnq:0<n*q := Nat.mul_pos hn (by omega)
  have hAB:=hG.2.2.1
  have hA:=hG.1
  have hB:=hG.2.1
  have hnFix:orbitPoint d c b n=b := hPer.periodic.2
  have hBper:=(actual_orbit_angle_exact_period hd hc hPer hμ hnq hA hAP hAM 0 hB)
  have hSrc(s:ℝ) (hs:s∈landingAngles d hd c b):phaseAngle s∈actualLandedPhases d hd c b := ⟨norm_phaseAngle s,hs⟩
  have hTar(s:ℝ) (hs:s∈landingAngles d hd c b):H (phaseAngle s)∈actualLandedPhases d hd a (J b) := hBij.mapsTo (hSrc s hs)
  have hLand(s:ℝ) (hs:s∈landingAngles d hd c b):Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 b) := by
    simp only [physicalStrip_eq_angle_ray];exact hs
  have hModelLand(s:ℝ) (hs:s∈landingAngles d hd a (J b)):Tendsto (fun t=>physicalStrip hd a (t,s)) (𝓝[>] 0) (𝓝 (J b)) := by
    simp only [physicalStrip_eq_angle_ray];exact hs
  have hCircle(s:ℝ) (hs:s∈landingAngles d hd c b):Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,s)))) (𝓝[>] 0) (𝓝 (H (phaseAngle s))) := by
    simp only [physicalStrip_eq_angle_ray];exact (hPhase _ (hSrc s hs)).2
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
  have hJcrit:J ((criticalIter d c)^[n] 0)=a := by
    rw [hConj _ (hKV h0),hJ0,criticalIter,zero_pow (by omega:d≠0),zero_add]
  have hF0K:(criticalIter d c)^[n] 0∈K := littleFill_return_invariant L h0
  have hAper:=hAP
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
    (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg (hModelLand P hPL) (hModelLand Q hQL) hPLim hQLim hSides
  have hFinish (P Q:ℝ) (hPQ:P<Q) (hQ1:Q<P+1)
      (hPL:P∈landingAngles d hd a (J b)) (hQL:Q∈landingAngles d hd a (J b))
      (hEnds:(H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
          (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P))
      (hSel:J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q) :
      NextGap (landingAngles d hd a (J b)) P Q ∧
      a∈gapSector hd a (J b) P Q ∧ 1<‖cycleMultiplier d a (J b) 1‖ ∧
      (phaseAngle P)^(d^q)=phaseAngle P ∧ (∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k) ∧
      ∀s t:ℝ,s∈landingAngles d hd a (J b)→t∈landingAngles d hd a (J b)→s<t→t<s+1→Q-P≤t-s := by
    have hF0Image:J ((criticalIter d c)^[n] 0)∈J '' (K∩gapSector hd c b A B) := mem_image_of_mem J ⟨hF0K,hCrit⟩
    rw [hJcrit,hSel] at hF0Image
    have haS:=hF0Image.2
    have hPart:(J '' (K∩gapSector hd c b A B)∩gapSector hd a (J b) P Q).Nonempty := by
      refine ⟨a,?_,haS⟩
      rw [hSel];exact hF0Image
    have hNo:=actual_selected_model_sector_has_no_inside_phase hd hc ha hAB hB1 hPQ hQ1 hA hB hG.2.2.2.2
      (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg hPL hQL hEnds
      (hCircle A hA) (hCircle B hB) hOnto hPart
    have hNext:NextGap (landingAngles d hd a (J b)) P Q := ⟨hPL,hQL,hPQ,hQ1.le,hNo⟩
    refine ⟨hNext,haS,?_⟩
    rcases hEnds with he|he
    · exact actual_selected_hybrid_gap_is_characteristic hd hn (by omega:0<q) hc ha hnFix hRep
        L.Vopen hVo (hKV hb) (hVU.trans hUV) hJc hOpen hConj hBij.injOn (fun _ hu=>(hPhase _ hu).1)
        (hSrc A hA) hAP hAM hNext hQ1 he.1.symm haS
    · exact actual_selected_hybrid_gap_is_characteristic hd hn (by omega:0<q) hc ha hnFix hRep
        L.Vopen hVo (hKV hb) (hVU.trans hUV) hJc hOpen hConj hBij.injOn (fun _ hu=>(hPhase _ hu).1)
        (hSrc B hB) hBper.1 hBper.2 hNext hQ1 he.2.symm haS
  rcases hCorr with h|h
  · have hSel:J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q := h.1
    have hEnds:(H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
        (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P) := Or.inl ⟨hP.symm,hQ.symm⟩
    obtain ⟨hNext,haS,hRep',hPer',hMin',hShort⟩:=hFinish P Q hPQ hk1 hPL hQL hEnds hSel
    exact ⟨P,Q,hNext,hk1,hEnds,hSel,haS,hRep',hPer',hMin',hShort⟩
  · have hP1:phaseAngle (P+1)=phaseAngle P := by simpa only [Int.cast_one] using phaseAngle_add_int P (1:ℤ)
    have hRayTurn:actualClosedRay hd a (P+1) (J b)=actualClosedRay hd a P (J b) := by rw [closedRay_phase_eq,closedRay_phase_eq,hP1]
    have hSel:J '' (K∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) Q (P+1) := by
      simp only [gapSector,hRayTurn]
      rw [union_comm (actualClosedRay hd a Q (J b)) (actualClosedRay hd a P (J b)),show (Q+(P+1))/2=(Q+P+1)/2 by ring]
      exact h.1
    have hP1L:P+1∈landingAngles d hd a (J b) := by simpa only [Int.cast_one] using landingAngles_add_int hPL (1:ℤ)
    have hEnds:(H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle (P+1))∨
        (H (phaseAngle A)=phaseAngle (P+1) ∧ H (phaseAngle B)=phaseAngle Q) := Or.inr ⟨hP.symm.trans hP1.symm,hQ.symm⟩
    obtain ⟨hNext,haS,hRep',hPer',hMin',hShort⟩:=hFinish Q (P+1) hk1 (by linarith) hQL hP1L hEnds hSel
    exact ⟨Q,P+1,hNext,by linarith,hEnds,hSel,haS,hRep',hPer',hMin',hShort⟩

end GeneralMultibrot.ActualHybridCharacteristicPair
