/-
Private general-degree Multibrot. Before constructing a next satellite
child, a true intrinsic dividing fixed point of the genuine previous
return already determines a physical characteristic-value gap and the
exact intrinsic one. The full actual old critical orbit membership
transfers between sectors, and a SPECIFIC known critical orbit point
lies on the opposite physical side. This mark remains meaningful
under common rational graph itinerary at another parameter.
-/
module
public import GeneralMultibrot.ActualHybridIntrinsicDivider
public import GeneralMultibrot.ActualHybridSideNoncollapseConverse
public import GeneralMultibrot.ActualHybridCharacteristicPair
public import GeneralMultibrot.ActualCharacteristicValueRecurrence
public import GeneralMultibrot.ActualConnectedPieceGap

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualHybridIntrinsicDivider GeneralMultibrot.ActualHybridSideNoncollapseConverse
open GeneralMultibrot.ActualHybridCharacteristicPair GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualConnectedPieceGap GeneralMultibrot.ActualFixedSectorComplements
noncomputable section
namespace GeneralMultibrot.ActualIntrinsicDividerCharacteristic
set_option maxHeartbeats 2300000

/-- Exact membership for the entire old return orbit, and the explicit
opposite physical witness at the q-th critical return. The actual chart,
phase bijection and one chosen characteristic-value sector are enough. -/
theorem actual_chart_characteristic_with_critical_orbit {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    {J H:ℂ→ℂ} (hJ0:J 0=0) (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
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
    (hAway:∀j:ℕ,((criticalIter d c)^[n])^[j] 0≠b) :
    ∃ P Q:ℝ,NextGap (landingAngles d hd a (J b)) P Q ∧ Q<P+1 ∧
      ((H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
       (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P)) ∧
      J '' (littleFill L∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q ∧
      a∈gapSector hd a (J b) P Q ∧ 1<‖cycleMultiplier d a (J b) 1‖ ∧
      (phaseAngle P)^(d^q)=phaseAngle P ∧ (∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k) ∧
      (∀j:ℕ,((criticalIter d c)^[n])^[j+1] 0∈gapSector hd c b A B ↔
        (criticalIter d a)^[j] a∈gapSector hd a (J b) P Q) ∧
      ((criticalIter d c)^[n])^[q] 0∈gapSector hd c b B (A+1) := by
  let K:=littleFill L
  let f:=criticalIter d c
  let F:=f^[n]
  let g:=criticalIter d a
  let S:=gapSector hd c b A B
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hKVL:K⊆L.V:=(littleFill_subset_U L).trans hUV
  have hKG:K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hSrc(s:ℝ) (hs:s∈landingAngles d hd c b):phaseAngle s∈actualLandedPhases d hd c b:=⟨norm_phaseAngle s,hs⟩
  have hTar(s:ℝ) (hs:s∈landingAngles d hd c b):H (phaseAngle s)∈actualLandedPhases d hd a (J b):=hBij.mapsTo (hSrc s hs)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hALim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (H (phaseAngle A))):=by
    simp only [physicalStrip_eq_angle_ray];exact (hPhase _ (hSrc _ hG.1)).2
  have hBLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (H (phaseAngle B))):=by
    simp only [physicalStrip_eq_angle_ray];exact (hPhase _ (hSrc _ hG.2.1)).2
  have hNe:H (phaseAngle A)≠H (phaseAngle B):=fun he=>
    phaseAngle_ne_of_strict_turn hG.2.2.1 hB1 (hBij.injOn (hSrc _ hG.1) (hSrc _ hG.2.1) he)
  have hSides:=actual_distinct_intrinsic_phases_two_sides hd hc ha hG.2.2.1 hB1 hAL hBL
    (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg
    (hTar _ hG.1).1 (hTar _ hG.2.1).1 hNe hALim hBLim
  obtain ⟨P,Q,hPQ,hQ1,hEnds,hSel,haS,hRepMod,hPper,hPmin,hShortest⟩:=
    actual_hybrid_characteristic_pair_of_chart hd hn hq hc ha L h0 hb hPer hRep hJ0 hJc hJi hOpen
      hImg hVo hKV hVU hConj hBij hPhase hG hB1 hAP hAM hCrit hSides
  let T:=gapSector hd a (J b) P Q
  have hFix:g (J b)=J b:=by
    change criticalIter d a (J b)=J b
    rw [←hConj b (hKV hb),show (criticalIter d c)^[n] b=b from hPer.periodic.2]
  have hFInv:MapsTo F K K:=fun _ hz=>littleFill_return_invariant L hz
  have hFK:∀j:ℕ,F^[j] 0∈K:=fun j=>(hFInv.iterate j) h0
  have hJcValue:J (F 0)=a:=by
    rw [hConj _ (hKV h0),hJ0,PolynomialCovering.criticalIter_zero (by omega:0<d)]
  have hJOrb:∀j:ℕ,J (F^[j+1] 0)=g^[j] a:=by
    intro j;induction j with
    | zero=>simpa only [Nat.zero_add,iterate_one,iterate_zero,id_eq] using hJcValue
    | succ j ih=>
      rw [iterate_succ_apply' F (j+1) 0,iterate_succ_apply' g j a]
      have e:J (F (F^[j+1] 0))=g (J (F^[j+1] 0)):=hConj _ (hKV (hFK (j+1)))
      rw [e,ih]
  have hEq:∀ j:ℕ,F^[j+1] 0∈S↔g^[j] a∈T:=by
    intro j
    constructor
    · intro hz
      have he:J (F^[j+1] 0)∈J '' (K∩S):=mem_image_of_mem J ⟨hFK (j+1),hz⟩
      rw [hJOrb j,hSel] at he
      exact he.2
    · intro hz
      have hzK:J (F^[j+1] 0)∈filledJuliaSet d a:=hImg ▸ mem_image_of_mem J (hFK (j+1))
      have hzIm:J (F^[j+1] 0)∈J '' (K∩S):=by
        rw [hSel]
        exact ⟨hzK,by rwa [hJOrb j]⟩
      obtain ⟨w,hw,he⟩:=hzIm
      exact hJi (hKVL hw.1) (hKVL (hFK (j+1))) he ▸ hw.2
  obtain ⟨C,D,hCD,hD1,h0gap,hCP,hDP,hGbij⟩:=
    actual_characteristic_to_critical_bijective hd hq ha hFix hRepMod hPQ hQ1 haS hPper hPmin
  have hModelNe:phaseAngle P≠phaseAngle C:=by
    intro he
    have e:(phaseAngle P)^(d^1)=phaseAngle P:=by simpa only [pow_one,←he] using hCP
    exact (not_le_of_gt (show 1<q by omega)) (hPmin 1 one_pos e)
  have hModelOpp:=other_adjacent_gap_in_opposite_side hd ha hPQ hQ1 hCD hD1 hModelNe
  have hModelQ:g^[q-1] a∈gapSector hd a (J b) C D:=hGbij.mapsTo haS
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hPQ.1
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hPQ.2.1
  obtain ⟨_,_,hDisMod,_,_,_⟩:=dynamical_ray_pair_two_components hd ha hPQ.2.2.1 hQ1 hPL hQL
  have hModelOut:g^[q-1] a∉T:=fun h=>disjoint_left.1 hDisMod h (hModelOpp hModelQ)
  have hPhysOut:F^[q] 0∉S:=by
    intro h
    apply hModelOut
    apply (hEq (q-1)).1
    rwa [show q-1+1=q by omega]
  have hCut:=actual_closed_pair_line hd hc hAL hBL
  have hNoCut:F^[q] 0∉actualClosedRay hd c A b∪actualClosedRay hd c B b:=by
    intro he
    have h:F^[q] 0∈({b}:Set ℂ):=hCut.2 ▸ (show F^[q] 0∈filledJuliaSet d c∩(actualClosedRay hd c A b∪actualClosedRay hd c B b) from
      ⟨hKG (hFK q),he⟩)
    exact hAway q h
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL
  have hRight:F^[q] 0∈connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2)):=
    (hCov.symm ▸ hNoCut : F^[q] 0∈S∪connectedComponentIn
      (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ (physicalStrip hd c (1,(B+A+1)/2))).resolve_left hPhysOut
  exact ⟨P,Q,hPQ,hQ1,hEnds,hSel,haS,hRepMod,hPper,hPmin,hEq,(opposite_sector_eq hd c b A B).symm ▸ hRight⟩

/-- Full no-next-child chart characteristic selection from a true
intrinsic dividing fixed point and a genuine previous chart. -/
theorem actual_intrinsic_divider_selects_characteristic {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    {J:ℂ→ℂ} (hJ0:J 0=0) (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {V0:Set ℂ} (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hJb:J b≠0)
    (hDiv:∃v∈actualLandedPhases d hd a (J b),∃w∈actualLandedPhases d hd a (J b),v≠w)
    (hAway:∀j:ℕ,((criticalIter d c)^[n])^[j] 0≠b) :
    ∃ q:ℕ,2≤q ∧ ∃ H:ℂ→ℂ,∃ A B P Q:ℝ,
      BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) ∧
      (∀u∈actualLandedPhases d hd c b,
        H (u^(d^n))=(H u)^d ∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u))) ∧
      NextGap (landingAngles d hd c b) A B ∧ B<A+1 ∧
      (phaseAngle A)^(d^(n*q))=phaseAngle A ∧
      (∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n*q≤k) ∧
      (criticalIter d c)^[n] 0∈gapSector hd c b A B ∧
      NextGap (landingAngles d hd a (J b)) P Q ∧ Q<P+1 ∧
      ((H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
       (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P)) ∧
      J '' (littleFill L∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q ∧
      a∈gapSector hd a (J b) P Q ∧ 1<‖cycleMultiplier d a (J b) 1‖ ∧
      (phaseAngle P)^(d^q)=phaseAngle P ∧ (∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k) ∧
      (∀j:ℕ,((criticalIter d c)^[n])^[j+1] 0∈gapSector hd c b A B ↔
        (criticalIter d a)^[j] a∈gapSector hd a (J b) P Q) ∧
      ((criticalIter d c)^[n])^[q] 0∈gapSector hd c b B (A+1) := by
  obtain ⟨q,hq,H,hBij,_,_,hExact⟩:=actual_hybrid_intrinsic_divider_phase_bijection hd hn hc ha L hJc hJi hOpen
    hVo hKV hVU hConj hImg hb hPer hRep hJb hDiv
  have hPhase:∀u∈actualLandedPhases d hd c b,
      H (u^(d^n))=(H u)^d∧Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)):=
    fun u hu=>⟨(hExact u hu).1,(hExact u hu).2.2⟩
  obtain ⟨v,hv,w,hw,hvw⟩:=hDiv
  obtain ⟨u,hu,huE⟩:=hBij.surjOn hv
  obtain ⟨t,ht,htE⟩:=hBij.surjOn hw
  have hNe:u≠t:=fun he=>hvw (huE.symm.trans ((congrArg H he).trans htE))
  obtain ⟨A0,hA0eq⟩:=exists_real_angle hu.1
  obtain ⟨B0,hB0eq⟩:=exists_real_angle ht.1
  have hA0:A0∈landingAngles d hd c b:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A0)) _ _
    rw [hA0eq];exact hu.2
  have hB0:B0∈landingAngles d hd c b:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B0)) _ _
    rw [hB0eq];exact ht.2
  have hAB0:phaseAngle A0≠phaseAngle B0:=by rwa [hA0eq,hB0eq]
  have hAP0:(phaseAngle A0)^(d^(n*q))=phaseAngle A0:=by rw [hA0eq];exact (hExact u hu).2.1.1
  let y:ℂ:=(criticalIter d c)^[n] 0
  have hyK:y∈littleFill L:=littleFill_return_invariant L h0
  have hyG:y∈filledJuliaSet d c:=littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,y,hyK,rfl⟩)
  have hyne:y≠b:=by simpa only [iterate_one] using hAway 1
  obtain ⟨A,B,hG,hB1,hCritS⟩:=actual_connected_piece_inside_adjacent_gap hd (Nat.mul_pos hn (by omega:0<q))
    hc hPer hRep hA0 hB0 hAB0 hAP0 isPreconnected_singleton (singleton_nonempty y)
    (singleton_subset_iff.mpr hyG) (fun he=>hyne (mem_singleton_iff.1 he).symm)
  have hCrit:y∈gapSector hd c b A B:=hCritS (mem_singleton y)
  have hAp:= (hExact (phaseAngle A) ⟨norm_phaseAngle A,hG.1⟩).2.1
  obtain ⟨P,Q,hPQ,hQ1,hEnds,hEq,haS,hRep',hPp,hPm,hRec,hOpp⟩:=
    actual_chart_characteristic_with_critical_orbit hd hn hq hc ha L h0 hb hPer hRep hJ0 hJc hJi hOpen
      hImg hVo hKV hVU hConj hBij hPhase hG hB1 hAp.1 hAp.2 hCrit hAway
  exact ⟨q,hq,H,A,B,P,Q,hBij,hPhase,hG,hB1,hAp.1,hAp.2,hCrit,hPQ,hQ1,hEnds,hEq,haS,hRep',hPp,hPm,hRec,hOpp⟩

end GeneralMultibrot.ActualIntrinsicDividerCharacteristic
