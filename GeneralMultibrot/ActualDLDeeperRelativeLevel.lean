/-
Exact deeper relative normalized Level and literal endpoint limits.
The global child stage period n*(m*q) is reduced to m*q, and the
marked divider has relative period m. Both actual critical-value
sectors are compared through the same homeomorphic chart; no
choice of symbolic tuning labels or orientation is assumed.
-/
module
public import GeneralMultibrot.ActualDLPositiveDeeperPhase
public import GeneralMultibrot.ActualDLModelLevelMark
public import GeneralMultibrot.ActualDLValueGapTransport
public import GeneralMultibrot.ActualDLRelativeModelLevel
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLPositiveDeeperPhase GeneralMultibrot.ActualDLDeeperPhaseBijection
open GeneralMultibrot.ActualDLModelLevelMark GeneralMultibrot.ActualDLValueGapTransport
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLRelativeModelLevel
open GeneralMultibrot.ActualGRModelStageRealization GeneralMultibrot.ActualGRModelPhaseTransport
open GeneralMultibrot.ActualDLValueChartPhaseBijection GeneralMultibrot.ActualAllResidueParentChart
open GeneralMultibrot.ActualGRForwardNestedReturn GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualHybridSideNoncollapseConverse GeneralMultibrot.ActualHybridPositivePhaseChart
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CutTopology GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualDLDeeperRelativeLevel
set_option maxHeartbeats 3200000

/-- Full actual model realization of the next satellite Level after
normalization by an arbitrarily earlier physical parent, retaining
both circular endpoints and exact J-image of the child filled set. -/
theorem actual_deeper_relative_model_level {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d n c)(O:MarkedReturnData d (n*m) c)(C:MarkedReturnData d (n*(m*q)) c)
    (hOld:littleFill O.L⊆littleFill P.L)(hChild:littleFill C.L⊆littleFill O.L)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    {A B:ℝ}(G:Level (n:=n*(m*q)) hd c y A B (criticalIter d c ''littleFill C.L))
    (hyPer:ExactPeriodicPoint d c y (n*m))
    (hAP:(phaseAngle A)^(d^(n*(m*q)))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n*(m*q)≤k):
    let y':=J ((criticalIter d c)^[n-1] y)
    ∃ R:MarkedReturnData d (m*q) a,∃ A' B':ℝ,
      littleFill R.L=J ''littleFill C.L∧
      Nonempty (Level (n:=m*q) hd a y' A' B' (criticalIter d a ''littleFill R.L))∧
      (phaseAngle A')^(d^(m*q))=phaseAngle A'∧
      (∀k:ℕ,0<k→(phaseAngle A')^(d^k)=phaseAngle A'→m*q≤k)∧
      ((Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*A)))) (𝓝[>] 0) (𝓝 (phaseAngle A'))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*B)))) (𝓝[>] 0) (𝓝 (phaseAngle B')))∨
       (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*A)))) (𝓝[>] 0) (𝓝 (phaseAngle B'))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*B)))) (𝓝[>] 0) (𝓝 (phaseAngle A')))):=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let v:=n*m-1
  let b:=f^[v] y
  let T:ℂ→ℂ:=J∘f^[n-1]
  let K:=f ''littleFill P.L
  let Kc:=f ''littleFill C.L
  have hp:0<n*m:=Nat.mul_pos hn hm
  have hq0:0<q:=by omega
  have hSub:littleFill C.L⊆littleFill P.L:=hChild.trans hOld
  have hbF:f b=y:=by
    change f (f^[v] y)=y
    rw[←iterate_succ_apply' f v y,show v.succ=n*m by dsimp[v];omega]
    exact hyPer.periodic.2
  have hbC:b∈littleFill C.L:=by
    have hFull:=actual_first_phase_fill_full_preimage hd G.pos C.L C.component C.zero
    apply hFull ▸ (show b∈f⁻¹'Kc from by change f b∈Kc;rw[hbF];exact G.oldPoint)
  have hbK:b∈littleFill P.L:=hSub hbC
  have hbP:ExactPeriodicPoint d c b (n*m):=exact_periodic_shift hyPer v
  have hyRep:1<‖cycleMultiplier d c y (n*m)‖:=hc.2.1 y _ hyPer.periodic
  have hyMu:cycleMultiplier d c y (n*m)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne')
  let A0:ℝ:=(d:ℝ)^v*A
  let B0:ℝ:=(d:ℝ)^v*B
  have hA0:A0∈landingAngles d hd c b:=actual_ray_shift_lands hd hc.1 G.gap.1
  have hB0:B0∈landingAngles d hd c b:=actual_ray_shift_lands hd hc.1 G.gap.2.1
  have hPer0:=actual_orbit_angle_exact_period hd hc.1 hyPer hyMu G.pos G.gap.1 hAP hAM v hA0
  have hA0E:phaseAngle A0=(phaseAngle A)^(d^v):=by
    dsimp[A0];rw[show (d:ℝ)^v=((d^v:ℕ):ℝ) by simp,phaseAngle_pow]
  have hB0E:phaseAngle B0=(phaseAngle B)^(d^v):=by
    dsimp[B0];rw[show (d:ℝ)^v=((d^v:ℕ):ℝ) by simp,phaseAngle_pow]
  have hAB0:phaseAngle A0≠phaseAngle B0:=by
    intro he
    have hMuV:=periodic_orbit_nonzero_multiplier hd hyPer.periodic hyMu v
    exact phaseAngle_ne_of_strict_turn G.gap.2.2.1 G.short
      (landing_power_injective hd (globalChart d hd) hc.1 hMuV (norm_phaseAngle A) (norm_phaseAngle B) G.gap.1 G.gap.2.1 (hA0E.symm.trans (he.trans hB0E)))
  let C':MarkedReturnData d ((n*m)*q) c:=(Nat.mul_assoc n m q).symm ▸ C
  have hCeq:littleFill C'.L=littleFill C.L:=markedReturn_cast_fill_eq (Nat.mul_assoc n m q).symm C
  have hCh:littleFill C'.L⊆littleFill O.L:=hCeq.symm ▸ hChild
  have hbC':b∈littleFill C'.L:=hCeq.symm ▸ hbC
  have hA0P:(phaseAngle A0)^(d^((n*m)*q))=phaseAngle A0:=by simpa only[Nat.mul_assoc] using hPer0.1
  have hA0M:∀k:ℕ,0<k→(phaseAngle A0)^(d^k)=phaseAngle A0→(n*m)*q≤k:=by simpa only[Nat.mul_assoc] using hPer0.2
  obtain ⟨H,hH,hHL⟩:=actual_deeper_zero_phase_bijection hd hn hm hq hc ha P O C' hOld hCh hbC' hbP hA0 hB0 hAB0 hA0P hA0M J hConj hImg
  obtain ⟨hT,Gmap,hMap,hGL⟩:=actual_positive_deeper_phase_bijection hd hn hm hq hc ha P hbK hbP hbF hA0 hA0P J hConj hImg H hH hHL
  change T y=g (J b) at hT
  obtain ⟨R,hR⟩:=actual_forward_nested_little_return hd hn (Nat.mul_pos hm hq0) P C hSub J hJ0 hConj
  obtain ⟨hM,α,β,hα,hβ,hNe,hαP,hαM⟩:=actual_relative_satellite_phase_pair hd hn hm hq hc ha.1 P O C' hOld hCh hbC' hbP hA0 hB0 hAB0 hA0P hA0M J hConj hImg
  have hbR:J b∈littleFill R.L:=hR.symm ▸ mem_image_of_mem J hbC
  obtain ⟨S,hS,hSy,⟨N₀⟩⟩:=actual_stage_model_value_mark hd hq E hE ha hM R hbR hα hβ hNe hαP hαM
  let N:Level (n:=m*q) hd a (T y) S.A S.B (g ''littleFill R.L):=by rw[hT];exact N₀
  obtain ⟨V,V',hTail,hKcomp,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTimg,hTconj,_⟩:=
    actual_parent_chart_every_residue (i:=0) hd hn hn P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap W hW) P.L.Uopen
      (littleFill_subset_U P.L) (subset_refl _) hConj hImg
  have hK0:K⊆V':=by simpa only[Nat.zero_add,iterate_one] using hKV
  have hKcomp':IsCompact K:=by simpa only[Nat.zero_add,iterate_one] using hKcomp
  have hKG':K⊆filledJuliaSet d c:=by simpa only[Nat.zero_add,iterate_one] using hKG
  have hTi':InjOn T V:=hTi
  have hTc':ContinuousOn T V:=hTc
  have hTo':∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (T ''W):=hTo
  have hImg':T ''K=filledJuliaSet d a:=by simpa only[Nat.sub_zero,Nat.zero_add,iterate_one] using hTimg
  have hyK:y∈K:=image_mono hSub G.oldPoint
  have hcK:c∈K:=image_mono hSub G.critical
  have hTcVal:T c=a:=by
    change J (f^[n-1] c)=a
    rw[←PolynomialCovering.criticalIter_zero (by omega:0<d) c,←iterate_succ_apply,show (n-1).succ=n by omega,
      hConj _ (littleFill_subset_U P.L P.zero),hJ0,PolynomialCovering.criticalIter_zero (by omega:0<d)]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc.1 hAL hBL
  have hcS:c∈inside hd c y A B:=by
    rcases closure_comp hLine.1 _ (G.closed_capture G.critical) with h|h
    · exact h
    · exact False.elim (G.avoidOrbit 0 (mem_singleton_iff.1 (hLine.2 ▸ (show c∈filledJuliaSet d c∩cut hd c y A B from ⟨G.global G.critical,h⟩))))
  have hUA:phaseAngle A∈actualLandedPhases d hd c y:=⟨norm_phaseAngle _,G.gap.1⟩
  have hUB:phaseAngle B∈actualLandedPhases d hd c y:=⟨norm_phaseAngle _,G.gap.2.1⟩
  have hAPhase:Tendsto (fun t=>globalPhi d hd a (T (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle A))):=by
    simpa only[physicalStrip_eq_angle_ray] using (hGL _ hUA).2
  have hBPhase:Tendsto (fun t=>globalPhi d hd a (T (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle B))):=by
    simpa only[physicalStrip_eq_angle_ray] using (hGL _ hUB).2
  have hNphase:Gmap (phaseAngle A)≠Gmap (phaseAngle B):=fun h=>phaseAngle_ne_of_strict_turn G.gap.2.2.1 G.short (hMap.injOn hUA hUB h)
  have hSides:=actual_distinct_intrinsic_phases_two_sides hd hc.1 ha.1 G.gap.2.2.1 G.short hAL hBL hKcomp' hyK hKG'
    hVo (hK0.trans hV'V) hTc' hTi' hTo' hImg' (hMap.mapsTo hUA).1 (hMap.mapsTo hUB).1 hNphase hAPhase hBPhase
  obtain ⟨D₁,D₂,hD,hD2,hEnds,_,haS⟩:=actual_value_chart_adjacent_pair hd hc.1 ha.1 hKcomp' hKG' hyK hVo hcK hTcVal hTc' hTi'
    hTo' hImg' (hK0.trans hV'V) hMap (fun u hu=>(hGL u hu).2) G.gap G.short hcS hSides
  have hNA:Tendsto (fun t=>physicalStrip hd a (t,S.A)) (𝓝[>] 0) (𝓝 (T y)):=by simp only[physicalStrip_eq_angle_ray];exact N.gap.1
  have hNB:Tendsto (fun t=>physicalStrip hd a (t,S.B)) (𝓝[>] 0) (𝓝 (T y)):=by simp only[physicalStrip_eq_angle_ray];exact N.gap.2.1
  have hNline:=actual_closed_pair_line hd ha.1 hNA hNB
  have haN:a∈inside hd a (T y) S.A S.B:=by
    rcases closure_comp hNline.1 _ (N.closed_capture N.critical) with h|h
    · exact h
    · exact False.elim (N.avoidOrbit 0 (mem_singleton_iff.1 (hNline.2 ▸ (show a∈filledJuliaSet d a∩cut hd a (T y) S.A S.B from ⟨N.global N.critical,h⟩))))
  have hMatch:=actual_shared_adjacent_gap_marks_equal hd ha.1 hD hD2 N.gap N.short ⟨a,haS,haN⟩
  have hl':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*A)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle A))):=
    (actual_shifted_phase_limit_iff (k:=n-1) hd hc.1 J A).1 hAPhase
  have hr':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*B)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle B))):=
    (actual_shifted_phase_limit_iff (k:=n-1) hd hc.1 J B).1 hBPhase
  refine ⟨R,S.A,S.B,hR,⟨N⟩,S.AP,S.AM,?_⟩
  rcases hEnds with h|h
  · exact Or.inl ⟨(h.1.trans hMatch.1) ▸ hl',(h.2.trans hMatch.2) ▸ hr'⟩
  · exact Or.inr ⟨(h.1.trans hMatch.2) ▸ hl',(h.2.trans hMatch.1) ▸ hr'⟩

end GeneralMultibrot.ActualDLDeeperRelativeLevel
