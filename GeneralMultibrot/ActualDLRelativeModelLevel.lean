/-
The relative fixed portrait and actual normalized satellite level
of the positive old phase. Both characteristic endpoints are
transported (in either orientation), and the resulting little fill
is exactly the genuine forward hybrid image of the physical child.
-/
module
public import GeneralMultibrot.ActualDLValueChartCharacteristic
public import GeneralMultibrot.ActualDLValueChartPhaseBijection
public import GeneralMultibrot.ActualDLModelLevel
public import GeneralMultibrot.ActualDLLevelAlignment
public import GeneralMultibrot.ActualAllResidueParentChart
public import GeneralMultibrot.ActualGRForwardNestedReturn
public import GeneralMultibrot.ActualLittleFillCanonicalEquality
public import GeneralMultibrot.ActualNarrowCopyLocus
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLValueChartCharacteristic GeneralMultibrot.ActualDLValueChartPhaseBijection
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLModelLevel GeneralMultibrot.ActualDLLevelAlignment
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.ActualChildReturnGapAssignment
open GeneralMultibrot.ActualGRForwardNestedReturn GeneralMultibrot.ActualLittleFillCanonicalEquality
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRLocalControlledReturn GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.ActualHybridSideNoncollapseConverse GeneralMultibrot.ActualHybridPositivePhaseChart
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CutTopology GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCFreeGapPullback
namespace GeneralMultibrot.ActualDLRelativeModelLevel
set_option maxHeartbeats 3500000

/-- Literal physical child to normalized fixed satellite level, with
both endpoint limits retained for every later raw-strip comparison. -/
theorem actual_relative_model_level {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d p c)(C:MarkedReturnData d (p*q) c)
    (hSub:littleFill C.L⊆littleFill P.L)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    {A B:ℝ}(G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill C.L))
    (hyPer:ExactPeriodicPoint d c y p)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):
    let y':=J (((criticalIter d c)^[p-1]) y)
    ∃ A' B':ℝ,∃ L:LittleReturn d a q,
      L.U=connectedComponentIn (((criticalIter d a)^[q]) ⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀z∈L.U,∀k:ℕ,0<k→k<q→(criticalIter d a)^[k] z≠0)∧
      (0:ℂ)∈littleFill L∧
      littleFill L=J ''littleFill C.L∧
      Nonempty (Level (n:=q) hd a y' A' B' (criticalIter d a ''littleFill L))∧
      (phaseAngle A')^(d^q)=phaseAngle A'∧
      (∀k:ℕ,0<k→(phaseAngle A')^(d^k)=phaseAngle A'→q≤k)∧
      ((Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(p-1)*A)))) (𝓝[>] 0) (𝓝 (phaseAngle A'))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(p-1)*B)))) (𝓝[>] 0) (𝓝 (phaseAngle B')))∨
       (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(p-1)*A)))) (𝓝[>] 0) (𝓝 (phaseAngle B'))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(p-1)*B)))) (𝓝[>] 0) (𝓝 (phaseAngle A')))):=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let v:=p-1
  let b:=f^[v] y
  let H:ℂ→ℂ:=J∘f^[v]
  let K:=f ''littleFill P.L
  let Kc:=f ''littleFill C.L
  let q0:=Nat.pos_of_ne_zero (show q≠0 by omega)
  have hY:y∈K:=image_mono hSub G.oldPoint
  have hbF:f b=y:=by change f (f^[v] y)=y;rw[←iterate_succ_apply' f v y,show v.succ=p by dsimp[v];omega];exact hyPer.periodic.2
  have hbC:b∈littleFill C.L:=by
    have hFull:=actual_first_phase_fill_full_preimage hd G.pos C.L C.component C.zero
    apply hFull ▸ (show b∈f⁻¹'Kc from by change f b∈Kc;rw[hbF];exact G.oldPoint)
  have hbK:b∈littleFill P.L:=hSub hbC
  have hbP:ExactPeriodicPoint d c b p:=exact_periodic_shift hyPer v
  have hyRep:1<‖cycleMultiplier d c y p‖:=hc.2.1 y p hyPer.periodic
  have hbRep:1<‖cycleMultiplier d c b p‖:=hc.2.1 b p hbP.periodic
  have hyMu:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne')
  let A0:ℝ:=(d:ℝ)^v*A
  have hA0:A0∈landingAngles d hd c b:=actual_ray_shift_lands hd hc.1 G.gap.1
  have hPer0:=actual_orbit_angle_exact_period hd hc.1 hyPer hyMu G.pos G.gap.1 hAP hAM v hA0
  have hAdj₀:∀U V:ℝ,NextGap (landingAngles d hd c b) U V→V<U+1→b∈closure (littleFill P.L∩inside hd c b U V):=
    (actual_child_return_assigns_all_gaps_and_two_sides hd hq hc.1 hbP hbRep P.L C.L C.component
      C.connected C.bounded C.full C.skip C.zero
      (show b∈f^[0] ''littleFill C.L by simpa using hbC)
      (show f^[0] ''littleFill C.L⊆littleFill P.L by simpa using hSub) hA0 hPer0.1 hPer0.2).2 |> fun h U V hG hB1=>(h U V hG hB1).1
  obtain ⟨Gmap,hBij,hPhase⟩:=actual_value_chart_phase_bijection hd hp hq hc ha.1 P.L J hConj hImg hY hyPer G.gap.1 hAP hAM hAdj₀
  obtain ⟨V,V',hTail,hKcomp,hKG,hVo,hV'o,hKV,hV'V,hHc,hHi,hHo,hHim,hHconj,_⟩:=
    actual_parent_chart_every_residue (i:=0) hd hp hp P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap W hW) P.L.Uopen
      (littleFill_subset_U P.L) (subset_refl _) hConj hImg
  have hK0:K⊆V':=by simpa only[Nat.zero_add,iterate_one] using hKV
  have hKcomp':IsCompact K:=by simpa only[Nat.zero_add,iterate_one] using hKcomp
  have hKG':K⊆filledJuliaSet d c:=by simpa only[Nat.zero_add,iterate_one] using hKG
  have hHImg:H ''K=filledJuliaSet d a:=by simpa only[Nat.sub_zero,Nat.zero_add,iterate_one] using hHim
  have hHc':ContinuousOn H V:=hHc
  have hHi':InjOn H V:=hHi
  have hHo':∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (H ''W):=hHo
  have hHconj':∀z∈V',H (F z)=g (H z):=hHconj
  have hcK:c∈K:=image_mono hSub G.critical
  have hHcVal:H c=a:=by
    change J (f^[v] c)=a
    rw[←PolynomialCovering.criticalIter_zero (by omega:0<d) c,←iterate_succ_apply,show v.succ=p by dsimp[v];omega,
      hConj _ (littleFill_subset_U P.L P.zero),hJ0,PolynomialCovering.criticalIter_zero (by omega:0<d)]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc.1 hAL hBL
  have hcS:c∈inside hd c y A B:=by
    have hh:=G.closed_capture G.critical
    rcases closure_comp hLine.1 _ hh with h|h
    · exact h
    · have he:c=y:=mem_singleton_iff.1 (hLine.2 ▸ (show c∈filledJuliaSet d c∩cut hd c y A B from ⟨G.global G.critical,h⟩))
      exact False.elim (G.avoidOrbit 0 he)
  have hUA:phaseAngle A∈actualLandedPhases d hd c y:=⟨norm_phaseAngle _,G.gap.1⟩
  have hUB:phaseAngle B∈actualLandedPhases d hd c y:=⟨norm_phaseAngle _,G.gap.2.1⟩
  have hL0:= (hPhase _ hUA).2
  have hR0:= (hPhase _ hUB).2
  have hL:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle A))):=by
    simpa only[physicalStrip_eq_angle_ray] using hL0
  have hR:Tendsto (fun t=>globalPhi d hd a (H (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle B))):=by
    simpa only[physicalStrip_eq_angle_ray] using hR0
  have hNphase:Gmap (phaseAngle A)≠Gmap (phaseAngle B):=fun h=>phaseAngle_ne_of_strict_turn G.gap.2.2.1 G.short (hBij.injOn hUA hUB h)
  have hSides:=actual_distinct_intrinsic_phases_two_sides hd hc.1 ha.1 G.gap.2.2.1 G.short hAL hBL hKcomp' hY hKG'
    hVo (hK0.trans hV'V) hHc' hHi' hHo' hHImg (hBij.mapsTo hUA).1 (hBij.mapsTo hUB).1 hNphase hL hR
  obtain ⟨A',B',hG,hB1,hEnds,hSel,haS,hRep,hAP',hAM',_⟩:=
    actual_value_chart_characteristic hd hp hq hc.1 ha.1 hKcomp' hKG' hY hVo hcK hyPer hyRep
      hHcVal hHc' hHi' hHo' hHImg hV'o hK0 hV'V hHconj' hBij hPhase G.gap G.short hAP hAM hcS hSides
  have hFix:g (H y)=H y:=by rw[←hHconj' _ (hK0 hY)];exact congrArg H hyPer.periodic.2
  have hKF:MapsTo F K K:=by
    rintro z ⟨w,hw,rfl⟩
    exact ⟨F w,littleFill_return_invariant P.L hw,Commute.self_iterate f p w⟩
  have hAdvance:∀j:ℕ,∀z∈K,H (F^[j] z)=g^[j] (H z):=by
    intro j;induction j with
    | zero=>intro z hz;rfl
    | succ j ih=>intro z hz;rw[iterate_succ_apply',iterate_succ_apply',hHconj' _ (hK0 ((hKF.iterate j) hz)),ih _ hz]
  have hOrb:∀j:ℕ,(g^[q])^[j] a∈inside hd a (H y) A' B':=by
    intro j
    let z:ℂ:=(f^[p*q])^[j] c
    have hzK:z∈Kc:=(G.invariant.iterate j) G.critical
    have hzOld:z∈K:=image_mono hSub hzK
    have hzS:z∈inside hd c y A B:=by
      rcases closure_comp hLine.1 _ (G.closed_capture hzK) with h|h
      · exact h
      · have he:z=y:=mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c y A B from ⟨G.global hzK,h⟩))
        exact False.elim (G.avoidOrbit (p*q*j) (by simpa only[z,iterate_mul] using he))
    have hzImg:H z∈H ''(K∩inside hd c y A B):=mem_image_of_mem H ⟨hzOld,hzS⟩
    change H z∈H ''(K∩gapSector hd c y A B) at hzImg
    rw[hSel] at hzImg
    have he:H z=(g^[q])^[j] a:=by
      change H ((f^[p*q])^[j] c)=(g^[q])^[j] a
      rw[iterate_mul f p q,←iterate_mul F q j,hAdvance _ c hcK,hHcVal,iterate_mul]
    exact he ▸ hzImg.2
  have hReg:∀k:ℕ,g^[k] a≠H y:=by
    intro k h
    have hNo:=critical_orbit_cannot_meet_preperiodic ha (m:=0) (n:=1) one_pos (by rw[orbitPoint_zero];exact hFix) (k+1)
    apply hNo
    change g^[k+1] 0=H y
    rw[iterate_succ_apply,show g 0=a from PolynomialCovering.criticalIter_zero (by omega:0<d) a,h]
  obtain ⟨L,hU,hVc,hVb,hVf,hSkip,h0,⟨N⟩⟩:=actual_DL_normalized_model_level hd hq ha.1 hFix hRep hG hB1 hAP' hAM' hOrb hReg
  obtain ⟨R,hRFill⟩:=actual_forward_nested_little_return hd hp q0 P C hSub J hJ0 hConj
  have hJbR:J b∈littleFill R.L:=hRFill.symm ▸ mem_image_of_mem J hbC
  have hYImg:H y∈g ''littleFill R.L:=by
    obtain ⟨z,hz,he⟩:=G.oldPoint
    refine ⟨J z,hRFill.symm ▸ mem_image_of_mem J hz,?_⟩
    change criticalIter d a (J z)=J (f^[v] y)
    rw[←hConj z (littleFill_subset_U P.L (hSub hz))]
    change J (f^[p] z)=J (f^[v] y)
    change f z=y at he
    rw[←he,←iterate_succ_apply f v z,show v.succ=p by dsimp[v];omega]
  have hFixQ:g^[q] (H y)=H y:=Function.iterate_fixed hFix q
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd q0 ha R.L R.component R.connected R.bounded R.full R.skip R.zero
    hYImg hG.2.2.1 hB1 hG.1 hG.2.1 hAP' hFixQ haS
  let Z:Set ℂ:={z|∀j:ℕ,(g^[q])^[j] z∈closure (narrowPuzzle hd a q A' B')}
  have haZ:a∈Z:=by
    intro j
    apply subset_closure
    have hh:=hRec.2 j
    change g^[q*j+1] 0∈narrowPuzzle hd a q A' B' at hh
    rw[iterate_succ_apply,show g 0=a from PolynomialCovering.criticalIter_zero (by omega:0<d) a,iterate_mul] at hh
    exact hh
  have hVal: g ''littleFill L=Z:=(actual_DL_level_matches_value_survivor ha.1 N hAP' rfl haZ).2
  have hSubR:littleFill R.L⊆littleFill L:=by
    intro z hz
    have hF:g z∈Z:=by
      intro j
      apply hRec.1
      refine ⟨_,(show MapsTo (g^[q]) (littleFill R.L) (littleFill R.L) from fun _ hz=>littleFill_return_invariant R.L hz).iterate j hz,?_⟩
      exact ((Commute.self_iterate g q).iterate_right j) z
    have hPre:=actual_first_phase_fill_full_preimage hd q0 L hU h0
    apply hPre ▸ (show z∈g⁻¹'(g ''littleFill L) from by change g z∈g ''littleFill L;rw[hVal];exact hF)
  have hEq:=actual_little_fill_eq_from_containment hd q0 R.L L R.component hU R.connected hVc R.bounded hVb R.full hVf R.skip hSkip R.zero
    (hSubR.trans (littleFill_subset_U L))
  refine ⟨A',B',L,hU,hVc,hVb,hVf,hSkip,h0,hEq.trans hRFill,⟨N⟩,hAP',hAM',?_⟩
  have hl':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^v*A)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle A))):=
    (actual_shifted_phase_limit_iff (k:=v) hd hc.1 J A).1 hL
  have hr':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^v*B)))) (𝓝[>] 0) (𝓝 (Gmap (phaseAngle B))):=
    (actual_shifted_phase_limit_iff (k:=v) hd hc.1 J B).1 hR
  rcases hEnds with h|h
  · exact Or.inl ⟨h.1 ▸ hl',h.2 ▸ hr'⟩
  · exact Or.inr ⟨h.1 ▸ hl',h.2 ▸ hr'⟩

end GeneralMultibrot.ActualDLRelativeModelLevel
