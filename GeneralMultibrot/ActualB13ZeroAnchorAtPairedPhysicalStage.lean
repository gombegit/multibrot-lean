/-  The SAME true physical Stage is valid at both original
parameters. Its zero-index divider and exact ray period at the
right parameter are recovered from its actual tracked zero fill,
without selecting a different right parameter Stage. -/
module
public import GeneralMultibrot.ActualB13StageAnchorsFromExactPhysicalFills
public import GeneralMultibrot.ActualGRStageZeroAnchors
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift phase_lands_iterate)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_zero_anchor_at_paired_physical_stage {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a c:ℂ}(hc:c∈RepellingInfinite d)(S:Stage hd E a p q)(hCopy:c∈S.copy)
    (R:TrackedReturn d hd c (p*q))(hFill:stageZeroSurvivor S c=littleFill R.L):
    ∃x∈littleFill R.L,ExactPeriodicPoint d c x p∧
      ∃A B:ℝ,A∈landingAngles d hd c x∧B∈landingAngles d hd c x∧
        phaseAngle A≠phaseAngle B∧(phaseAngle A)^(d^(p*q))=phaseAngle A∧
        (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):=by
  have hRoot:c≠S.r:=actual_stage_root_excluded_repelling_infinite S hc
  obtain ⟨y,hy,hyR,hyA,hyB,_,L,hU,hVc,hVb,hVf,hSkip,h0,hyK,_,_,_,hEq,_,_⟩:=S.phase hE hCopy hRoot
  have hKL:stageZeroSurvivor S c=littleFill L:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw[←hEq]
    exact GeneralMultibrot.ActualRawPhaseCapture.actual_first_phase_fill_full_preimage hd S.pos L hU h0
  have hyRFill:y∈criticalIter d c ''littleFill R.L:=by rw[←hFill,hKL];exact hyK
  let n:=p*q
  let f:=criticalIter d c
  let x:=f^[n-1] y
  have hx:x∈littleFill R.L:=by
    obtain ⟨w,hw,he⟩:=hyRFill
    dsimp[x]
    rw[←he,←iterate_succ_apply,show (n-1).succ=n by have:=S.pos;omega]
    exact littleFill_return_invariant R.L hw
  have hxP:ExactPeriodicPoint d c x p:=exact_periodic_shift hy (n-1)
  let A:ℝ:=(d:ℝ)^(n-1)*S.A
  let B:ℝ:=(d:ℝ)^(n-1)*S.B
  have hA:A∈landingAngles d hd c x:=phase_lands_iterate hd hc.1 hyA (n-1)
  have hB:B∈landingAngles d hd c x:=phase_lands_iterate hd hc.1 hyB (n-1)
  have hμ:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 (by linarith)
  have hNe:phaseAngle A≠phaseAngle B:=by
    intro he
    have h' := congrArg (fun u:ℂ=>u^d) he
    have hAP:phaseAngle A=(phaseAngle S.A)^(d^(n-1)):=by
      rw[show A=((d^(n-1):ℕ):ℝ)*S.A by dsimp[A];push_cast;rfl,phaseAngle_pow]
    have hBP:phaseAngle B=(phaseAngle S.B)^(d^(n-1)):=by
      rw[show B=((d^(n-1):ℕ):ℝ)*S.B by dsimp[B];push_cast;rfl,phaseAngle_pow]
    rw[hAP,hBP,←pow_mul,←pow_mul,←pow_succ,show (n-1)+1=n by have:=S.pos;omega,S.AP,S.BP] at h'
    exact (phaseAngle_ne_of_strict_turn S.AB S.B1) h'
  obtain ⟨hAP,hAM⟩:=actual_orbit_angle_exact_period hd hc.1 hy hμ S.pos hyA S.AP S.AM (n-1) hA
  exact ⟨x,hx,hxP,A,B,hA,hB,hNe,hAP,hAM⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
