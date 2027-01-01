/- Exact phase-zero divider anchors of every genuine satellite
Stage and genuine inclusion of consecutive critical-zero survivors.
The +1 critical-value marking is shifted back by the true return,
not by an arbitrary symbolic letter. -/
module
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualGRStageSemicontinuity
public import GeneralMultibrot.ActualCharacteristicSectorCore
public import GeneralMultibrot.ActualCharacteristicExactFill
public import GeneralMultibrot.ActualNestedNarrowValueSurvivors
public import GeneralMultibrot.ActualSatelliteStageConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualNestedNarrowValueSurvivors
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualGRStageZeroAnchors
set_option maxHeartbeats 1600000

/-- The actual critical-zero little fill at the source Stage has
the same dividing point's periodic predecessor. Two actual ray
phases are shifted by n-1 with the exact period preserved. -/
theorem actual_stage_zero_return_divider {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}{p q:ℕ}(S:Stage hd E c p q):
    ∃ R:MarkedReturnData d (p*q) c,littleFill R.L=stageZeroSurvivor S c ∧
      ∃ b:ℂ,b∈littleFill R.L∧ExactPeriodicPoint d c b p∧
        ∃ A B:ℝ,A∈landingAngles d hd c b∧B∈landingAngles d hd c b∧
          phaseAngle A≠phaseAngle B∧(phaseAngle A)^(d^(p*q))=phaseAngle A∧
          (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):=by
  let f:=criticalIter d c
  let n:=p*q
  obtain ⟨y,hy,hyR,hyA,hyB,_,L,hU,hVc,hVb,hVf,hSkip,h0,hyK,_,_,_,hEq,_,_⟩:=S.phase hE S.aInCopy S.a_ne_root
  have hyx:y=S.x:=tendsto_nhds_unique hyA S.aLeft
  have hXK:S.x∈f '' littleFill L:=hyx ▸ hyK
  have hK:stageZeroSurvivor S c=littleFill L:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw [←hEq]
    exact actual_first_phase_fill_full_preimage hd S.pos L hU h0
  let R:MarkedReturnData d n c:=⟨L,hU,hVc,hVb,hVf,hSkip,h0⟩
  let b:=f^[n-1] S.x
  have hb:b∈littleFill L:=by
    obtain ⟨z,hz,hzE⟩:=hXK
    change f^[n-1] S.x∈littleFill L
    rw [←hzE,←iterate_succ_apply,show (n-1).succ=n by have:=S.pos;omega]
    exact littleFill_return_invariant L hz
  have hp:ExactPeriodicPoint d c b p:=exact_periodic_shift S.xExact (n-1)
  let A:ℝ:=(d:ℝ)^(n-1)*S.A
  let B:ℝ:=(d:ℝ)^(n-1)*S.B
  have hA:A∈landingAngles d hd c b:=phase_lands_iterate hd S.aM S.aLeft (n-1)
  have hB:B∈landingAngles d hd c b:=phase_lands_iterate hd S.aM S.aRight (n-1)
  have hμ:cycleMultiplier d c S.x p≠0:=norm_ne_zero_iff.1 (by linarith[S.xRep])
  have hNe₀:phaseAngle S.A≠phaseAngle S.B:=by
    intro he
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
    have hk' : (k:ℝ)∈Ioo (-1:ℝ) 0:=by
      constructor <;> linarith[S.AB,S.short]
    have hl:(-1:ℤ)<k:=by exact_mod_cast hk'.1
    have hu:k<(0:ℤ):=by exact_mod_cast hk'.2
    omega
  have hNe:phaseAngle A≠phaseAngle B:=by
    intro he
    have he' := congrArg (fun u:ℂ=>u^d) he
    have hAP:phaseAngle A=(phaseAngle S.A)^(d^(n-1)):=by
      rw [show A=((d^(n-1):ℕ):ℝ)*S.A by dsimp[A];push_cast;rfl,phaseAngle_pow]
    have hBP:phaseAngle B=(phaseAngle S.B)^(d^(n-1)):=by
      rw [show B=((d^(n-1):ℕ):ℝ)*S.B by dsimp[B];push_cast;rfl,phaseAngle_pow]
    rw [hAP,hBP,←pow_mul,←pow_mul,←pow_succ,show (n-1)+1=n by have:=S.pos;omega,S.AP,S.BP] at he'
    exact hNe₀ he'
  obtain ⟨hAP,hAM⟩:=actual_orbit_angle_exact_period hd S.aM S.xExact hμ S.pos S.aLeft S.AP S.AM (n-1) hA
  exact ⟨R,hK.symm,b,hb,hp,A,B,hA,hB,hNe,hAP,hAM⟩

/-- Exact consecutive actual Stage critical-zero fills are nested.
This is a consequence of the genuine marked narrow *value* survivor
classification, lifted by the actual first complete preimage. -/
theorem actual_consecutive_stage_zero_survivors_nested {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(P:Stage hd E c p q)(C:Stage hd E c (p*q) s):
    stageZeroSurvivor C c⊆stageZeroSurvivor P c:=by
  unfold stageZeroSurvivor stageValueSurvivor
  intro z hz j
  exact subset_closure (actual_nested_narrow_value_survivors hd E hE P C (C.connected hE)
    C.aInCopy C.a_ne_root hz j)
end GeneralMultibrot.ActualGRStageZeroAnchors
