/-
Actual DL levels at all true RepellingInfinite parameters and exact
matching of the critical-value filled phase to the genuine Stage
survivor. This is the non-PCF case needed in bounded rigidity, not
only finite-center geometry.
-/
module
public import GeneralMultibrot.ActualDLLevelAlignment
public import GeneralMultibrot.ActualGRStageSemicontinuity
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLLevelAlignment
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLRepellingStageLevel
set_option maxHeartbeats 1300000

theorem actual_DL_level_at_repellingInfinite {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}
    (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈S.copy)(hR:c∈RepellingInfinite d)(hne:c≠S.r):
    ∃y,Nonempty (Level (n:=p*q) hd c y S.A S.B (stageValueSurvivor S c)):=by
  obtain ⟨y,K,⟨G⟩⟩:=actual_DL_level_of_stage S hE hc hne (fun y hy hRep k h=>by
    have hPer:orbitPoint d c (orbitPoint d c y 0) p=orbitPoint d c y 0:=by
      simpa only[orbitPoint_zero] using hy.periodic.2
    have hNo:=critical_orbit_cannot_meet_preperiodic hR hy.periodic.1 hPer (k+1)
    apply hNo
    change (criticalIter d c)^[k+1] 0=y
    rw[iterate_succ_apply,criticalIter_zero (by omega:0<d)]
    exact h)
  obtain ⟨L,hLU,hC,hBd,hF,hSkip,h0,hS⟩:=actual_stage_zero_survivor_is_littleFill hd E hE S hc hne
  have hcV:c∈stageValueSurvivor S c:=by
    have h0S:(0:ℂ)∈stageZeroSurvivor S c:=hS.symm ▸ h0
    change criticalIter d c 0∈stageValueSurvivor S c at h0S
    rwa[criticalIter_zero (by omega:0<d)] at h0S
  have hEq:K=stageValueSurvivor S c:=(actual_DL_level_matches_value_survivor hc.1 G S.AP rfl hcV).2
  exact ⟨y,⟨hEq ▸ G⟩⟩

/-- The entire actual value survivor is the literal critical-value
image of the actual zero survivor. -/
theorem actual_value_survivor_eq_image_zero {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a c:ℂ}
    (S:Stage hd E a p q):
    criticalIter d c ''stageZeroSurvivor S c=stageValueSurvivor S c:=by
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩;exact hw
  · intro hz
    obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq (z-c) (by omega:0<d)
    have he:criticalIter d c w=z:=by change w^d+c=z;rw[hw,sub_add_cancel]
    exact ⟨w,show criticalIter d c w∈stageValueSurvivor S c from he.symm ▸ hz,he⟩

end GeneralMultibrot.ActualDLRepellingStageLevel
