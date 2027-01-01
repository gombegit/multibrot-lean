/- Literal relative old-stage mark correspondence on the
SAME fixed original prefix ModelChart. The true physical
zero-anchor is in the actual child fill, the actual chosen
model CellSystem divider is identified by lower-period
uniqueness, and every relative original value phase is the
one exact marked model orbit. The complete global ray family
transfers on that same orbit, after shrinking only the
physical PL collar with exact unchanged fill. -/
module
public import GeneralMultibrot.ActualB13RelativeStageOldMatchLocalChart
public import GeneralMultibrot.ActualB13ModelRawAnchorOrbit
public import GeneralMultibrot.ActualShortestPortraitSector
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_tracked_return_little_fill_period_cast {d p p':ℕ}{hd:2≤d}{c:ℂ}
    (h:p=p')(T:TrackedReturn d hd c p):
    littleFill ((h ▸ T:TrackedReturn d hd c p').L)=littleFill T.L:=by subst p';rfl

theorem actual_relative_stage_exact_model_old_marks {d N p q:ℕ}(hd:2≤d)
    (hN:0<N)(hp:0<p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c y:ℂ}(hc:c∈RepellingInfinite d)
    (T:TrackedReturn d hd c N)(Ca:ModelChart T)(J:ℂ≃ₜℂ)(hJ:∀z,J z=Ca.J z)
    (Old:TrackedReturn d hd c (N*p))(Child:TrackedReturn d hd c (N*(p*q)))
    (hOld:littleFill Old.L⊆littleFill T.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hy:ExactPeriodicPoint d c y (N*p))(hyK:y∈criticalIter d c '' littleFill Child.L)
    {A B:ℝ}(hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^((N*p)*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→(N*p)*q≤k)
    (S:Stage hd E Ca.a p q)(L:LittleReturn d Ca.a (p*q))
    (hFill:littleFill L=stageZeroSurvivor S Ca.a)(hImg:Ca.J '' littleFill Child.L=littleFill L)
    {H:ℝ}{X:Set ℂ}(C:CellSystem hd Ca.a H L X):
    let f:=criticalIter d c
    let g:=criticalIter d Ca.a
    let z₀:=f^[N*p-1] y
    let V:=range (fun i:Fin p=>f^[N*(i.val+1)] z₀)
    let V':=range (fun i:Fin p=>g^[i.val] C.y)
    V⊆littleFill T.L∧Ca.J '' V=V'∧TrueGlobalMarkMatch hd c Ca.a Ca.J V V'∧
      ∀i:Fin p,Ca.J ((criticalIter d c)^[N*(i.val+1)-1] y)=(criticalIter d Ca.a)^[i.val] C.y:=by
  intro f g z₀ V V'
  let Child':TrackedReturn d hd c ((N*p)*q):=(Nat.mul_assoc N p q).symm ▸ Child
  have hCast:littleFill Child'.L=littleFill Child.L:=
    actual_tracked_return_little_fill_period_cast (Nat.mul_assoc N p q).symm Child
  have hyK':y∈criticalIter d c '' littleFill Child'.L:=by rwa[hCast]
  have hChild':littleFill (markedReturnOfTracked Child').L⊆littleFill (markedReturnOfTracked Old).L:=by
    change littleFill Child'.L⊆littleFill Old.L
    rwa[hCast]
  have hz0':z₀∈littleFill Child'.L:=actual_original_stage_zero_anchor_in_child (Nat.mul_pos hN hp) (by omega)
    Child'.L hy.periodic.2 hyK'
  have hz0:z₀∈littleFill Child.L:=hCast ▸ hz0'
  have hzPer:PeriodicPointOfPeriod d c z₀ (N*p):=(exact_periodic_shift hy (N*p-1)).periodic
  obtain ⟨hAll,hRange⟩:=actual_raw_anchor_orbit_equals_chosen_model_cell hd E hE T Ca Child
    (hChild.trans hOld) hz0 hzPer hp hq S L hFill hImg C
  obtain ⟨hV,hGlobal⟩:=actual_relative_stage_old_match_local_chart hd hN hp hq hc T Ca J hJ
    (markedReturnOfTracked Old) (markedReturnOfTracked Child') hOld hChild' hy hyK' hA hB hNe hPer hMin
  have hOrbit(i:Fin p):Ca.J (f^[N*(i.val+1)] z₀)=g^[i.val] C.y:=by
    rw[Function.iterate_mul]
    exact hAll i.val
  have hEq:Ca.J '' V=V':=by unfold V V';rw[←range_comp'];exact congrArg Set.range (funext hOrbit)
  have hJ':J=Ca.J:=funext hJ
  have hMatch:TrueGlobalMarkMatch hd c Ca.a Ca.J V V':=by
    rw[hJ',hEq] at hGlobal
    exact hGlobal
  refine ⟨hV,hEq,hMatch,?_⟩
  intro i
  rw[←actual_original_relative_value_residue hN hp hy.periodic.2 i.val]
  exact hOrbit i

end GeneralMultibrot.ActualNormalizedFilledEnd
