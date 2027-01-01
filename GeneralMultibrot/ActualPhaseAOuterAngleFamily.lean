/- Exact finite physical incident outer-access census at every
actual old-residue dividing point. All actual landing angles are
represented; the true period-p return induces the finite successor
through literal phaseAngle multiplication. -/
module
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualPositivePhaseAttachment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_phase_A_outer_angle_family {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}{X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(gL:ReturnGeom L)(gM:ReturnGeom M)
    (A:CellSystem hd c H L X)
    (B:CellSystem hd c H M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)(i:Fin p):
    let a:=(criticalIter d c)^[i.val] B.y
    ∃Θ:Fin q→ℝ,(∀j,Θ j∈landingAngles d hd c a)∧
      Injective (fun j=>phaseAngle (Θ j))∧
      (∀t∈landingAngles d hd c a,∃j,phaseAngle t=phaseAngle (Θ j))∧
      ∃next:Fin q→Fin q,∀j,phaseAngle ((d:ℝ)^p*Θ j)=phaseAngle (Θ (next j)):=by
  intro a
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy L M A B
  obtain ⟨_,⟨U,V,hGap,hInj,hCov,hSide⟩,_⟩:=actual_relative_marked_children_geometry hd hq i.isLt hc hPer
    L M gL.Ueq gL.Vconn gL.Vbounded gL.zero gM.Ueq gM.Vconn gM.Vbounded gM.Vfull gM.skip gM.zero
    hSub hY B.gap.1 B.phaseFixed B.phaseMinimal
  have hΘ:∀j,U j∈landingAngles d hd c a:=fun j=>(hGap j).1.1
  have hFix:(criticalIter d c)^[p] a=a:=(exact_periodic_shift hPer i.val).periodic.2
  have hForward(j:Fin q):(d:ℝ)^p*U j∈landingAngles d hd c a:=by
    have h:=actual_shifted_angle_lands (k:=p) hd hc.1 (hΘ j)
    rwa[hFix] at h
  choose next hNext using fun j=>hCov _ (hForward j)
  exact ⟨U,hΘ,hInj,hCov,next,hNext⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
