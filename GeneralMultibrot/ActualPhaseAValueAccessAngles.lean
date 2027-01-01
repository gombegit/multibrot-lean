/- Every actual ray landing at a point of the value petal distinct
from the dividing anchor has a genuine representative in the
characteristic angular gap. The complete raw-strip mark and exact
physical component, not arithmetic alone, force this. -/
module
public import GeneralMultibrot.ActualPhaseAValueSectorReservoir
public import GeneralMultibrot.ActualPartialGateInterval
public import GeneralMultibrot.ActualFiniteLandingPortrait
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDLBetaAngularWindow
open GeneralMultibrot.ActualPartialGateInterval GeneralMultibrot.ActualFiniteLandingPortrait
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_PhaseA_value_petal_in_characteristic_sector {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))(G:ReturnGeom Lmid)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))):
    (criticalIter d c ''littleFill Lmid)\{N.y}⊆inside hd c N.y N.A N.B:=by
  obtain ⟨hPer,hAY⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  let i:Fin (p*q):=⟨0,Nat.mul_pos hy.1 (by omega)⟩
  have hReserve:(N.marks i).x (N.reserved i)=N.y:=by simpa[i] using N.reserve i
  have hcK:c∈(criticalIter d c)^[i.val+1] ''littleFill Lmid:=by
    refine ⟨0,G.zero,?_⟩
    simp[i,criticalIter,zero_pow (by omega:0<d).ne']
  have h:=global_value_raw_sector_general hd hc hPer N.gap N.gapWidth N.valueIn
    (N.marks i) hReserve hcK
  simpa[i] using h.2

theorem actual_PhaseA_value_access_angle_normalization {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))(G:ReturnGeom Lmid)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    {v:ℂ}(hv:v∈criticalIter d c ''littleFill Lmid)(hvNe:v≠N.y)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c v):
    ∃α:ℝ,α∈Ioo N.A N.B∧α∈landingAngles d hd c v∧phaseAngle α=phaseAngle θ:=by
  have hV:=actual_PhaseA_value_petal_in_characteristic_sector hd hq hc hy Lold Lmid G St N
    ⟨hv,hvNe⟩
  have hRay:=actual_distinct_ray_whole_in_sector hd hc.1 hvNe.symm N.gap.1 N.gap.2.1 hθ
    ⟨v,⟨0,le_rfl,by simp[completedRay,extendLanding]⟩,hV⟩
  obtain ⟨k,hk⟩:=actual_inside_positive_angle_normalization (θ:=θ) hd hc.1 N.gap.2.2.1 N.gapWidth
    N.gap.1 N.gap.2.1 one_pos (hRay ⟨1,by norm_num,by simp[completedRay,extendLanding]⟩)
  refine ⟨θ-k,⟨by linarith[hk.1],by linarith[hk.2]⟩,?_,?_⟩
  · simpa only[sub_eq_add_neg,Int.cast_neg] using landingAngles_add_int hθ (-k)
  · simpa only[sub_eq_add_neg,Int.cast_neg] using phaseAngle_add_int θ (-k)

theorem actual_PhaseA_value_gap_both_fixed {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))):
    (phaseAngle N.A)^(d^(p*q))=phaseAngle N.A∧(phaseAngle N.B)^(d^(p*q))=phaseAngle N.B:=by
  obtain ⟨hp,_⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  have hμ:cycleMultiplier d c N.y p≠0:=norm_ne_zero_iff.1
    ((zero_lt_one.trans (hc.2.1 _ _ hp.periodic)).ne')
  exact ⟨N.phaseFixed,periodic_anchor_forces_every_landing_phase hd hc.1 hp hμ
    (Nat.mul_pos hp.1 (by omega)) (norm_phaseAngle N.A) (norm_phaseAngle N.B) N.gap.1 N.gap.2.1 N.phaseFixed⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
