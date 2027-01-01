/- All integer incidence data of the actual angular return are
constant through the center. In particular fixed-angle bins and
the positive one-step cyclic permutation are genuinely preserved. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleTracking
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingCircleIncidence
open UnboundedSiblingCircleLift UnboundedSiblingCircleExpansion UnboundedSiblingCircleTracking
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 1600000

def shiftSum (d:ℕ):ℕ→ℤ
  | 0=>0
  | q+1=>1+(d:ℤ)*shiftSum d q

theorem fixed_lift_iterate {d:ℕ} {θ t x:ℝ} (j:ℤ)
    (hFix:liftReturn d θ t x=x+j) (q:ℕ):
    (liftReturn d θ t)^[q] x=x+(shiftSum d q*j:ℤ):=by
  induction q with
  | zero=>simp [shiftSum]
  | succ q ih=>
    rw [iterate_succ_apply',ih,liftReturn_turn,hFix,shiftSum]
    push_cast
    ring

theorem fixed_mark_as_q_mark {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ) (t:Ico (0:ℝ) 1) (j:ℤ):
    markLift hd (q:=1) one_pos θ t j=markLift hd hq θ t (shiftSum d q*j):=by
  have hx:=markLift_eq hd (q:=1) one_pos θ t j
  let x:=markLift hd (q:=1) one_pos θ t j
  have hf:liftReturn d θ t x=x+j:=by
    change (liftReturn d θ t)^[1] x-x=j at hx
    rw [iterate_one] at hx
    linarith
  apply markLift_unique
  change (liftReturn d θ t)^[q] x-x=_
  rw [fixed_lift_iterate j hf q]
  ring

theorem fixed_bin_preserved {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ)
    (t u:Ico (0:ℝ) 1) (j k:ℤ)
    (hLeft:markLift hd (q:=1) one_pos θ t j<markLift hd hq θ t k)
    (hRight:markLift hd hq θ t k<markLift hd (q:=1) one_pos θ t (j+1)):
    markLift hd (q:=1) one_pos θ u j<markLift hd hq θ u k ∧
      markLift hd hq θ u k<markLift hd (q:=1) one_pos θ u (j+1) := by
  rw [fixed_mark_as_q_mark hd hq θ t j] at hLeft
  rw [fixed_mark_as_q_mark hd hq θ t (j+1)] at hRight
  have hMono:=markLift_strictMono hd hq θ t
  have ha:=hMono.lt_iff_lt.1 hLeft
  have hb:=hMono.lt_iff_lt.1 hRight
  rw [fixed_mark_as_q_mark hd hq θ u j,fixed_mark_as_q_mark hd hq θ u (j+1)]
  exact ⟨markLift_strictMono hd hq θ u ha,markLift_strictMono hd hq θ u hb⟩

theorem forward_phase_preserved {d q:ℕ} (hd:2≤d) (hq:0<q) (θ:ℝ)
    (t u:Ico (0:ℝ) 1) (j k:ℤ)
    (hPhase:phaseAngle (liftReturn d θ t (markLift hd hq θ t j))=phaseAngle (markLift hd hq θ t k)):
    phaseAngle (liftReturn d θ u (markLift hd hq θ u j))=phaseAngle (markLift hd hq θ u k) := by
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hPhase
  rw [markLift_forward,←markLift_period] at hm
  have hk: (d:ℤ)*j=k+((d:ℤ)^q-1)*m:=(markLift_strictMono hd hq θ t).injective hm
  rw [markLift_forward,hk,markLift_period,phaseAngle_add_int]

end GeneralMultibrot.UnboundedSiblingCircleIncidence
