/- Arbitrary transported angles, not only the original short value
gap, have a canonical representative in one real turn. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_distinct_phase_one_turn {a b:ℝ}(h:phaseAngle a≠phaseAngle b):
    ∃j:ℤ,a<b+j∧b+j<a+1:=by
  let k:ℤ:=⌊b-a⌋
  have hk₁:(k:ℝ)≤b-a:=Int.floor_le _
  have hk₂:b-a<(k:ℝ)+1:=Int.lt_floor_add_one _
  have hlt:a<b-k:=by
    apply lt_of_le_of_ne (by linarith [hk₁])
    intro he
    apply h
    apply phaseAngle_eq_iff.2
    refine ⟨-k,?_⟩
    push_cast
    linarith
  refine ⟨-k,?_,?_⟩ <;> push_cast <;> linarith

end GeneralMultibrot.ActualNormalizedFilledEnd
