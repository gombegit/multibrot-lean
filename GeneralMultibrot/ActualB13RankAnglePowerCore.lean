/- Exact real deck equation of a raw rank channel gives its
literal complex unit phase after return and after every
absolute physical phase shift. No angular-order guess. -/
module
public import GeneralMultibrot.ActualDynamicalRayOrder
@[expose] public section
noncomputable section
open Complex
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_rank_real_deck_power {d n:ℕ}{A u:ℝ}{k:ℤ}
    (h:(d:ℝ)^n*u=A+k):phaseAngle u^(d^n)=phaseAngle A:=by
  rw[←phaseAngle_pow,show (d^n:ℕ)*u=(d:ℝ)^n*u by norm_cast,h,phaseAngle_add_int]

theorem actual_rank_absolute_phase_power {d n i:ℕ}{A u:ℝ}{k:ℤ}
    (h:(d:ℝ)^n*u=A+k):
    phaseAngle ((d:ℝ)^i*u)^(d^n)=phaseAngle ((d:ℝ)^i*A):=by
  rw[show (d:ℝ)^i*u=(d^i:ℕ)*u by norm_cast,show (d:ℝ)^i*A=(d^i:ℕ)*A by norm_cast,
    phaseAngle_pow,phaseAngle_pow,←pow_mul,Nat.mul_comm, pow_mul,actual_rank_real_deck_power h]

end GeneralMultibrot.ActualNormalizedFilledEnd
