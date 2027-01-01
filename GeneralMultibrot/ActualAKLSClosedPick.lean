/- Möbius disk chart formulas on the genuine closed disk and in
a complex neighborhood of the unit circle. This removes a false
strict-interior assumption from the subsequent full Blaschke collar. -/
module
public import GeneralMultibrot.UnboundedA2SecondDomain

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedA2
namespace GeneralMultibrot.ActualAKLSClosedPick
set_option maxHeartbeats 1500000

lemma Pick_den_closed {a z:ℂ}(ha:‖a‖ < 1)(hz:‖z‖ ≤ 1):1-conj a*z≠0:=by
  intro he
  have h1:conj a*z=1:=by linear_combination -he
  have he':‖a‖*‖z‖=1:=by simpa only [norm_mul,norm_conj,norm_one] using congrArg norm h1
  have hL:‖a‖*‖z‖≤‖a‖:=by simpa using mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

lemma Pick_norm_defect {a z:ℂ}(h:1-conj a*z≠0):
    1-‖Pick.φ a z‖^2=(1-‖z‖^2)*(1-‖a‖^2)/‖1-conj a*z‖^2:=by
  have hN:=norm_pos_iff.2 h
  rw [Pick.φ,norm_div,div_pow,eq_div_iff (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),Pick.sq_one_sub]
  ring

lemma Pick_norm_le_one_closed {a z:ℂ}(ha:‖a‖ < 1)(hz:‖z‖ ≤ 1):‖Pick.φ a z‖ ≤ 1:=by
  have h:=Pick_norm_defect (Pick_den_closed ha hz)
  have h0:0≤(1-‖z‖^2)*(1-‖a‖^2)/‖1-conj a*z‖^2:=by
    apply div_nonneg (mul_nonneg _ _) (sq_nonneg _)
    · nlinarith [norm_nonneg z]
    · nlinarith [norm_nonneg a]
  nlinarith [norm_nonneg (Pick.φ a z)]

lemma Pick_norm_eq_one_circle {a z:ℂ}(ha:‖a‖ < 1)(hz:‖z‖=1):‖Pick.φ a z‖=1:=by
  have h:=Pick_norm_defect (Pick_den_closed ha hz.le)
  rw [hz,one_pow,sub_self,zero_mul,zero_div] at h
  nlinarith [norm_nonneg (Pick.φ a z)]

/-- Exact inverse Möbius identity wherever the first denominator
is nonzero. No disk premise for the second argument is necessary. -/
lemma Pick_inverse_of_den_ne {a z:ℂ}(ha:‖a‖ < 1)(h:1-conj a*z≠0):
    Pick.φ (-a) (Pick.φ a z)=z:=by
  have h1 : (1 : ℂ) - conj a * a ≠ 0 := Pick.den_ne ha ha
  have h2 : (1 : ℂ) - conj (-a) * Pick.φ a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [Pick.φ, map_neg]; field_simp; ring
  rw [show Pick.φ (-a) (Pick.φ a z) = (Pick.φ a z - -a) / (1 - conj (-a) * Pick.φ a z) from rfl, h2]
  have h3 : Pick.φ a z - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [Pick.φ, sub_neg_eq_add, div_add' _ _ _ h]; congr 1; ring
  rw [h3, div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ h1]

lemma Pick_inverse_closed {a z:ℂ}(ha:‖a‖ < 1)(hz:‖z‖ ≤ 1):
    Pick.φ (-a) (Pick.φ a z)=z:=
  Pick_inverse_of_den_ne ha (Pick_den_closed ha hz)

end GeneralMultibrot.ActualAKLSClosedPick
