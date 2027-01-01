/- Actual normalized attachment separation for the exact sequence j/(2j+1). -/
module
public import GeneralMultibrot.ActualNormalizedAttachmentMark
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
noncomputable section
open Complex
open scoped Real
namespace GeneralMultibrot.ActualOddSatelliteSeparation

theorem unit_power_distance_le (k : ℕ) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z^k-w^k‖ ≤ (k:ℝ)*‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : z^(k+1)-w^(k+1)=z*(z^k-w^k)+(z-w)*w^k := by rw [pow_succ, pow_succ]; ring
    rw [h]
    calc
      ‖z*(z^k-w^k)+(z-w)*w^k‖ ≤ ‖z*(z^k-w^k)‖+‖(z-w)*w^k‖ := norm_add_le _ _
      _ = ‖z^k-w^k‖+‖z-w‖ := by rw [norm_mul,norm_mul,norm_pow,hz,hw,one_pow,one_mul,mul_one]
      _ ≤ (k:ℝ)*‖z-w‖+‖z-w‖ := add_le_add_left ih _
      _ = ((k+1:ℕ):ℝ)*‖z-w‖ := by push_cast; ring

theorem odd_multiplier_separated (j : ℕ) (hj : 1≤j) :
    √3 ≤ ‖Complex.exp (Complex.I * ((2*Real.pi*(j:ℝ)/(2*j+1):ℝ):ℂ)) - 1‖ := by
  have hjr : (1:ℝ)≤j := by exact_mod_cast hj
  have h0 : (0:ℝ) < 2*(j:ℝ)+1 := by positivity
  have h1 : Real.pi/3 ≤ Real.pi*(j:ℝ)/(2*j+1) := by
    rw [le_div_iff₀ h0]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hjr)]
  have h2 : Real.pi*(j:ℝ)/(2*j+1) ≤ Real.pi/2 := by
    rw [div_le_iff₀ h0]
    nlinarith [Real.pi_pos]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : Real.sin (Real.pi/3) ≤ Real.sin (Real.pi*(j:ℝ)/(2*j+1)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
  rw [Real.sin_pi_div_three] at hs
  have hs0 : 0 ≤ Real.sin (Real.pi*(j:ℝ)/(2*j+1)) := le_trans (by positivity) hs
  rw [show (2*Real.pi*(j:ℝ)/(2*j+1))/2 = Real.pi*(j:ℝ)/(2*j+1) by ring,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  linarith

theorem odd_all_normalized_roots_separated {d j:ℕ} (hd:2≤d) (hj:1≤j)
    {ζ ω:ℂ} (hζ:‖ζ‖=1) (hω:ω^(d-1)=1)
    (hmark:ζ^(d-1)=Complex.exp (Complex.I * ((2*Real.pi*(j:ℝ)/(2*j+1):ℝ):ℂ))) :
    √3 / ((d-1:ℕ):ℝ) ≤ ‖ζ-ω‖ := by
  have hk : 0 < d-1 := by omega
  have hkR : (0:ℝ)<((d-1:ℕ):ℝ) := by exact_mod_cast hk
  have hωn : ‖ω‖^(d-1)=1 := by rw [←norm_pow,hω,norm_one]
  have hw : ‖ω‖=1 := by
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hk.ne').1 hωn
  have hl := unit_power_distance_le (d-1) hζ hw
  rw [hmark,hω] at hl
  rw [div_le_iff₀ hkR,mul_comm]
  exact (odd_multiplier_separated j hj).trans hl
end GeneralMultibrot.ActualOddSatelliteSeparation
