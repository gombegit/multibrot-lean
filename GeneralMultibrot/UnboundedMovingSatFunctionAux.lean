/- Degree-neutral Taylor and real-part Harnack for the actual
all-degree moving satellite vertex. Dirichlet uses the already
checked elementary finite pigeonhole, not an added cache. -/
module
public import GeneralMultibrot.UnboundedFiniteVisitGap
public import GeneralMultibrot.UnboundedMovingOldMark
public import Mathlib.RingTheory.RootsOfUnity.Complex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedMovingSatFunctionAux
set_option maxHeartbeats 1500000
lemma taylor_step {Φ : ℂ → ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ Φ (ball 0 ρ))
    (hC : ∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t‖ ≤ C) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 ρ) ∧ (∀ t ∈ ball (0 : ℂ) ρ, ‖g t‖ ≤ 2 * C / ρ) ∧
      ∀ t, Φ t = Φ 0 + t * g t := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  refine ⟨dslope Φ 0, (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd, fun t ht => ?_, fun t => ?_⟩
  · refine norm_dslope_le_div_of_mapsTo_ball hd (fun w hw => ?_) ht
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (Φ w) (Φ 0), hC w hw, hC 0 h0]
  · have := sub_smul_dslope Φ 0 t
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring

/-- Taylor expansions of orders one and two with constants that depend only on the radius and the bound. -/
lemma taylor {ρ C : ℝ} (hρ : 0 < ρ) (hC0 : 0 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 ρ) →
    (∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t‖ ≤ C) → ∃ b : ℂ, ‖deriv Φ 0‖ ≤ K ∧ ‖b‖ ≤ K ∧
      (∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t - (Φ 0 + deriv Φ 0 * t)‖ ≤ K * ‖t‖ ^ 2) ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t - (Φ 0 + deriv Φ 0 * t + b * t ^ 2)‖ ≤ K * ‖t‖ ^ 3 := by
  set C₁ := 2 * C / ρ
  set C₂ := 2 * C₁ / ρ
  set C₃ := 2 * C₂ / ρ
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  have hC3 : 0 ≤ C₃ := by positivity
  refine ⟨1 + C₁ + C₂ + C₃, by linarith, fun Φ hd hb => ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨g, hg, hgb, eg⟩ := taylor_step hρ hd hb
  obtain ⟨h, hh, hhb, eh⟩ := taylor_step hρ hg hgb
  obtain ⟨l, -, hlb, el⟩ := taylor_step hρ hh hhb
  have hder : deriv Φ 0 = g 0 := by
    have hg' := (hg.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h1 := ((hasDerivAt_id' (0 : ℂ)).fun_mul hg').const_add (Φ 0)
    have h2 : (fun t => Φ 0 + t * g t) = Φ := funext fun t => (eg t).symm
    rw [h2] at h1
    simpa using h1.deriv
  rw [hder]
  refine ⟨h 0, by linarith [hgb 0 h0], by linarith [hhb 0 h0], fun t ht => ?_, fun t ht => ?_⟩
  · have : Φ t - (Φ 0 + g 0 * t) = t ^ 2 * h t := by linear_combination eg t + t * eh t
    rw [this, norm_mul, norm_pow, mul_comm]
    gcongr; linarith [hhb t ht]
  · have : Φ t - (Φ 0 + g 0 * t + h 0 * t ^ 2) = t ^ 3 * l t := by
      linear_combination eg t + t * eh t + t ^ 2 * el t
    rw [this, norm_mul, norm_pow, mul_comm]
    gcongr; linarith [hlb t ht]

/-- Harnack's inequality (2.6) for the real part, both sides. -/
lemma harnack {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) (hp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (h z).re)
    {z : ℂ} (hz : ‖z‖ < 1) : (1 - ‖z‖) * (h 0).re ≤ (1 + ‖z‖) * (h z).re ∧
      (1 - ‖z‖) * (h z).re ≤ (1 + ‖z‖) * (h 0).re := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hp0 := hp 0 h0
  have hre : ∀ w ∈ ball (0 : ℂ) 1, 0 < (h w + starRingEnd ℂ (h 0)).re := fun w hw => by
    simp only [add_re, conj_re]; linarith [hp w hw]
  have hne : ∀ w ∈ ball (0 : ℂ) 1, h w + starRingEnd ℂ (h 0) ≠ 0 := fun w hw h' => by
    have := hre w hw; rw [h'] at this; simp at this
  have key : ∀ w ∈ ball (0 : ℂ) 1, ‖(h w - h 0) / (h w + starRingEnd ℂ (h 0))‖ ≤ 1 := fun w hw => by
    rw [norm_div, div_le_one (norm_pos_iff.2 (hne w hw)), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, add_re, conj_re, sub_im, add_im, conj_im]
    nlinarith [hp w hw]
  have hS := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1)
    (f := fun w => (h w - h 0) / (h w + starRingEnd ℂ (h 0)))
    ((hd.sub_const _).div (hd.add_const _) hne) (fun w hw => by simpa using key w hw) hz'
  simp only [sub_self, zero_div, dist_zero_right, div_one, one_mul] at hS
  have hpz := hp z hz'
  set t := ‖z‖
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hz')), ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Complex.sq_norm (h z - h 0), Complex.sq_norm (h z + _), normSq_apply, normSq_apply] at hS
  simp only [sub_re, add_re, conj_re, sub_im, add_im, conj_im] at hS
  have ht : 0 ≤ t := norm_nonneg z
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have h1 : ((h z).re - (h 0).re) ^ 2 ≤ (t * ((h z).re + (h 0).re)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht2) (sq_nonneg ((h z).im - (h 0).im))]
  have h2 := abs_le_of_sq_le_sq' h1 (by positivity)
  constructor <;> nlinarith [h2.1, h2.2]

/-- The point `e^{iθ}` near a root of unity of bounded order (Dirichlet). -/
lemma dirichlet {ζ : ℂ} (hζ : ‖ζ‖ = 1) {N : ℕ} (hN : 0 < N) : ∃ (r : ℕ) (η : ℂ) (τ : ℝ), 1 ≤ r ∧ r ≤ N ∧
    IsPrimitiveRoot η r ∧ η = ζ * exp (τ * I) ∧ |τ| ≤ 7 / (N * r) := by
  set ξ : ℝ := arg ζ / (2 * π)
  obtain ⟨j,hj,hjN,m,hm⟩:=GeneralMultibrot.UnboundedFiniteVisitGap.real_dirichlet ξ hN
  have hjR:0<(j:ℝ):=by exact_mod_cast (show 0<j by omega)
  let q:ℚ:=(m:ℚ)/(j:ℚ)
  have hden:q.den≤j:=by
    have hh:((q.den:ℕ):ℤ)∣(j:ℤ):=by
      dsimp [q]
      rw [show (j:ℚ)=((j:ℤ):ℚ) by exact_mod_cast rfl, Rat.intCast_div_eq_divInt]
      exact Rat.den_dvd m j
    exact_mod_cast Int.le_of_dvd (show (0:ℤ)<j by exact_mod_cast (show 0<j by omega)) hh
  have hqN:q.den≤N:=hden.trans hjN
  have hq:|ξ-(q:ℝ)|≤1/((N:ℝ)*q.den):=by
    have hNR:0<(N:ℝ):=by exact_mod_cast hN
    have hqD:0<(q.den:ℝ):=by exact_mod_cast q.den_pos
    have hRat:(q:ℝ)=(m:ℝ)/(j:ℝ):=by simp [q]
    have hEq:ξ-(q:ℝ)=((j:ℝ)*ξ-(m:ℝ))/j:=by rw [hRat];field_simp <;> ring
    rw [hEq,abs_div,abs_of_pos hjR]
    calc _ ≤ (1/(N:ℝ))/j:=div_le_div_of_nonneg_right hm hjR.le
         _ = 1/((N:ℝ)*j):=by field_simp
         _ ≤ _:=by gcongr
  have hpi := Real.pi_pos
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨q.den, exp (2 * π * I * q), 2 * π * (q - ξ), q.den_pos, hqN, ?_, ?_, ?_⟩
  · have h := Complex.isPrimitiveRoot_exp_rat q
    convert h using 2
  · have h1 : ζ = exp (2 * π * ξ * I) := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, ofReal_one, one_mul] at this
      rw [← this]; congr 2
      simp only [ξ]; push_cast; field_simp
    rw [h1, ← exp_add]; congr 1; push_cast; ring
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_sub_comm]
    calc 2 * π * |ξ - q| ≤ 2 * π * (1 / (N * q.den)) := by gcongr
      _ ≤ 7 * (1 / (N * q.den)) := by
          gcongr
          linarith [Real.pi_lt_d2]
      _ = _ := by ring


end GeneralMultibrot.UnboundedMovingSatFunctionAux
