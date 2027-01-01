/- Degree-d adaptation of Kaarel Kurik, Apache-2.0, pin 1927e00ddc59c199d6968d699b3ab8f20c5e8296. Actual sibling neighboring-angle Koebe estimate. -/
module
public import GeneralMultibrot.UnboundedSiblingModel
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_add_int dp_cont)
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
open GeneralMultibrot.UnboundedActualSiblingRotation
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle norm_phaseAngle)
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace RayDist
variable {c : ℂ} {B : ℂ→ℂ} {G : ℂ→ℝ} (T : Bot c B G)
include T
lemma koebe_pt {ω ζ P : ℂ} (hω : 0 < ω.re) (hω2 : ω.re ≤ 2) (hG : G 0 ≤ ω.re / 2) (hP : G P ≤ ω.re / 2)
    (hζ : ‖ζ - ω‖ ≤ ω.re / 4) : ‖B ζ - B ω‖ ≤ 32 * ‖B ω - P‖ * (‖ζ - ω‖ / ω.re) := by
  set R := ω.re / 2 with hR
  have hR0 : 0 < R := by positivity
  have hdom : ∀ z ∈ ball ω R, R < z.re := fun z hz => by
    have h1 := (Complex.abs_re_le_norm (z - ω)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re] at h1
    linarith [(abs_lt.1 h1).1]
  have hd : DifferentiableOn ℂ B (ball ω R) := T.diff.mono fun z hz => hG.trans_lt (hdom z hz)
  have hi : InjOn B (ball ω R) := by
    intro z hz z' hz' h
    obtain ⟨m, hm⟩ := T.inj _ _ (hG.trans_lt (hdom z hz)) (hG.trans_lt (hdom z' hz')) h
    have h1 : ‖z' - z‖ < 2 := by
      have := dist_triangle_right z' z ω
      rw [dist_eq_norm] at this
      have h2 := mem_ball.1 hz; have h3 := mem_ball.1 hz'
      linarith
    have h2 : z' - z = m * (2 * π * I) := by rw [hm]; ring
    rw [h2, norm_mul, Passage.norm_tpi, Complex.norm_intCast] at h1
    have h3 : |(m : ℝ)| < 1 := by
      by_contra h4; push Not at h4; nlinarith [Real.pi_gt_three]
    have h4 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [hm, h4]; simp
  have hq := KoebeQuarter.quarter' hR0 hd hi
  have h1 : R * ‖deriv B ω‖ / 4 ≤ ‖B ω - P‖ := by
    by_contra h2
    push Not at h2
    obtain ⟨z, hz, hz'⟩ := hq (show P ∈ ball (B ω) (R * ‖deriv B ω‖ / 4) by
      rwa [mem_ball, dist_comm, dist_eq_norm])
    have := T.green z (hG.trans_lt (hdom z hz))
    rw [hz'] at this
    linarith [hdom z hz]
  set x : ℂ := (ζ - ω) / R with hx
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hxn : ‖x‖ = ‖ζ - ω‖ / R := by rw [hx, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hx2 : ‖x‖ ≤ 1 / 2 := by rw [hxn, div_le_iff₀ hR0]; linarith
  let Q := fun z : ℂ=>B (ω+(R:ℂ)*z)
  have hMap : ∀ z∈ball (0:ℂ) 1, ω+(R:ℂ)*z∈ball ω R := by
    intro z hz
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR0.le]
    exact (mul_lt_iff_lt_one_right hR0).2 (mem_ball_zero_iff.1 hz)
  have hAff : Differentiable ℂ (fun z : ℂ=>ω+(R:ℂ)*z) := by fun_prop
  have hD : DifferentiableOn ℂ Q (ball 0 1) := hd.comp hAff.differentiableOn hMap
  have hI : InjOn Q (ball 0 1) := by
    intro u hu w hw he
    have hey := hi (hMap u hu) (hMap w hw) he
    exact mul_left_cancel₀ hRne (add_left_cancel hey)
  have hDer : deriv Q 0 = deriv B ω * (R:ℂ) := by
    have hh : HasDerivAt (fun z : ℂ=>ω+(R:ℂ)*z) (R:ℂ) 0 := by
      simpa [id] using (((hasDerivAt_id (0:ℂ)).const_mul (R:ℂ)).const_add ω)
    have hdB := (hd.differentiableAt (ball_mem_nhds ω hR0)).hasDerivAt
    have hdB' : HasDerivAt B (deriv B ω) (ω+(R:ℂ)*0) := by simpa using hdB
    have hh' : HasDerivAt Q (deriv B ω*(R:ℂ)) 0 := by
      simpa [Q,Function.comp_def] using hdB'.comp 0 hh
    exact hh'.deriv
  have h2 := UnboundedKoebeGrowth.growth hD hI (show ‖x‖<1 by linarith)
  rw [hDer] at h2
  have e1 : ω+R*x=ζ := by rw [hx]; field_simp; ring
  simp only [Q,mul_zero,add_zero,e1,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR0.le] at h2
  rw [mul_comm ‖deriv B ω‖ R] at h2
  have h3 : (1 : ℝ) / 4 ≤ (1 - ‖x‖) ^ 2 := by nlinarith
  have h4 : R * ‖deriv B ω‖ * ‖x‖ / (1 - ‖x‖) ^ 2 ≤ 4 * (R * ‖deriv B ω‖ * ‖x‖) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ R * ‖deriv B ω‖ * ‖x‖ := by positivity
    nlinarith
  have h5 : 4 * (R * ‖deriv B ω‖ * ‖x‖) ≤ 16 * ‖B ω - P‖ * ‖x‖ := by
    have := norm_nonneg x; nlinarith
  have h6 : ‖x‖ = 2 * (‖ζ - ω‖ / ω.re) := by rw [hxn, hR]; field_simp
  calc _ ≤ _ := h2
    _ ≤ _ := h4
    _ ≤ _ := h5
    _ = _ := by rw [h6]; ring
end RayDist

namespace Rec
variable {R : Rec} {v : ℂ}

lemma near_pt (T : Bot (R.c v) (R.Bo v) (R.G v)) {x x' d : ℝ} (hd : 0 ≤ d) {P : ℂ}
    (h0 : R.G v 0 ≤ (Deg.d:ℝ) ^ (-(d + 1))) (hP : R.G v P ≤ (Deg.d:ℝ) ^ (-(d + 1)))
    (h : 2 * π * |x' - x| * (Deg.d:ℝ) ^ d ≤ 1 / 4) :
    ‖R.Bo v (dp x' d) - R.Bo v (dp x d)‖ ≤ 32 * ‖R.Bo v (dp x d) - P‖ * (2 * π * |x' - x| * (Deg.d:ℝ) ^ d) := by
  have hd1 : (1:ℝ)<Deg.d := by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)
  have hd0 := zero_lt_one.trans hd1
  have hd2 : (2:ℝ)≤Deg.d := by exact_mod_cast Deg.hd
  have h1 : (Deg.d:ℝ)^(-(d+1))≤(Deg.d:ℝ)^(-d)/2 := by
    rw [show -(d+1)=-d-1 by ring,Real.rpow_sub_one hd0.ne']
    gcongr
  have h2 : 0<(Deg.d:ℝ)^(-d) := Real.rpow_pos_of_pos hd0 _
  have h3 : (Deg.d:ℝ)^(-d)≤2 := calc
    _ ≤ (Deg.d:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
    _ ≤ _ := by norm_num
  have h4 : (Deg.d:ℝ)^d*(Deg.d:ℝ)^(-d)=1 := by rw [←Real.rpow_add hd0];simp
  have h5 : ‖dp x' d - dp x d‖ = 2 * π * |x' - x| := by
    have : dp x' d - dp x d = 2 * π * I * ((x' - x : ℝ) : ℂ) := by rw [dp, dp]; push_cast; ring
    rw [this, norm_mul, Passage.norm_tpi, Complex.norm_real, Real.norm_eq_abs]
  have h6 : 2 * π * |x' - x| = 2 * π * |x' - x| * (Deg.d:ℝ) ^ d * (Deg.d:ℝ) ^ (-d) := by rw [mul_assoc _ _ ((Deg.d:ℝ)^(-d)), h4, mul_one]
  have := RayDist.koebe_pt T (ω := dp x d) (ζ := dp x' d) (P := P) (by rw [dp_re]; exact h2) (by rw [dp_re]; exact h3)
    (by rw [dp_re];exact h0.trans h1) (by rw [dp_re];exact hP.trans h1) (by
      rw [dp_re, h5, h6]; nlinarith)
  rw [h5, dp_re] at this
  convert this using 2
  rw [eq_div_iff h2.ne']; exact h6.symm

lemma G_z (T : Bot (R.c v) (R.Bo v) (R.G v)) (N : ℕ) : R.G v (R.z v N) = (Deg.d:ℝ) ^ N * R.G v 0 := T.G_iter 0 N

end Rec
end GeneralMultibrot.SibP
