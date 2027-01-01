/- Degree-neutral quantitative derivative lower bound for a genuine
complementary inverse-return family. Extracted from pinned Kurik
Transport122 §2, commit 1927e00d (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedArcDerivativeSum
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedTransport122Inverse
set_option maxHeartbeats 1700000

lemma truncated_inverse_norm {ε:ℝ}(hε:0<ε)(hε':ε≤1/32){J:ℂ→ℂ}
    (hJ:DifferentiableOn ℂ J (ball 0 (1-ε)))(hJm:MapsTo J (ball 0 (1-ε)) (ball 0 1))
    (hJ0:J 0=0){u:ℂ}(hu:u∈ball (0:ℂ) (1-ε)):
    ‖J u‖≤(1+2*ε)*‖u‖:=by
  have h3:=dist_le_div_mul_dist_of_mapsTo_ball (R₂:=1) hJ
    (by rw [hJ0];exact hJm.mono_right ball_subset_closedBall) (z:=u) (by simpa using hu)
  rw [hJ0,dist_zero_right,dist_zero_right] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (by linarith)];nlinarith

/-- Local inverse branches J and G compose to the full inverse I
inside the buffered disk. All analytic hypotheses apply to the actual
physical based inverse family as soon as it has been constructed. -/
theorem inverse_derivative_lower {ε:ℝ}(hε:0<ε)(hε':ε≤1/32)
    {J G I:ℂ→ℂ}(hJ:DifferentiableOn ℂ J (ball 0 (1-ε)))
    (hJm:MapsTo J (ball 0 (1-ε)) (ball 0 1))(hJ0:J 0=0)
    (hG:DifferentiableOn ℂ G (ball 0 (1-ε)))(hGm:MapsTo G (ball 0 (1-ε)) (ball 0 1))
    (hI:DifferentiableOn ℂ I (ball 0 (1-ε)))(hIm:MapsTo I (ball 0 (1-ε)) (ball 0 1))
    (hId:∀ v∈ball (0:ℂ) (1-ε),‖I v-v‖≤ε)
    (heq:∀ v∈ball (0:ℂ) (1-8*ε),G (J v)=I v)
    {u:ℂ}(hu:16*ε≤1-‖u‖):
    1-‖J u‖≤8*(1-‖u‖)*‖deriv J u‖∧14*ε≤1-‖J u‖∧
      7/8*(1-‖u‖)≤1-‖J u‖:=by
  have hu0:=norm_nonneg u
  have hle : ∀ v ∈ ball (0 : ℂ) (1 - 8 * ε), ‖J v‖ < 1 - ε := fun v hv => by
    have hv' := mem_ball_zero_iff.1 hv
    have h1 := truncated_inverse_norm hε hε' hJ hJm hJ0 (u := v) (mem_ball_zero_iff.2 (by linarith))
    have h2 : (1 + 2 * ε) * ‖v‖ ≤ ‖v‖ + 2 * ε := by nlinarith [norm_nonneg v]
    linarith
  have hsub : ball (0 : ℂ) (1 - 8 * ε) ⊆ ball 0 (1 - ε) := ball_subset_ball (by linarith)
  have hub : u ∈ ball (0 : ℂ) (1 - 8 * ε) := mem_ball_zero_iff.2 (by linarith)
  have hJu := truncated_inverse_norm hε hε' hJ hJm hJ0 (hsub hub)
  have hJu2 : ‖J u‖ ≤ ‖u‖ + 2 * ε := hJu.trans (by nlinarith)
  -- the derivative of `I`
  have hx : 0 < 1 - ‖u‖ - ε := by linarith
  have hball : ball u (1 - ‖u‖ - ε) ⊆ ball 0 (1 - ε) := fun v hv => by
    rw [mem_ball, dist_eq_norm] at hv
    have := norm_sub_norm_le v u
    exact mem_ball_zero_iff.2 (by linarith)
  have hdI : ‖deriv (fun v => I v - v) u‖ ≤ 2 * ε / (1 - ‖u‖ - ε) :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 2 * ε) ((hI.mono hball).sub differentiableOn_id) (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := norm_sub_le (I v - v) (I u - u)
        have h2 := hId v (hball hv); have h3 := hId u (hsub hub)
        linarith) hx
  have hIa : HasDerivAt I (deriv I u) u := (hI.differentiableAt (isOpen_ball.mem_nhds (hsub hub))).hasDerivAt
  have hI2 : 1 / 2 ≤ ‖deriv I u‖ := by
    have e1 : HasDerivAt (fun v => I v - v) (deriv I u - 1) u := hIa.sub (hasDerivAt_id' u)
    rw [e1.deriv] at hdI
    have h1 : 2 * ε / (1 - ‖u‖ - ε) ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
    have h2 := norm_sub_norm_le (1 : ℂ) (deriv I u)
    rw [norm_one, norm_sub_rev] at h2; linarith
  -- the chain rule
  have hJa : HasDerivAt J (deriv J u) u := (hJ.differentiableAt (isOpen_ball.mem_nhds (hsub hub))).hasDerivAt
  have hw : J u ∈ ball (0 : ℂ) (1 - ε) := mem_ball_zero_iff.2 (hle u hub)
  have hGa : HasDerivAt G (deriv G (J u)) (J u) := (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hch : deriv I u = deriv G (J u) * deriv J u :=
    hIa.unique ((hGa.comp u hJa).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hub] with v hv using (heq v hv).symm))
  -- Schwarz-Pick for `G`
  have hR : 0 < 1 - ε := by linarith
  have hR0 : ((1 - ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hw1 : ‖J u / ((1 - ε : ℝ) : ℂ)‖ = ‖J u‖ / (1 - ε) := by rw [norm_div, norm_real, Real.norm_of_nonneg hR.le]
  have hw2 : ‖J u‖ / (1 - ε) < 1 := by rw [div_lt_one hR]; exact hle u hub
  have hsc : ∀ z ∈ ball (0 : ℂ) 1, ((1 - ε : ℝ) : ℂ) * z ∈ ball (0 : ℂ) (1 - ε) := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    have := mem_ball_zero_iff.1 hz; nlinarith
  have hpk := GeneralMultibrot.UnboundedArcDerivativeSum.pick_deriv (f := fun z => G (((1 - ε : ℝ) : ℂ) * z)) (hG.comp (by fun_prop) hsc)
    (fun z hz => (mem_ball_zero_iff.1 (hGm (hsc z (mem_ball_zero_iff.2 hz)))).le) (u := J u / ((1 - ε : ℝ) : ℂ)) (by rw [hw1]; exact hw2)
  have hd1 : HasDerivAt (fun z => G (((1 - ε : ℝ) : ℂ) * z)) (deriv G (J u) * ((1 - ε : ℝ) : ℂ)) (J u / ((1 - ε : ℝ) : ℂ)) := by
    have h1 : HasDerivAt (fun z : ℂ => ((1 - ε : ℝ) : ℂ) * z) ((1 - ε : ℝ) : ℂ) (J u / ((1 - ε : ℝ) : ℂ)) := by
      simpa using (hasDerivAt_id' (J u / ((1 - ε : ℝ) : ℂ))).const_mul ((1 - ε : ℝ) : ℂ)
    refine HasDerivAt.comp (h₂ := G) _ ?_ h1
    rwa [mul_div_cancel₀ _ hR0]
  rw [hd1.deriv, hw1] at hpk
  simp only [mul_div_cancel₀ _ hR0] at hpk
  rw [show G (J u) = I u from heq u hub, norm_mul, norm_real, Real.norm_of_nonneg hR.le] at hpk
  have hIu : 1 - ‖I u‖ ^ 2 ≤ 17 / 8 * (1 - ‖u‖) := by
    have h1 := hId u (hsub hub)
    have h2 := norm_sub_norm_le u (I u)
    rw [norm_sub_rev] at h2
    have h3 := mem_ball_zero_iff.1 (hIm (hsub hub))
    nlinarith [norm_nonneg (I u)]
  have hq0 : 0 ≤ ‖J u‖ / (1 - ε) := by positivity
  have h4 : ‖deriv G (J u)‖ * (1 - ε - ‖J u‖) ≤ 17 / 8 * (1 - ‖u‖) := by
    refine le_trans ?_ (hpk.trans hIu)
    have h5 : 1 - ε - ‖J u‖ = (1 - ε) * (1 - ‖J u‖ / (1 - ε)) := by field_simp
    rw [h5, mul_assoc]
    have h6 : 1 - ‖J u‖ / (1 - ε) ≤ 1 - (‖J u‖ / (1 - ε)) ^ 2 := by nlinarith
    gcongr
  have h7 : 1 / 2 ≤ ‖deriv G (J u)‖ * ‖deriv J u‖ := by rw [← norm_mul, ← hch]; exact hI2
  refine ⟨?_, by linarith, by linarith⟩
  have h8 : 0 ≤ 1 - ε - ‖J u‖ := by linarith
  have h9 := mul_le_mul_of_nonneg_right h7 h8
  have h10 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (deriv J u))
  nlinarith

end GeneralMultibrot.UnboundedTransport122Inverse
