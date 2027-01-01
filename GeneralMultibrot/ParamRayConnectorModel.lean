/- Degree-d adaptation from Kaarel Kurik, mandelbrot-mlc (Apache-2.0),
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean
§17.14: actual inverse parameter connector analytic estimates. -/
module
public import GeneralMultibrot.ParamRayDisplacement
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]
open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)
open GeneralMultibrot.ActualParamRayExterior
set_option maxHeartbeats 3500000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

/-- Actual reciprocal-log parameter chart, definitionally the true
coordinate used by the physical enclosure. -/
def coord (ψ : ℂ→ℂ) (T : ℂ) : ℂ := ψ (exp (2*π*I/T))
lemma re_v (T : ℂ) : (2*π*I/T).re=2*π*T.im/‖T‖^2 := by
  rw [Complex.div_re,Complex.normSq_eq_norm_sq];simp

/-- What the proof of Lemma 17.14 uses of the chart `ψ_H` near the root, with the size `s = s_H`. The constants `C₂`, `C₀`, `R_T` do not
depend on the component. -/
structure Lem2 {C Λ : ℝ} (X : Full C Λ) (s C₂ C₀ RT : ℝ) : Prop where
  pos : 0 < s
  /-- NEW [Jas26b, Lemma 2.2(a)] -/
  lower : ∀ μ ∈ ball (1 : ℂ) (Real.exp Λ), s / C₂ ≤ ‖deriv X.Y.ψ μ‖
  /-- NEW [Jas26b, Lemma 2.2(a)] -/
  upper : ∀ μ ∈ ball (1 : ℂ) (Real.exp Λ), ‖deriv X.Y.ψ μ‖ ≤ C₂ * s
  /-- NEW [Jas26b, Lemma 2.3(b)], second half: `Im T > C₀` lies in the parent component, so in `(multibrotSet Deg.d)` -/
  up : ∀ T : ℂ, RT < ‖T‖ → C₀ < T.im → coord X.Y.ψ T ∈ (multibrotSet Deg.d)

/-- Koebe's theorems for the inverse Böttcher coordinate of the parameter plane: at angular distance `t` from the point `c₀` of potential
`G₀`, with `2πt ≤ G₀/2`, the distance to `c₀` is at most `16 (2πt/G₀) dist(c₀, (multibrotSet Deg.d))`. -/
lemma koebe_ray {Φ : ℂ → ℂ} (hΦ : ExtMap Deg.hd Φ) {G₀ : ℝ} (hG : 0 < G₀) (hG1 : G₀ ≤ 1) {x₀ x : ℝ} (hx : 2 * π * |x - x₀| ≤ G₀ / 2)
    {m : ℂ} (hm : m ∈ (multibrotSet Deg.d)) : ‖rayG Φ x G₀ - rayG Φ x₀ G₀‖ ≤ 16 * (2 * π * |x - x₀| / G₀) * ‖m - rayG Φ x₀ G₀‖ := by
  have hpi := Real.pi_gt_three
  set L₀ : ℂ := G₀ + 2 * π * I * x₀ with hL₀
  have hre : ∀ w ∈ ball L₀ G₀, 0 < w.re := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have h1 := abs_lt.1 ((abs_re_le_norm (w - L₀)).trans_lt hw)
    have h2 : L₀.re = G₀ := by simp [hL₀]
    rw [sub_re, h2] at h1; linarith [h1.1]
  have h1w : ∀ w ∈ ball L₀ G₀, 1 < ‖exp w‖ := fun w hw => by rw [norm_exp, Real.one_lt_exp_iff]; exact hre w hw
  set f : ℂ → ℂ := fun w => Φ (exp w) with hf
  have hfd : DifferentiableOn ℂ f (ball L₀ G₀) := fun w hw =>
    (DifferentiableAt.comp (g := Φ) w (hΦ.diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (h1w w hw)))
      differentiableAt_exp).differentiableWithinAt
  have hfi : InjOn f (ball L₀ G₀) := fun w hw w' hw' h => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hΦ.inj (h1w w hw) (h1w w' hw') h)
    rw [mem_ball_iff_norm] at hw hw'
    have h2 : ‖w - w'‖ < 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub w L₀ w'
      rw [norm_sub_rev L₀] at this; linarith
    have h3 : w - w' = ((k * (2 * π) : ℝ) : ℂ) * I := by rw [hk]; push_cast; ring
    rw [h3, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h2
    have h4 : |(k : ℝ)| < 1 := by by_contra! h; nlinarith
    have h5 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 this
    rw [hk, h5]; simp
  have hf0 : f L₀ = rayG Φ x₀ G₀ := rfl
  -- the quarter theorem
  have hq := GeneralMultibrot.KoebeQuarter.quarter' hG hfd hfi
  have h2 : G₀ * ‖deriv f L₀‖ / 4 ≤ ‖m - f L₀‖ := by
    by_contra! h
    obtain ⟨w, hw, hwm⟩ := hq (mem_ball_iff_norm.2 h)
    have h3 : f w ∈ (multibrotSet Deg.d) ᶜ := by rw [← hΦ.image]; exact mem_image_of_mem _ (h1w w hw)
    exact h3 (hwm ▸ hm)
  -- growth
  have hGc : (G₀ : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  set z : ℂ := 2 * π * I * (x - x₀) / G₀ with hz
  have hzn : ‖z‖ = 2 * π * |x - x₀| / G₀ := by
    rw [hz, norm_div, norm_real, Real.norm_of_nonneg hG.le, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    congr 2; simp [abs_of_pos Real.pi_pos]
  have hz2 : ‖z‖ ≤ 1 / 2 := by rw [hzn, div_le_iff₀ hG]; linarith
  let F : ℂ→ℂ := fun u=>f (L₀+(G₀:ℂ)*u)
  have hmap : MapsTo (fun u:ℂ=>L₀+(G₀:ℂ)*u) (ball 0 1) (ball L₀ G₀) := by
    intro u hu
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hG.le]
    exact mul_lt_of_lt_one_right hG (mem_ball_zero_iff.1 hu)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := hfd.comp (by fun_prop) hmap
  have hFi : InjOn F (ball 0 1) := by
    intro u hu u' hu' he
    exact mul_left_cancel₀ hGc (add_left_cancel (hfi (hmap hu) (hmap hu') he))
  have hF0 : deriv F 0=deriv f L₀*(G₀:ℂ) := by
    have hA : HasDerivAt (fun u : ℂ=>L₀+(G₀:ℂ)*u) (G₀:ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (G₀:ℂ)).const_add L₀
    have hB : HasDerivAt f (deriv f L₀) (L₀+(G₀:ℂ)*0) := by
      simpa using (hfd.differentiableAt (ball_mem_nhds L₀ hG)).hasDerivAt
    exact (hB.comp 0 hA).deriv
  have h3 := GeneralMultibrot.UnboundedKoebeGrowth.growth hFd hFi (z:=z) (by linarith)
  rw [hF0] at h3
  dsimp [F] at h3
  simp only [mul_zero,add_zero,norm_mul,norm_real,Real.norm_of_nonneg hG.le] at h3
  rw [mul_comm ‖deriv f L₀‖ G₀] at h3
  have e1 : f (L₀ + G₀ * z) = rayG Φ x G₀ := by
    rw [hf, rayG]; simp only
    congr 2
    rw [hz, hL₀]; field_simp; ring
  rw [e1, hf0] at h3
  rw [hf0] at h2
  rw [← hzn]
  have h4 : 1 / 4 ≤ (1 - ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  refine h3.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h5 := norm_nonneg z
  have h6 : G₀ * ‖deriv f L₀‖ * ‖z‖ ≤ 4 * ‖m - rayG Φ x₀ G₀‖ * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) h5
  have h7 : 0 ≤ 16 * ‖z‖ * ‖m - rayG Φ x₀ G₀‖ := by positivity
  nlinarith

namespace Full
variable {C Λ : ℝ}

lemma vp_small (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ, K₀ * X.U ≤ d → ∀ b, ‖X.vp b d‖ < κ := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_11_ab hReal hC hS hE (δ := 1) one_pos
  have h0 : 0 < (π + 1) / κ := by positivity
  refine ⟨k₀, K₀ + (2 + 2 * ((π + 1) / κ + 1)), by linarith, fun X hX hk d hd b => ?_⟩
  have hU := X.one_le
  have h1 : K₀ * X.U ≤ d := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hd
  have h2 : 2 + 2 * ((π + 1) / κ + 1) ≤ d := by nlinarith
  obtain ⟨-, -, -, h3, -⟩ := H X hX hk d h1 b _ rfl
  have h4 := Nat.lt_floor_add_one (d / 2)
  have h5 : (π + 1) / κ < ⌊d / 2⌋₊ := by linarith
  refine h3.trans_lt ?_
  rw [div_lt_iff₀ hκ] at h5
  rw [div_lt_iff₀ (by by_contra! h; nlinarith)]; linarith

/-- `ψ_H` near the root: `(multibrotSet Deg.d)` comes within `O(s |v|²)` of a parameter outside `(multibrotSet Deg.d)` -/
lemma near_M {X : Full C Λ} {Φ : ℂ → ℂ} {ϑ₀ ϑ₁ : ℝ} {a : ℂ} (Wa : Wk X Φ ϑ₀ ϑ₁ a) {s C₂ C₀ RT : ℝ} (L : Lem2 X s C₂ C₀ RT) (hC₂ : 1 ≤ C₂)
    (hC₀ : 0 < C₀) {v : ℂ} (hv : ‖v‖ < rad Λ) (hv0 : v ≠ 0) (hRT : RT < ‖2 * π * I / v‖) (hv1 : C₀ * ‖v‖ ≤ 1) (hM : X.Y.ψ (exp v) ∉ (multibrotSet Deg.d)) :
    ∃ m ∈ (multibrotSet Deg.d), ‖m - X.Y.ψ (exp v)‖ ≤ C₂ * s * (C₀ * ‖v‖ ^ 2) := by
  have hpi := Real.pi_gt_three
  have hvn := norm_pos_iff.2 hv0
  have hvr := hv.trans_le (min_le_left _ _)
  have e0 : 2 * π * I / (2 * π * I / v) = v := by
    have h1 := I_ne_zero
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  -- `Re v ≥ 0`
  have r0 : 0 ≤ v.re := by
    by_contra! h
    exact hM (Wa.sub (mem_image_of_mem _ (by rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]; exact h)))
  have r1 : v.re ≤ C₀ * ‖v‖ ^ 2 / (2 * π) := by
    have h1 : (2 * π * I / v).im ≤ C₀ := by
      by_contra! h
      have := L.up _ hRT h
      rw [coord, e0] at this; exact hM this
    have h2 := re_v (2 * π * I / v)
    have h3 : ‖2 * π * I / v‖ = 2 * π / ‖v‖ := by simp [abs_of_pos Real.pi_pos]
    rw [e0, h3] at h2
    rw [h2, div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 2 * π * ‖v‖ ^ 2 * (2 * π) := by positivity
    nlinarith
  have r2 : v.re ≤ 1 / 6 := by
    refine r1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the point of the circle
  set v₁ : ℂ := v.im * I with hv₁
  have n1 : ‖v₁‖ < rad Λ := by
    rw [hv₁, norm_mul, norm_I, mul_one, norm_real]; exact (abs_im_le_norm v).trans_lt hv
  have c1 : exp v₁ ∈ ball (1 : ℂ) (Real.exp Λ) := Visits.exp_mem n1
  have c0 : exp v ∈ ball (1 : ℂ) (Real.exp Λ) := Visits.exp_mem hv
  refine ⟨X.Y.ψ (exp v₁), ?_, ?_⟩
  · have h1 : ContinuousAt X.Y.ψ (exp v₁) := (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds c1)).continuousAt
    have h2 : Tendsto (fun t : ℝ => exp (-(t : ℂ) + v₁)) (𝓝[>] 0) (𝓝 (exp v₁)) := by
      have : Tendsto (fun t : ℝ => exp (-(t : ℂ) + v₁)) (𝓝 0) (𝓝 (exp (-((0 : ℝ) : ℂ) + v₁))) :=
        (by fun_prop : Continuous fun t : ℝ => exp (-(t : ℂ) + v₁)).tendsto 0
      rw [ofReal_zero, neg_zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (isClosed_multibrotSet Deg.d).mem_of_tendsto (h1.tendsto.comp h2) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine Wa.sub (mem_image_of_mem _ ?_)
    have ht : 0 < t := ht
    rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
    simp [hv₁]; exact ht
  · have h1 := (convex_ball (1 : ℂ) (Real.exp Λ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun μ hμ => X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds hμ)) L.upper c0 c1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by have := L.pos; positivity))
    have h2 : exp v₁ - exp v = -(exp v₁ * (exp (v.re : ℂ) - 1)) := by
      rw [mul_sub, ← exp_add, hv₁, add_comm, re_add_im]; ring
    have h3 : ‖exp v₁‖ = 1 := by rw [hv₁]; exact norm_exp_ofReal_mul_I _
    rw [h2, norm_neg, norm_mul, h3, one_mul]
    have h4 := norm_exp_sub_one_le (x := (v.re : ℂ)) (by rw [norm_real, Real.norm_of_nonneg r0]; linarith)
    rw [norm_real, Real.norm_of_nonneg r0] at h4
    have h5 : C₀ * ‖v‖ ^ 2 / (2 * π) ≤ C₀ * ‖v‖ ^ 2 / 2 := by gcongr; linarith
    linarith

/-- the last step of the proof of 17.14: from a displacement of `c` to one of `T` -/
lemma move_T {X : Full C Λ} (hi : InjOn X.Y.ψ (ball 1 (Real.exp Λ))) {s C₂ C₀ RT : ℝ} (L : Lem2 X s C₂ C₀ RT) (hC₂ : 1 ≤ C₂) (hRT0 : 0 < RT)
    {v : ℂ} (hv0 : v ≠ 0) (hre : 0 ≤ v.re) (hRT : 2 * RT * ‖v‖ ≤ 1) {K : ℝ} (hK : 0 < K) (hKv : K * ‖v‖ ≤ 1 / 32)
    (hvΛ : ‖v‖ ≤ Real.exp Λ / 8) (hv1 : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {c : ℂ} (hc : ‖c - X.Y.ψ (exp v)‖ * (8 * C₂) ≤ K * ‖v‖ ^ 2 * t * s) :
    ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = c ∧ ‖T - 2 * π * I / v‖ ≤ 8 * π * K * t := by
  have hpi := Real.pi_gt_three
  have hvn := norm_pos_iff.2 hv0
  have hs := L.pos
  set ρ := K * ‖v‖ ^ 2 * t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ ‖v‖ / 32 := by
    have h1 : K * ‖v‖ ^ 2 * t ≤ K * ‖v‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
    nlinarith
  have hsub : ball (exp v) ρ ⊆ ball 1 (Real.exp Λ) := by
    refine ball_subset_ball' ?_
    have := norm_exp_sub_one_le (x := v) hv1
    rw [dist_eq_norm]; linarith [Real.exp_pos Λ]
  have hmem := hsub (mem_ball_self hρ0)
  have hlow := L.lower _ hmem
  obtain ⟨μ, hμ, hμc⟩ := GeneralMultibrot.KoebeQuarter.quarter' hρ0 (X.Y.ψ_diff.mono hsub) (hi.mono hsub) (show c ∈ _ from by
    rw [mem_ball_iff_norm, lt_div_iff₀ (by norm_num)]
    have h1 : ρ * s ≤ ρ * (C₂ * ‖deriv X.Y.ψ (exp v)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      rwa [div_le_iff₀ (by linarith), mul_comm] at hlow
    have h2 : 0 < ρ * s := by positivity
    have h3 : 0 < C₂ := by linarith
    refine lt_of_mul_lt_mul_right (a := C₂) ?_ h3.le
    nlinarith)
  -- the logarithm
  rw [mem_ball_iff_norm] at hμ
  have hev : 1 ≤ ‖exp v‖ := by rw [norm_exp, Real.one_le_exp_iff]; exact hre
  have hz : ‖μ / exp v - 1‖ ≤ ρ := by
    rw [div_sub_one (exp_ne_zero _), norm_div]
    exact (div_le_self (norm_nonneg _) hev).trans hμ.le
  have hz2 : ‖μ / exp v - 1‖ ≤ 1 / 2 := by linarith
  have hl := norm_log_one_add_half_le_self hz2
  rw [add_sub_cancel] at hl
  set l := log (μ / exp v)
  have hμ0 : μ / exp v ≠ 0 := fun h => by rw [h] at hz2; norm_num at hz2
  have hel : exp (v + l) = μ := by rw [exp_add, exp_log hμ0, mul_div_cancel₀ _ (exp_ne_zero _)]
  have hl2 : ‖l‖ ≤ 2 * ρ := by linarith
  have hw : ‖v‖ / 2 ≤ ‖v + l‖ := by
    have := norm_sub_le (v + l) l
    rw [add_sub_cancel_right] at this; linarith
  have hw' : ‖v + l‖ ≤ 2 * ‖v‖ := (norm_add_le _ _).trans (by linarith)
  have hw0 : v + l ≠ 0 := norm_pos_iff.1 (by linarith)
  have hn2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  have e0 : 2 * π * I / (2 * π * I / (v + l)) = v + l := by
    have h1 := I_ne_zero
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  refine ⟨2 * π * I / (v + l), ?_, by rw [coord, e0, hel, hμc], ?_⟩
  · rw [norm_div, hn2, lt_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hw' hRT0.le
    nlinarith
  · have e1 : 2 * π * I / (v + l) - 2 * π * I / v = -(2 * π * I) * l / ((v + l) * v) := by field_simp; ring
    rw [e1, norm_div, norm_mul, norm_neg, hn2, norm_mul, div_le_iff₀ (by positivity)]
    have h1 : ‖v‖ / 2 * ‖v‖ ≤ ‖v + l‖ * ‖v‖ := mul_le_mul_of_nonneg_right hw hvn.le
    calc 2 * π * ‖l‖ ≤ 2 * π * (2 * ρ) := mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = 8 * π * K * t * (‖v‖ / 2 * ‖v‖) := by rw [hρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Full
end GeneralMultibrot.ParamRays
