/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 3191-3665.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.PassageResidue

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage
section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- The first variation: `V_0` near `V`, its bounds and its zeros, in a region as in `geo`. -/
lemma V0_facts {U : Set ℂ} {A m₁ : ℝ} (hUc : Convex ℝ U) (hA : 0 < A) (hUA : U ⊆ ball 0 A)
    (hm₁ : 0 < m₁) (hV : ∀ x ∈ U, m₁ * ‖x‖ ≤ ‖V x‖) :
    ∃ L : ℝ, 0 < L ∧ ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, k₀ ≤ (S i).k → ∀ s, ‖exp s‖ ≤ η →
      ‖exp s‖ < r ∧ exp (exp s) - 1 ≠ 0 ∧ (∀ x ∈ U, ‖(S i).V0 s x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖(S i).V0 s x - (S i).V0 s y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ U, x ≠ 0 → (S i).V0 s x ≠ 0) ∧
      ∀ x, (S i).F (exp s) ((S i).w0 s + (S i).d0 s * x)
        = (S i).w0 s + (S i).d0 s * (x + (exp (exp s) - 1) * (S i).V0 s x) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (A + 1)).image V_cont).isBounded.exists_norm_le
  have hM' : ∀ x : ℂ, ‖x‖ ≤ A + 1 → ‖V x‖ ≤ M := fun x hx =>
    hM _ (mem_image_of_mem V (by simpa using hx))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by rw [norm_zero]; linarith))
  set δ := min 1 (m₁ * A / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k₀, η, hη, h1⟩ := H.prop_15_6a (A + 1) δ hδ0
  have hr := H.r_pos
  refine ⟨M + 1, by linarith, k₀, min η (min (r / 2) (1 / 4)), by positivity, fun i hi s hs => ?_⟩
  have hs1 : ‖exp s‖ ≤ η := hs.trans (min_le_left _ _)
  have hs2 : ‖exp s‖ < r := by
    have := hs.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hs3 : ‖exp s‖ ≤ 1 / 4 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ := (res_asymp (exp s) (Complex.exp_ne_zero s) hs3).1
  have hd := H.d0_ne i s hs2
  have hF := F_diff H i hs2
  have hne : (S i).d0 s * (exp (exp s) - 1) ≠ 0 := mul_ne_zero hd hμ
  have hW : ∀ x, (S i).F (exp s) ((S i).w0 s + (S i).d0 s * x)
      = (S i).w0 s + (S i).d0 s * (x + (exp (exp s) - 1) * (S i).V0 s x) := by
    intro x
    have : (S i).d0 s * (exp (exp s) - 1) * (S i).V0 s x
        = (S i).F (exp s) ((S i).w0 s + (S i).d0 s * x) - ((S i).w0 s + (S i).d0 s * x) := by
      rw [Comp.V0, mul_div_cancel₀ _ hne]
    linear_combination -this
  have hdiff : Differentiable ℂ ((S i).V0 s) := by
    unfold Comp.V0
    exact ((hF.comp (by fun_prop)).sub (by fun_prop)).div_const _
  have hV0 : (S i).V0 s 0 = 0 := by
    rw [Comp.V0, mul_zero, add_zero, H.fixed i s hs2, sub_self, zero_div]
  have hclose := h1 i hi s hs1
  have hbd : ∀ x : ℂ, ‖x‖ ≤ A + 1 → ‖(S i).V0 s x‖ ≤ M + 1 := by
    intro x hx
    have h2 := norm_le_norm_add_norm_sub' ((S i).V0 s x) (V x)
    linarith [hclose x hx, hM' x hx, min_le_left 1 (m₁ * A / 2)]
  have hUn : ∀ x ∈ U, ‖x‖ < A := fun x hx => by simpa using hUA hx
  refine ⟨hs2, hμ, fun x hx => hbd x (by linarith [hUn x hx]), fun x hx y hy => ?_, fun x hx hx0 => ?_,
    hW⟩
  · refine hUc.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := deriv ((S i).V0 s))
      (fun z _ => (hdiff z).hasDerivAt.hasDerivWithinAt) (fun z hz => ?_) hy hx
    have := cauchy isOpen_univ hdiff.differentiableOn (z := z) (r := 1) (M := M + 1) one_pos
      (subset_univ _) (fun w hw => hbd w (by
        have h2 := norm_le_norm_add_norm_sub' w z
        rw [mem_closedBall, dist_eq_norm] at hw
        linarith [hUn z hz]))
    simpa using this
  · intro h0
    have hdf : DifferentiableOn ℂ (fun x => (S i).V0 s x - V x) (ball 0 A) :=
      (hdiff.sub V_diff).differentiableOn
    have h2 := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := δ) hdf (fun y hy => by
      rw [mem_closedBall, dist_eq_norm, hV0, V_zero, sub_zero, sub_zero]
      exact hclose y (by rw [mem_ball_zero_iff] at hy; linarith)) (hUA hx)
    rw [dslope_of_ne _ hx0, slope_def_field, hV0, V_zero, h0, sub_zero, sub_zero, sub_zero, zero_sub,
      norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 hx0)] at h2
    have h3 := hV x hx
    have h4 : δ / A ≤ m₁ / 2 := by
      rw [div_le_iff₀ hA]; linarith [min_le_right 1 (m₁ * A / 2)]
    have h5 := norm_pos_iff.2 hx0
    nlinarith

end

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

set_option maxHeartbeats 1000000 in
/-- **The middle of the passage** (Step 1 and the second half of Step 2 of the proof of Proposition
16.9). An orbit that starts at the turn `m = ⌊εq⌋` near the position 0 arrives after `q - 2m` turns near
the position `-1/2` in the same chart, with `b_m = τ - A_m + O_ε(1/q)`. The paper first takes the orbit
`u_m, …, u_{q-m}` and then compares it with a displaced one by the integrals `H_s`. Here the polygon of the
displaced orbit is used directly. For `x₀ = 0` this is (16.6). -/
lemma middle {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 500) (hεc : 4 * π * ε ≤ cw) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ k₀ q₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ q : ℕ, q₀ ≤ q → ∀ τ : ℂ,
      ‖τ‖ ≤ κ * q → ∀ v : ℂ, v = 2 * π * I / (q + τ) → ∀ m : ℕ, m = ⌊ε * q⌋₊ →
      ε * q / 2 ≤ m ∧ 2 * m ≤ q ∧ ‖m * v‖ ≤ cw ∧ ∀ x₀ : ℂ, ‖x₀‖ ≤ κ →
        ∃ y : ℂ, y ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
          ((S i).F v)^[q - 2 * m] ((S i).ch m v x₀) = (S i).ch m v y ∧
          ‖(S i).bx m v y - (τ - (S i).Ax m v x₀)‖ ≤ C / q := by
  have hε1' : ε < 1 := by linarith
  have hπ := Real.pi_pos
  obtain ⟨C6, hC6, h6⟩ := lemma_16_6
  obtain ⟨U, A, d, m₁, hUo, hUc, h0U, hA, hUA, hd, hd1, hm₁, hball, hVlow⟩ := geo hε hε1'
  obtain ⟨L, hL, k₁, η, hη, hV0⟩ := V0_facts H hUc hA hUA hm₁ hVlow
  obtain ⟨K, hKc, hKs, δt, hδt, hK⟩ := X_unif hε hε1' (δ := d / 4) (by positivity)
  obtain ⟨k₂, J₂, hJ₂⟩ := e_div_d0 H hKc hKs (r' := ε / 2) (by positivity) (by linarith)
    (δ := d / 4) (by positivity)
  obtain ⟨k₃, j₃, hj₃, hest⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  set G := Real.exp (8 * π * L) with hG
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  set κ := min (min (1 / 2) (δt / 2)) (d / (8 * G)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ δt / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ * (8 * G) ≤ d := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨q₁, hq₁⟩ := exists_nat_gt (2 / ε)
  obtain ⟨q₂, hq₂⟩ := exists_nat_gt (2 * (j₃ : ℝ) / ε)
  obtain ⟨q₃, hq₃⟩ := exists_nat_gt (4 * π / η)
  obtain ⟨q₄, hq₄⟩ := exists_nat_gt (64 * π * L / d)
  refine ⟨80 * π + C6 * (8 * π * L / d) ^ 2, κ, by positivity, hκ0, max k₁ (max k₂ k₃),
    max (2 * J₂) (max q₁ (max q₂ (max q₃ (max q₄ 100)))), fun i hi q hq τ hτ v hv m hm => ?_⟩
  simp only [max_le_iff] at hi hq
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hqJ, hq1, hq2, hq3, hq4, hq5⟩ := hq
  have hq100 : (100 : ℝ) ≤ q := by exact_mod_cast hq5
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have b1 : 2 ≤ ε * q := by
    have h1 : 2 / ε < q := hq₁.trans_le (by exact_mod_cast hq1)
    rw [div_lt_iff₀ hε] at h1; linarith
  have b2 : 2 * (j₃ : ℝ) ≤ ε * q := by
    have h1 : 2 * (j₃ : ℝ) / ε < q := hq₂.trans_le (by exact_mod_cast hq2)
    rw [div_lt_iff₀ hε] at h1; linarith
  have b3 : 4 * π / q ≤ η := by
    have h1 : 4 * π / η < q := hq₃.trans_le (by exact_mod_cast hq3)
    rw [div_lt_iff₀ hη] at h1
    rw [div_le_iff₀ hqpos]; linarith
  have b4 : 64 * π * L ≤ q * d := by
    have h1 : 64 * π * L / d < q := hq₄.trans_le (by exact_mod_cast hq4)
    rw [div_lt_iff₀ hd] at h1; linarith
  -- the turn `m`
  have m1 : ε * q / 2 ≤ m := by
    have := Nat.lt_floor_add_one (ε * q)
    rw [← hm] at this; linarith
  have m2 : (m : ℝ) ≤ ε * q := by rw [hm]; exact Nat.floor_le (by positivity)
  have m3 : 2 * m ≤ q := by
    have : (2 * m : ℝ) ≤ q := by nlinarith
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  -- the parameter
  have t1 : ‖τ / q‖ ≤ κ := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hqpos]; exact hτ
  have t2 : (q : ℝ) / 2 ≤ ‖(q : ℂ) + τ‖ := by
    have := norm_sub_norm_le (q : ℂ) (-τ)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at this
    nlinarith
  have t3 : (q : ℂ) + τ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hv0 : v ≠ 0 := by rw [hv]; exact div_ne_zero tpi_ne t3
  have v1 : ‖v‖ ≤ 4 * π / q := by
    rw [hv, norm_div, norm_tpi, div_le_div_iff₀ (by linarith) hqpos]
    nlinarith
  have v2 : ‖v‖ ≤ 1 / 4 := by
    refine v1.trans ?_
    rw [div_le_iff₀ hqpos]; nlinarith [Real.pi_lt_d2]
  have hmv : ‖m * v‖ ≤ cw := by
    rw [norm_mul, Complex.norm_natCast]
    calc (m : ℝ) * ‖v‖ ≤ ε * q * (4 * π / q) := mul_le_mul m2 v1 (norm_nonneg _) (by positivity)
      _ = 4 * π * ε := by field_simp
      _ ≤ _ := hεc
  refine ⟨m1, m3, hmv, fun x₀ hx₀ => ?_⟩
  set c := S i with hc
  set s := Complex.log v with hs
  have hes : exp s = v := Complex.exp_log hv0
  obtain ⟨hvr, hμ, hVL, hVLip, hVne, hW⟩ := hV0 i hi1 s (by rw [hes]; exact v1.trans b3)
  rw [hes] at hvr hμ hW
  obtain ⟨-, hE⟩ := hest i hi3 m (by
    have : (j₃ : ℝ) ≤ m := by linarith
    exact_mod_cast this) v (by linarith [cw_pos])
  have hd0 := H.d0_ne i s (by rw [hes]; exact hvr)
  set w := c.w0 s
  set D := c.d0 s
  set μ := exp v with hμdef
  have hμ1 : ‖μ - 1‖ ≤ 8 * π / q := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := v) (by linarith)
    have h2 := norm_le_norm_add_norm_sub' (μ - 1) v
    have h3 : 8 * π / q = 2 * (4 * π / q) := by ring
    rw [h3]; nlinarith [norm_nonneg v]
  -- positions of the visits
  have hpos : ∀ j : ℕ, m ≤ j → j ≤ q - m → ((j : ℝ) / q) ∈ Icc (ε / 2) (1 - ε / 2) ∧
      ‖c.e j v / D - 1‖ ≤ d / 4 ∧ ‖(c.u j v - w) / D - gam ((j : ℝ) / q)‖ ≤ d / 2 := by
    intro j hj1 hj2
    have hjm : (m : ℝ) ≤ j := by exact_mod_cast hj1
    have hjq : (j : ℝ) + m ≤ q := by exact_mod_cast (by omega : j + m ≤ q)
    have hjpos : 0 < j := by
      have : (0 : ℝ) < j := by linarith
      exact_mod_cast this
    have hmem : ∀ l : ℕ, m ≤ l → l ≤ q - m → ((l : ℝ) / q) ∈ Icc (ε / 2) (1 - ε / 2) := by
      intro l hl1 hl2
      have h1 : (m : ℝ) ≤ l := by exact_mod_cast hl1
      have h2 : (l : ℝ) + m ≤ q := by exact_mod_cast (by omega : l + m ≤ q)
      exact ⟨by rw [le_div_iff₀ hqpos]; linarith, by rw [div_le_iff₀ hqpos]; linarith⟩
    have hlog : ∀ l : ℕ, 0 < l → s + Real.log l
        = Complex.log (2 * π * I * ((l : ℝ) / q : ℝ) / (1 + τ / q)) := by
      intro l hl
      rw [log_natMul hl hv0]
      congr 1
      have h1 : 1 + τ / q = (q + τ) / q := by field_simp
      rw [h1, hv]; push_cast; field_simp
    have hJ : m ≤ q - m := by omega
    have hJ0 : 0 < q - m := by omega
    have h1 := hJ₂ i hi2 (q - m) (by omega) s (by
      rw [hlog _ hJ0]
      exact (hK (τ / q) (by linarith) _ (hmem _ hJ le_rfl)).1) j (by
        have : ((q - m : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q m
        nlinarith) hj2
    rw [hes, hlog j hjpos] at h1
    have h2 := (hK (τ / q) (by linarith) _ (hmem j hj1 hj2)).2
    refine ⟨hmem j hj1 hj2, h1.1, ?_⟩
    calc _ = ‖((c.u j v - w) / D - X (Complex.log (2 * π * I * ((j : ℝ) / q : ℝ) / (1 + τ / q))))
          + (X (Complex.log (2 * π * I * ((j : ℝ) / q : ℝ) / (1 + τ / q))) - gam ((j : ℝ) / q))‖ := by
          ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith [h1.2]
  -- the two orbits in the directed coordinate
  set P : ℕ → ℂ := fun k => (c.F v)^[k] (c.ch m v x₀) with hP
  set xP : ℕ → ℂ := fun k => (P k - w) / D with hxP
  set xu : ℕ → ℂ := fun k => (c.u (m + k) v - w) / D with hxu
  have hPx : ∀ k, P k = w + D * xP k := fun k => by simp only [hxP]; field_simp; ring
  have hux : ∀ k, c.u (m + k) v = w + D * xu k := fun k => by simp only [hxu]; field_simp; ring
  have hPs : ∀ k, xP (k + 1) = xP k + (μ - 1) * c.V0 s (xP k) := by
    intro k
    have h1 : P (k + 1) = c.F v (P k) := by simp only [hP, Function.iterate_succ_apply']
    rw [hPx k, hW] at h1
    simp only [hxP] at h1 ⊢
    rw [h1]; field_simp; ring
  have hus : ∀ k, xu (k + 1) = xu k + (μ - 1) * c.V0 s (xu k) := by
    intro k
    have h1 : c.u (m + (k + 1)) v = c.F v (c.u (m + k) v) := by
      rw [← add_assoc, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hux k, hW] at h1
    simp only [hxu] at h1 ⊢
    rw [h1]; field_simp; ring
  set n := q - 2 * m with hn
  have hnq : (n : ℝ) = q - 2 * m := by rw [hn, Nat.cast_sub m3]; push_cast; ring
  set ξ : ℕ → ℝ := fun k => ((m + k : ℕ) : ℝ) / q with hξ
  have hξm : ∀ k ≤ n, ξ k ∈ Icc (ε / 2) (1 - ε / 2) := fun k hk =>
    (hpos (m + k) (by omega) (by omega)).1
  have hug : ∀ k ≤ n, ‖xu k - gam (ξ k)‖ ≤ d / 2 := fun k hk =>
    (hpos (m + k) (by omega) (by omega)).2.2
  have hρ := (hpos m le_rfl (by omega)).2.1
  set ρ := c.e m v / D with hρdef
  have hdist : ∀ k ≤ n, ‖xP k - xu k‖ ≤ (1 + 8 * π * L / q) ^ k * (2 * κ) ∧ ‖xP k - xu k‖ ≤ d / 4 := by
    have hgr : ∀ k ≤ n, (1 + 8 * π * L / q) ^ k * (2 * κ) ≤ d / 4 := by
      intro k hk
      have h1 : (1 + 8 * π * L / q) ^ k ≤ G := by
        calc _ ≤ (Real.exp (8 * π * L / q)) ^ k :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (8 * π * L / q)]) _
          _ = Real.exp (k * (8 * π * L / q)) := by rw [← Real.exp_nat_mul]
          _ ≤ _ := by
              refine Real.exp_le_exp.2 ?_
              have hkq : (k : ℝ) ≤ q := by exact_mod_cast (by omega : k ≤ q)
              calc _ ≤ (q : ℝ) * (8 * π * L / q) := mul_le_mul_of_nonneg_right hkq (by positivity)
                _ = _ := by field_simp
      calc _ ≤ G * (2 * κ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := by linarith
    intro k
    induction k with
    | zero =>
      intro hk
      have e : xP 0 - xu 0 = ρ * x₀ := by
        simp only [hxP, hxu, hP, hρdef, Function.iterate_zero, id, add_zero, Comp.ch]
        ring
      have h1 : ‖ρ‖ ≤ 2 := by
        have := norm_le_norm_add_norm_sub' ρ 1
        rw [norm_one] at this; linarith
      have h2 : ‖xP 0 - xu 0‖ ≤ (1 + 8 * π * L / q) ^ 0 * (2 * κ) := by
        rw [e, norm_mul, pow_zero, one_mul]
        exact mul_le_mul h1 hx₀ (norm_nonneg _) zero_le_two
      exact ⟨h2, h2.trans (hgr 0 hk)⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hug k (by omega)
      have hsub := (hball (ξ k) (hξm k (by omega))).1
      have hu : xu k ∈ U := hsub (by rw [mem_ball, dist_eq_norm]; linarith)
      have hp : xP k ∈ U := hsub (by
        rw [mem_ball, dist_eq_norm]
        calc _ = ‖(xP k - xu k) + (xu k - gam (ξ k))‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
          _ < _ := by linarith)
      have h4 : ‖xP (k + 1) - xu (k + 1)‖ ≤ (1 + 8 * π * L / q) ^ (k + 1) * (2 * κ) := by
        rw [hPs, hus]
        have e : xP k + (μ - 1) * c.V0 s (xP k) - (xu k + (μ - 1) * c.V0 s (xu k))
            = (xP k - xu k) + (μ - 1) * (c.V0 s (xP k) - c.V0 s (xu k)) := by ring
        rw [e]
        calc _ ≤ ‖xP k - xu k‖ + 8 * π / q * (L * ‖xP k - xu k‖) := by
              refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
              rw [norm_mul]
              exact mul_le_mul hμ1 (hVLip _ hp _ hu) (norm_nonneg _) (by positivity)
          _ = (1 + 8 * π * L / q) * ‖xP k - xu k‖ := by ring
          _ ≤ (1 + 8 * π * L / q) * ((1 + 8 * π * L / q) ^ k * (2 * κ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      exact ⟨h4, h4.trans (hgr _ hk)⟩
  have hPg : ∀ k ≤ n, ‖xP k - gam (ξ k)‖ ≤ 3 * d / 4 := by
    intro k hk
    calc _ = ‖(xP k - xu k) + (xu k - gam (ξ k))‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith [(hdist k hk).2, hug k hk]
  have hPT : ∀ k ≤ n, xP k ∈ ball (gam (ξ k)) d := fun k hk => by
    rw [mem_ball, dist_eq_norm]; linarith [hPg k hk]
  have hTU : ∀ k ≤ n, ball (gam (ξ k)) d ⊆ ball (gam (ξ k)) (2 * d) := fun k _ =>
    ball_subset_ball (by linarith)
  have hPU : ∀ k ≤ n, xP k ∈ U := fun k hk => (hball _ (hξm k hk)).1 (hTU k hk (hPT k hk))
  have hstep : ∀ k ≤ n, ‖xP (k + 1) - xP k‖ < d := by
    intro k hk
    rw [hPs, add_sub_cancel_left, norm_mul]
    calc _ ≤ 8 * π / q * L := mul_le_mul hμ1 (hVL _ (hPU k hk)) (norm_nonneg _) (by positivity)
      _ < d := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hqpos]
        have : 0 < π * L := by positivity
        nlinarith
  -- the two ends
  have hξ0 : ξ 0 = (m : ℝ) / q := by simp [hξ]
  have hξ0' : 0 < ξ 0 ∧ ξ 0 ≤ 1 / 500 := by
    rw [hξ0]; refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hqpos]; nlinarith
  have hξn : ξ n = 1 - ξ 0 := by
    have : ((m + n : ℕ) : ℝ) = q - m := by push_cast; rw [hnq]; ring
    simp only [hξ, add_zero, this]; field_simp
  have hlow := gam_low hξ0'.1 hξ0'.2
  have hgn : gam (ξ n) = gam (ξ 0) + (-1 / 2 + ξ 0) := by rw [hξn, gam_symm]
  have e0 := hPg 0 (Nat.zero_le _)
  have en := hPg n le_rfl
  have h0end : xP 0 ∈ U ∧ (xP 0).im < 0 ∧ 0 < (xP 0).re := by
    refine ⟨hPU 0 (Nat.zero_le _), ?_, ?_⟩
    · have := (abs_le.1 ((Complex.abs_im_le_norm _).trans e0)).2
      rw [Complex.sub_im] at this; linarith
    · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans e0)).1
      rw [Complex.sub_re, gam_re] at this; linarith [hξ0'.2]
  have hnend : xP n ∈ U ∧ (xP n).im < 0 ∧ (xP n).re < 0 := by
    refine ⟨hPU n le_rfl, ?_, ?_⟩
    · have := (abs_le.1 ((Complex.abs_im_le_norm _).trans en)).2
      rw [Complex.sub_im, hgn] at this
      simp only [Complex.add_im, Complex.ofReal_im] at this
      have h2 : (-1 / 2 : ℂ).im = 0 := by norm_num
      rw [h2] at this; linarith
    · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans en)).2
      rw [Complex.sub_re, gam_re, hξn] at this; linarith [hξ0'.2]
  -- the residue theorem
  have hres := residue (c := c) (s := s) (by rw [hes]; exact hE.diff)
    (H.fixed i s (by rw [hes]; exact hvr)) (H.mult i s (by rw [hes]; exact hvr)) hd0
    (by rw [hes]; exact hμ) hUo hUc h0U hVne xP n (fun k hk =>
      ⟨ball (gam (ξ k)) (2 * d), convex_ball _ _, (hball _ (hξm k hk.le)).1,
        (hball _ (hξm k hk.le)).2, hTU k hk.le (hPT k hk.le), by
          have h1 := hstep k hk.le
          have h2 := hPT k hk.le
          rw [mem_ball, dist_eq_norm] at h2 ⊢
          calc _ = ‖(xP (k + 1) - xP k) + (xP k - gam (ξ k))‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
            _ < _ := by linarith⟩) h0end hnend
  rw [hes] at hres
  change ∑ k ∈ Finset.range n, segInt (om (c.F v)) (w + D * xP k) (w + D * xP (k + 1))
      + segInt (om (c.F v)) (w + D * xP n) (w + D * xP 0) = _ at hres
  simp only [← hPx] at hres
  -- every side contributes `1 + O(1/q²)`
  have hside : ∀ k ∈ Finset.range n, ‖segInt (om (c.F v)) (P k) (P (k + 1)) - 1‖
      ≤ C6 * (8 * π * L / d) ^ 2 / q ^ 2 := by
    intro k hk
    have hk' : k ≤ n := (Finset.mem_range.1 hk).le
    have hDn : 0 < ‖D‖ := norm_pos_iff.2 hd0
    have h1 : P (k + 1) = c.F v (P k) := by simp only [hP, Function.iterate_succ_apply']
    have hdisp : ∀ x : ℂ, c.F v (w + D * x) - (w + D * x) = D * ((μ - 1) * c.V0 s x) := by
      intro x; rw [hW]; ring
    have hx0 : xP k ≠ 0 := by
      intro h0
      have := (hball _ (hξm k hk')).2 _ (hTU k hk' (hPT k hk'))
      rw [h0] at this; simp at this
    have h2 := h6 (c.F v) (P k) (‖D‖ * d) (8 * π * L / (q * d)) (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith) hE.diff.differentiableOn (fun z hz => by
        set x := (z - w) / D with hx
        have hzx : z = w + D * x := by rw [hx]; field_simp; ring
        have hxU : x ∈ U := by
          refine (hball _ (hξm k hk')).1 ?_
          rw [mem_ball, dist_eq_norm, hzx, hPx k] at hz
          have e : w + D * x - (w + D * xP k) = D * (x - xP k) := by ring
          rw [e, norm_mul] at hz
          have h3 : ‖x - xP k‖ < d := lt_of_mul_lt_mul_left hz hDn.le
          rw [mem_ball, dist_eq_norm]
          calc _ = ‖(x - xP k) + (xP k - gam (ξ k))‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
            _ < _ := by linarith [hPg k hk']
        rw [hzx, hdisp, norm_mul, norm_mul]
        calc _ ≤ ‖D‖ * (8 * π / q * L) := by
              refine mul_le_mul_of_nonneg_left ?_ hDn.le
              exact mul_le_mul hμ1 (hVL x hxU) (norm_nonneg _) (by positivity)
          _ = _ := by field_simp) (by
        rw [← sub_ne_zero, hPx k, hdisp]
        exact mul_ne_zero hd0 (mul_ne_zero hμ (hVne _ (hPU k hk') hx0)))
    rw [h1]
    refine h2.trans (le_of_eq ?_); field_simp
  have hsum : ‖∑ k ∈ Finset.range n, segInt (om (c.F v)) (P k) (P (k + 1)) - n‖
      ≤ C6 * (8 * π * L / d) ^ 2 / q := by
    have e : ∑ k ∈ Finset.range n, segInt (om (c.F v)) (P k) (P (k + 1)) - n
        = ∑ k ∈ Finset.range n, (segInt (om (c.F v)) (P k) (P (k + 1)) - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    refine (norm_sum_le_of_le _ hside).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnq' : (n : ℝ) ≤ q := by rw [hnq]; linarith
    calc _ ≤ (q : ℝ) * (C6 * (8 * π * L / d) ^ 2 / q ^ 2) :=
          mul_le_mul_of_nonneg_right hnq' (by positivity)
      _ = _ := by field_simp
  -- the position of the end point
  set y := (P n - c.u m v) / c.e m v with hy
  have hyP : c.ch m v y = P n := hE.ch_pos _
  have hρy : ρ * y = xP n - xu 0 := by
    have he : c.e m v ≠ 0 := hE.he
    simp only [hy, hρdef, hxP, hxu, add_zero]; field_simp; ring
  have hyy : ‖y - (-1 / 2)‖ < 1 / 200 := by
    set E1 := xP n - xu 0 - (-1 / 2 + ξ 0) with hE1
    have h1 : ‖E1‖ ≤ 5 * d / 4 := by
      have e : E1 = (xP n - gam (ξ n)) - (xu 0 - gam (ξ 0)) := by rw [hE1, hgn]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith [hug 0 (Nat.zero_le _)]
    have h2 : y = (-1 / 2) + ξ 0 + E1 - (ρ - 1) * y := by
      have : xP n - xu 0 = E1 + (-1 / 2 + ξ 0) := by rw [hE1]; ring
      rw [this] at hρy; linear_combination hρy
    have h3 : ‖(ξ 0 : ℂ)‖ ≤ 1 / 500 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hξ0'.1.le]; exact hξ0'.2
    have h4 : ‖(ρ - 1) * y‖ ≤ d / 4 * ‖y‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    have h5 : ‖y‖ ≤ 1 := by
      have h6 : ‖y‖ ≤ 1 / 2 + 1 / 500 + 5 * d / 4 + d / 4 * ‖y‖ := by
        calc ‖y‖ = ‖(-1 / 2) + (ξ 0 : ℂ) + E1 - (ρ - 1) * y‖ := congrArg norm h2
          _ ≤ ‖(-1 / 2 : ℂ)‖ + ‖(ξ 0 : ℂ)‖ + ‖E1‖ + ‖(ρ - 1) * y‖ :=
              (norm_sub_le _ _).trans (add_le_add_left norm_add₃_le _)
          _ ≤ _ := by
              have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
              rw [this]; linarith
      have h7 : d / 4 * ‖y‖ ≤ 1 / 40000 * ‖y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    have h8 : d / 4 * ‖y‖ ≤ d / 4 * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have e : y - (-1 / 2) = ξ 0 + E1 - (ρ - 1) * y := by linear_combination h2
    rw [e]
    calc _ ≤ ‖(ξ 0 : ℂ)‖ + ‖E1‖ + ‖(ρ - 1) * y‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < _ := by linarith
  refine ⟨y, by rw [mem_ball, dist_eq_norm]; exact hyy, hyP.symm, ?_⟩
  -- the chord
  obtain ⟨Φ, -, hΦ⟩ := hE.exists_prim
  have hP0 : P 0 = c.ch m v x₀ := rfl
  have mem0 : P 0 ∈ c.ch m v '' Nn := by
    rw [hP0]; refine mem_image_of_mem _ (mem_zero ?_)
    have : d / (8 * G) ≤ d := div_le_self hd.le (by linarith)
    have : κ ≤ d := (min_le_right _ _).trans this
    linarith
  have memn : P n ∈ c.ch m v '' Nn := by
    rw [← hyP]; exact mem_image_of_mem _ (mem_half (by linarith))
  rw [hΦ _ memn _ mem0] at hres
  obtain ⟨-, hasy⟩ := res_asymp v hv0 v2
  have hT : 2 * π * I / v = q + τ := by rw [hv]; field_simp [tpi_ne]
  rw [hT] at hasy
  have hAx : c.Ax m v x₀ = Φ (P 0) - Φ (c.u m v) := by
    rw [Comp.Ax, Comp.A, ← hP0]; exact hΦ _ Est.u_mem _ mem0
  have hbx : c.bx m v y = -(Φ (P n) - Φ (c.u m v)) - 2 * m := by
    rw [Comp.bx, Comp.b, Comp.A, hyP, hΦ _ Est.u_mem _ memn]
  have hnC : (n : ℂ) = q - 2 * m := by
    have : ((n : ℝ) : ℂ) = ((q - 2 * m : ℝ) : ℂ) := by rw [hnq]
    push_cast at this; exact this
  set Sg := ∑ k ∈ Finset.range n, segInt (om (c.F v)) (P k) (P (k + 1)) with hSg
  have e : c.bx m v y - (τ - c.Ax m v x₀)
      = (2 * π * I * ((μ + 1) / (2 * (μ - 1))) - (q + τ)) - (Sg - n) := by
    rw [← hres, hAx, hbx, hnC]; ring
  rw [e]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 20 * (4 * π / q) + C6 * (8 * π * L / d) ^ 2 / q :=
        add_le_add (hasy.trans (by linarith)) hsum
    _ = _ := by ring

end
end GeneralMultibrot.Passage
