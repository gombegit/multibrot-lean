/- Degree-d adaptation of Kaarel Kurik (mandelbrot-mlc), Apache-2.0.
Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Collars.lean source analytic arc inverse and step estimates. -/
module
public import GeneralMultibrot.UnboundedCollarArcs

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

theorem par_inv (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ d > 0, ∀ᶠ x in lim C Λ,
    ∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∀ u : ℂ, ‖u‖ ≤ d →
      ∃ ω', x.1.par x.2.2 x.2.1 ω' = x.1.par x.2.2 x.2.1 ω + x.1.δ x.2.2 x.2.1 * u ∧ ‖ω' - ω - D₀ ω * u‖ ≤ ε * ‖u‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set η := min (1 / (16 * π)) (ε / (64 * π ^ 2))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / (16 * π) := min_le_left _ _
  have hη2 : 64 * π ^ 2 * η ≤ ε := by
    calc _ ≤ 64 * π ^ 2 * (ε / (64 * π ^ 2)) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  obtain ⟨ρ, hρ, Hρ⟩ := X₀_approx (a := a) ha hη
  refine ⟨min ρ (min (a / 2) 1) / (8 * π), by positivity, ?_⟩
  filter_upwards [par_close hC hS (a := a / 2) (b := b + 1) (by positivity) hη 2, lim_s Λ] with x h1 hs ω hre him u hu
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 hs ⊢
  have hω0 : 0 < ω.im := ha.trans_le him.1
  set q : ℂ → ℂ := fun ω => Z.chart i s (Z.par i s ω)
  set r := 8 * π * ‖u‖
  have hr : r ≤ min ρ (min (a / 2) 1) := by
    simp only [r]; rw [le_div_iff₀ (by positivity)] at hu; linarith
  have hr0 : 0 ≤ r := by positivity
  let f' : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ (1 / D₀ ω)
  have hf' : ∀ v, f' v = 1 / D₀ ω * v := fun v => by
    simp only [f', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  let g : f'.NonlinearRightInverse :=
    { toFun := fun v => D₀ ω * v
      nnNorm := ⟨4 * π, by positivity⟩
      bound' := fun v => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_D₀_le hω0) (norm_nonneg v)
      right_inv' := fun v => by rw [hf', ← mul_assoc, one_div_mul_cancel (D₀_ne hω0), one_mul] }
  have hin : ∀ y ∈ closedBall ω r, |y.re| ≤ 2 * π * (2 : ℕ) ∧ y.im ∈ Icc (a / 2) (b + 1) ∧ ‖y - ω‖ ≤ ρ := fun y hy => by
    rw [mem_closedBall_iff_norm] at hy
    have e1 := hy.trans hr
    have e2 := abs_le.1 ((abs_re_le_norm (y - ω)).trans (e1.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have e3 := abs_le.1 ((abs_im_le_norm (y - ω)).trans (e1.trans ((min_le_right _ _).trans (min_le_left _ _))))
    have e4 := abs_le.1 ((abs_im_le_norm (y - ω)).trans (e1.trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [sub_re] at e2; rw [sub_im] at e3 e4
    refine ⟨?_, ⟨by linarith [him.1], by linarith [him.2]⟩, e1.trans (min_le_left _ _)⟩
    rw [abs_le]; push_cast; constructor <;> linarith [hre.1, hre.2]
  have hc : ∀ y ∈ closedBall ω r, ∀ z ∈ closedBall ω r, ‖q y - q z - 1 / D₀ ω * (y - z)‖ ≤ 2 * η * ‖y - z‖ := by
    intro y hy z hz
    obtain ⟨y1, y2, y3⟩ := hin y hy
    obtain ⟨z1, z2, z3⟩ := hin z hz
    have e1 := h1.2 y z y1 z1 y2 z2
    have e2 := Hρ ω y z him.1 y3 z3
    have e3 := norm_add_le ((q y - X₀ y) - (q z - X₀ z)) (X₀ y - X₀ z - 1 / D₀ ω * (y - z))
    rw [show (q y - X₀ y) - (q z - X₀ z) + (X₀ y - X₀ z - 1 / D₀ ω * (y - z)) = q y - q z - 1 / D₀ ω * (y - z) by ring] at e3
    linarith
  have hA : ApproximatesLinearOn q f' (closedBall ω r) ⟨2 * η, by positivity⟩ := fun y hy z hz => by
    rw [hf']; exact hc y hy z hz
  have hsurj := hA.surjOn_closedBall_of_nonlinearRightInverse g hr0 Subset.rfl
  have hu' : q ω + u ∈ closedBall (q ω) ((((g.nnNorm : NNReal) : ℝ)⁻¹ - ((⟨2 * η, by positivity⟩ : NNReal) : ℝ)) * r) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    change ‖u‖ ≤ ((4 * π)⁻¹ - 2 * η) * (8 * π * ‖u‖)
    have : 1 / (8 * π) ≤ (4 * π)⁻¹ - 2 * η := by
      have : 2 * η ≤ 1 / (8 * π) := by
        calc _ ≤ 2 * (1 / (16 * π)) := by gcongr
          _ = _ := by field_simp; norm_num
      have e : (4 * π)⁻¹ = 1 / (8 * π) + 1 / (8 * π) := by field_simp; norm_num
      linarith
    calc ‖u‖ = 1 / (8 * π) * (8 * π * ‖u‖) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨ω', hω', hq⟩ := hsurj hu'
  refine ⟨ω', ?_, ?_⟩
  · rw [← of_chart hs i (Z.par i s ω'), ← of_chart hs i (Z.par i s ω), add_assoc, ← mul_add]
    congr 2
  · have e1 := hc ω' hω' ω (mem_closedBall_self hr0)
    rw [hq, add_sub_cancel_left] at e1
    have e2 : ω' - ω - D₀ ω * u = -(D₀ ω * (u - 1 / D₀ ω * (ω' - ω))) := by
      have := D₀_ne hω0; field_simp; ring
    have e3 : ‖ω' - ω‖ ≤ 8 * π * ‖u‖ := mem_closedBall_iff_norm.1 hω'
    rw [e2, norm_neg, norm_mul]
    calc _ ≤ 4 * π * (2 * η * (8 * π * ‖u‖)) := by gcongr; exacts [norm_D₀_le hω0, e1.trans (by gcongr)]
      _ = 64 * π ^ 2 * η * ‖u‖ := by ring
      _ ≤ _ := by gcongr

/-- the points of the collars in a large disk about `w_i` -/
theorem par_loc (hC : 0 < C) (hS : Schottky) {a b A ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ M : ℕ, ∀ᶠ x in lim C Λ,
    ∀ (j : ℤ) (ω' x₀ : ℂ), ω'.re ∈ Icc 0 (2 * π) → ω'.im ∈ Icc a b → ‖x₀‖ ≤ A →
      x.1.w x.2.2 x.2.1 + x.1.δ x.2.2 x.2.1 * x₀ = x.1.par j x.2.1 ω' → ∃ m : ℤ, |m| ≤ M ∧
        (x.1.n : ℤ) ∣ j - (x.2.2 + m * x.1.h) ∧ x.1.par j x.2.1 ω' = x.1.par x.2.2 x.2.1 (ω' + 2 * π * m) ∧
        ‖x₀ - X₀ (ω' + 2 * π * m)‖ ≤ ε := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  set A' := max A (K + 1) + 1
  have hA' : 0 < A' := by have := le_max_right A (K + 1); simp only [A']; linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * A' + 1)
  refine ⟨M, ?_⟩
  filter_upwards [all_index (par_close (C := C) (Λ := Λ) hC hS (b := b) ha one_pos 1),
    par_close (C := C) (Λ := Λ) hC hS (b := b) ha hε (M + 1), prop_15_6_c hC hS hA', lim_s Λ] with x h1 h2 h3 hs j ω' x₀ hre him hx he
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs hx he ⊢
  have hre' : |ω'.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  have e1 := (h1 j).1 ω' (by simpa using hre') him
  have e2 : ‖Z.chart j s (Z.par j s ω')‖ ≤ K + 1 := by
    have := norm_add_le (Z.chart j s (Z.par j s ω') - X₀ ω') (X₀ ω')
    rw [sub_add_cancel] at this
    linarith [HK ω' him.1 him.2 hre']
  have e3 : Z.w j s - Z.w i s = Z.δ i s * x₀ - Z.δ j s * Z.chart j s (Z.par j s ω') := by
    have := of_chart (Z := Z) hs j (Z.par j s ω'); linear_combination this - he
  have d1 : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne hs i)
  have d2 : 0 < ‖Z.δ j s‖ := norm_pos_iff.2 (δ_ne hs j)
  obtain ⟨m, hm, hd⟩ := h3 j (by
    rw [e3]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul]
    have := le_max_left A (K + 1)
    have := le_max_right A (K + 1)
    refine add_lt_add ?_ ?_
    · rw [mul_comm]; gcongr; simp only [A']; linarith
    · rw [mul_comm]; gcongr; simp only [A']; linarith)
  have hmM : |m| ≤ M := by
    have : ((|m| : ℤ) : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hp : Z.par j s ω' = Z.par i s (ω' + 2 * π * m) := by rw [par_shift, par_congr hd]
  refine ⟨m, hmM, hd, hp, ?_⟩
  have e4 := h2.1 (ω' + 2 * π * m) (by
    have : (ω' + 2 * π * m).re = ω'.re + 2 * π * m := by simp
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hpi]
    have : |(m : ℝ)| ≤ M := by exact_mod_cast hmM
    push_cast; nlinarith) (by simpa using him)
  rwa [← hp, ← he, chart_of hs] at e4

/-- **Disjointness in Lemma 17.1(a)** and simplicity of the curves: a point of the collars determines its level and its place. -/
theorem par_inj (hC : 0 < C) (hS : Schottky) {a b : ℝ} (ha : 0 < a) : ∀ᶠ x in lim C Λ,
    ∀ (j : ℤ) (ω ω' : ℂ), ω.re ∈ Icc 0 (2 * π) → ω'.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      x.1.par x.2.2 x.2.1 ω = x.1.par j x.2.1 ω' → ∃ m : ℤ, (x.1.n : ℤ) ∣ j - (x.2.2 + m * x.1.h) ∧ ω = ω' + 2 * π * m := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  obtain ⟨M, hM⟩ := par_loc (C := C) (Λ := Λ) hC hS (a := a) (b := b) (A := K + 1) ha one_pos
  obtain ⟨c, hc, Hc⟩ := X₀_lower (a := a) (B := 2 * π * (M + 2) + |b - a| + 1) ha (by positivity)
  filter_upwards [hM, par_close (C := C) (Λ := Λ) hC hS (b := b) ha one_pos 1,
    par_close (C := C) (Λ := Λ) hC hS (b := b) ha (ε := c / 2) (by positivity) (M + 1), lim_s Λ]
    with x h1 h2 h3 hs j ω ω' hre hre' him him' he
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs he ⊢
  have hω : |ω.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  have e2 : ‖Z.chart i s (Z.par i s ω)‖ ≤ K + 1 := by
    have := norm_add_le (Z.chart i s (Z.par i s ω) - X₀ ω) (X₀ ω)
    rw [sub_add_cancel] at this
    linarith [HK ω him.1 him.2 hω, h2.1 ω (by simpa using hω) him]
  obtain ⟨m, hmM, hd, hp, -⟩ := h1 j ω' _ hre' him' e2 (by rw [of_chart hs, he])
  refine ⟨m, hd, ?_⟩
  have hm : |(m : ℝ)| ≤ M := by exact_mod_cast hmM
  have hre2 : (ω' + 2 * π * m).re = ω'.re + 2 * π * m := by simp
  have him2 : (ω' + 2 * π * m).im = ω'.im := by simp
  have hb : |(ω' + 2 * π * m).re| ≤ 2 * π * (M + 1 : ℕ) := by
    rw [hre2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hpi, abs_of_nonneg hre'.1]; push_cast; nlinarith [hre'.2]
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have e3 := h3.2 ω (ω' + 2 * π * m) (hω.trans (by push_cast; nlinarith)) hb him (by rwa [him2])
  rw [he, hp] at e3
  have e4 := Hc ω (ω' + 2 * π * m) him.1 (by rw [him2]; exact him'.1) (by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im, him2]
    have g1 : |ω.re - (ω' + 2 * π * m).re| ≤ 2 * π + 2 * π * (M + 1) := by
      refine (abs_sub _ _).trans ?_
      push_cast at hb; linarith
    have g2 : |ω.im - ω'.im| ≤ |b - a| := by
      rw [abs_of_nonneg (by linarith [him.1, him.2] : (0 : ℝ) ≤ b - a), abs_le]; constructor <;> linarith [him.1, him.2, him'.1, him'.2]
    linarith)
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at e3
  have : ‖ω - (ω' + 2 * π * m)‖ = 0 := by nlinarith [norm_nonneg (ω - (ω' + 2 * π * m))]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Lemma 17.2(b)**, for all multipliers near `1`: one turn moves the parameter `ω = χ + iλ` by `i(μ-1)(1 + o(1))`. -/
theorem par_step (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∀ᶠ x in lim C Λ,
    ∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ ω', x.1.par x.2.2 x.2.1 ω' = x.1.par x.2.2 x.2.1 ω
      + t * ((f (x.1.c x.2.1))^[x.1.n] (x.1.par x.2.2 x.2.1 ω) - x.1.par x.2.2 x.2.1 ω) ∧
        ‖ω' - ω - I * exp x.2.1 * t‖ ≤ ε * ‖exp x.2.1 * t‖ := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  -- `V` on the disk of radius `K + 1`
  have hVc : ContinuousOn Vinf (closedBall 0 (K + 1)) := fun y _ => (hasDerivAt_Vinf y).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (K + 1)).exists_bound_of_continuousOn hVc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity)))
  set η := min 1 (ε / (2 * (8 * π)))
  have hη : 0 < η := by positivity
  have hηε : 8 * π * η ≤ ε / 2 := by
    calc _ ≤ 8 * π * (ε / (2 * (8 * π))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨r, hr, Hr⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ℂ) (K + 1)).uniformContinuousOn_of_continuous hVc) η hη
  obtain ⟨d, hd, H⟩ := par_inv (C := C) (Λ := Λ) hC hS (a := a) (b := b) (ε := ε / (2 * (B + 1))) ha (by positivity)
  filter_upwards [H, par_close (C := C) (Λ := Λ) hC hS (b := b) ha (ε := min 1 r) (by positivity) 1,
    prop_15_6_a (C := C) (Λ := Λ) hC hS (A := K + 1) (by linarith) hη, lim_s Λ, lim_s (Real.log (d / (B + 1)))]
    with x h1 h2 h3 hs hs2 ω hre him t ht
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs hs2 ⊢
  have hω0 : 0 < ω.im := ha.trans_le him.1
  have hω : |ω.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  set q := Z.chart i s (Z.par i s ω)
  have e1 := h2.1 ω (by simpa using hω) him
  have e0 := HK ω him.1 him.2 hω
  have e2 : ‖q‖ ≤ K + 1 := by
    have := norm_add_le (q - X₀ ω) (X₀ ω)
    rw [sub_add_cancel] at this
    linarith [e1.trans (min_le_left _ _)]
  have e3 := (h3 q e2).1
  have e4 := Hr q (by simpa using e2) (X₀ ω) (by simp; linarith) (by rw [dist_eq_norm_sub]; exact e1.trans (min_le_right _ _))
  rw [dist_eq_norm_sub] at e4
  have e5 : ‖Z.V i s q‖ ≤ B + 1 := by
    have := norm_add_le (Z.V i s q - Vinf q) (Vinf q)
    rw [sub_add_cancel] at this
    linarith [hB q (by simpa using e2), e3.trans (min_le_left _ _)]
  have hexp : ‖exp s‖ ≤ d / (B + 1) := by
    rw [norm_exp, ← Real.exp_log (show 0 < d / (B + 1) by positivity)]; exact Real.exp_le_exp.2 hs2.le
  have hF : (f (Z.c s))^[Z.n] (Z.par i s ω) - Z.par i s ω = Z.δ i s * (exp s * Z.V i s q) := by
    have h0 := δ_ne (Z := Z) hs i
    rw [V, ret_n, of_chart hs]
    simp only [q, chart]
    have := exp_ne_zero s
    field_simp; ring
  obtain ⟨ω', h4, h5⟩ := h1 ω hre him (t * exp s * Z.V i s q) (by
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (d / (B + 1)) * (B + 1) := by gcongr
      _ = d := by field_simp)
  refine ⟨ω', by rw [h4, hF]; ring, ?_⟩
  have h6 : D₀ ω * (t * exp s * Z.V i s q) - I * exp s * t = exp s * t * (D₀ ω * (Z.V i s q - Vinf (X₀ ω))) := by
    have := Vinf_X₀ hω0; linear_combination (exp s * t) * this
  have h7 : ‖D₀ ω * (t * exp s * Z.V i s q) - I * exp s * t‖ ≤ ε / 2 * ‖exp s * t‖ := by
    rw [h6, norm_mul, norm_mul (D₀ ω), mul_comm]
    have h8 : ‖Z.V i s q - Vinf (X₀ ω)‖ ≤ 2 * η := by
      have := norm_add_le (Z.V i s q - Vinf q) (Vinf q - Vinf (X₀ ω))
      rw [sub_add_sub_cancel] at this; linarith
    have h9 : ‖D₀ ω‖ * ‖Z.V i s q - Vinf (X₀ ω)‖ ≤ 4 * π * (2 * η) := by gcongr; exact norm_D₀_le hω0
    gcongr; linarith
  have h8 : ε / (2 * (B + 1)) * ‖t * exp s * Z.V i s q‖ ≤ ε / 2 * ‖exp s * t‖ := by
    rw [norm_mul, mul_comm t]
    calc _ ≤ ε / (2 * (B + 1)) * (‖exp s * t‖ * (B + 1)) := by gcongr
      _ = _ := by field_simp
  have := norm_add_le (ω' - ω - D₀ ω * (t * exp s * Z.V i s q)) (D₀ ω * (t * exp s * Z.V i s q) - I * exp s * t)
  rw [sub_add_sub_cancel] at this
  linarith

/-- the function `E(x) = 1 - e^{-2πix}` of Section 16.1 -/
noncomputable def E (x : ℂ) : ℂ := 1 - exp (-(2 * π * I * x))

lemma E_X₀ {ω : ℂ} (h : 0 < ω.im) : E (X₀ ω) = -exp (-(I * ω)) := by
  have h1 := one_add_q_ne h
  have h2 := exp_ne_zero (I * ω)
  rw [E, exp_neg, exp_X₀ h, exp_neg]; field_simp; ring

lemma norm_E_X₀ {ω : ℂ} (h : 0 < ω.im) : ‖E (X₀ ω)‖ = Real.exp ω.im := by
  rw [E_X₀ h, norm_neg, norm_exp]; simp

lemma continuous_E : Continuous E := by unfold E; fun_prop

/-- points of a disk about `w_i` with `|E|` below `e^λ` are on no curve of level `λ` -/
theorem par_below (hC : 0 < C) (hS : Schottky) {a b A η : ℝ} (ha : 0 < a) (hη : 0 < η) : ∀ᶠ x in lim C Λ,
    ∀ (j : ℤ) (ω' x₀ : ℂ), ω'.im ∈ Icc a b → ‖x₀‖ ≤ A → ‖E x₀‖ ≤ Real.exp ω'.im - η →
      x.1.w x.2.2 x.2.1 + x.1.δ x.2.2 x.2.1 * x₀ ≠ x.1.par j x.2.1 ω' := by
  obtain ⟨r, hr, Hr⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ℂ) (A + 1)).uniformContinuousOn_of_continuous continuous_E.continuousOn) (η / 2) (by positivity)
  obtain ⟨M, hM⟩ := par_loc (C := C) (Λ := Λ) hC hS (a := a) (b := b) (A := A) ha (ε := min 1 r) (by positivity)
  filter_upwards [hM] with x h1 j ω' x₀ him hx hE he
  obtain ⟨m, ω₁, rfl, hre, him1⟩ := re_red ω'
  rw [par_shift] at he
  rw [← him1] at him hE
  obtain ⟨m', -, -, -, h2⟩ := h1 _ ω₁ x₀ hre him hx he
  have him2 : (ω₁ + 2 * π * m').im = ω₁.im := by simp
  have h3 : ‖X₀ (ω₁ + 2 * π * m')‖ ≤ A + 1 := by
    have := norm_sub_le x₀ (x₀ - X₀ (ω₁ + 2 * π * m'))
    rw [sub_sub_cancel] at this; linarith [h2.trans (min_le_left _ _)]
  have h4 := Hr x₀ (by simp; linarith) _ (by simpa using h3) (by rw [dist_eq_norm_sub]; exact h2.trans (min_le_right _ _))
  rw [dist_eq_norm_sub, norm_sub_rev] at h4
  have h5 := norm_sub_norm_le (E (X₀ (ω₁ + 2 * π * m'))) (E x₀)
  rw [norm_E_X₀ (by rw [him2]; exact ha.trans_le him.1), him2] at h5
  linarith

end Cyc
end GeneralMultibrot.UnboundedNearRoot
