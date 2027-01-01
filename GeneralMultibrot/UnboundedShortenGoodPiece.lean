/- Quantitative six-piece argument control from actual holomorphic
half-plane paths, based on Kurik MLC/Shorten.lean (Apache-2.0),
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedShortenGoodPath
public import GeneralMultibrot.UnboundedShortenPacking
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
lemma ang_of_var {c : unitInterval → ℍ} (hc : Continuous c) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hv : eVariationOn c univ ≤ ENNReal.ofReal ℓ)
    {h : unitInterval → ℂ} {A r₀ : ℝ} (hA : 0 ≤ A) (hr₀ : 0 < r₀) (h1 : ∀ t, 1 / 2 ≤ ‖h t‖)
    (h2 : ∀ s t, dist (c s) (c t) ≤ r₀ → ‖h s - h t‖ ≤ A * dist (c s) (c t)) : Ang h (8 * A * ℓ) := by
  intro θ hθ hθh
  have key : ∀ s t : unitInterval, s ≤ t → |θ s - θ t| ≤ 8 * A * ℓ := by
    intro s t hst
    have u1 := CompactSpace.uniformContinuous_of_continuous hθ
    have u2 := CompactSpace.uniformContinuous_of_continuous hc
    obtain ⟨δ₁, d1, hδ₁⟩ := Metric.uniformContinuous_iff.1 u1 1 one_pos
    obtain ⟨δ₂, d2, hδ₂⟩ := Metric.uniformContinuous_iff.1 u2 r₀ hr₀
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ₁ δ₂)
    have hm : 0 < min δ₁ δ₂ := lt_min d1 d2
    have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hst' : (s : ℝ) ≤ t := hst
    set u : ℕ → unitInterval := fun j => projIcc 0 1 zero_le_one (s + min (j / N : ℝ) 1 * (t - s)) with hu
    have hmem : ∀ j : ℕ, (s + min (j / N : ℝ) 1 * (t - s) : ℝ) ∈ Icc (0 : ℝ) 1 := fun j => by
      have a1 : 0 ≤ min (j / N : ℝ) 1 := le_min (by positivity) zero_le_one
      have a2 := min_le_right (j / N : ℝ) 1
      constructor <;> nlinarith [s.2.1, t.2.2, mul_nonneg a1 (sub_nonneg.2 hst')]
    have huv : ∀ j, (u j : ℝ) = s + min (j / N : ℝ) 1 * (t - s) := fun j => by rw [hu]; simp only; rw [projIcc_of_mem _ (hmem j)]
    have hmono : Monotone u := fun i j hij => by
      refine monotone_projIcc _ ?_
      have : min (i / N : ℝ) 1 ≤ min (j / N : ℝ) 1 := min_le_min_right _ (by gcongr)
      nlinarith
    have hu0 : u 0 = s := by ext; rw [huv]; simp
    have huN : u N = t := by ext; rw [huv]; simp [div_self hN0.ne']
    have hstep : ∀ j, dist (u (j + 1)) (u j) < min δ₁ δ₂ := fun j => by
      rw [Subtype.dist_eq, huv, huv, Real.dist_eq]
      have e : (s + min ((j + 1 : ℕ) / N : ℝ) 1 * (t - s) - (s + min (j / N : ℝ) 1 * (t - s)) : ℝ) =
        (min ((j + 1 : ℕ) / N : ℝ) 1 - min (j / N : ℝ) 1) * (t - s) := by ring
      rw [e, abs_mul]
      have e1 : |min ((j + 1 : ℕ) / N : ℝ) 1 - min (j / N : ℝ) 1| ≤ 1 / N := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
        have : ((j + 1 : ℕ) / N - j / N : ℝ) = 1 / N := by push_cast; ring
        rw [this, abs_of_pos (by positivity)]
      have e2 : |(t - s : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [s.2.1, t.2.2]
      have e3 : 1 / (N : ℝ) < min δ₁ δ₂ := by
        rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hm] at hN; linarith
      calc _ ≤ 1 / (N : ℝ) * 1 := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ < _ := by linarith
    have hpt : ∀ j, |θ (u (j + 1)) - θ (u j)| ≤ 8 * A * dist (c (u (j + 1))) (c (u j)) := fun j => by
      have a1 := hδ₁ ((hstep j).trans_le (min_le_left _ _))
      have a2 := hδ₂ ((hstep j).trans_le (min_le_right _ _))
      rw [Real.dist_eq] at a1
      have a3 := h2 _ _ a2.le
      have a4 := arg_close (h1 _) (hθh (u (j + 1))) (hθh (u j))
      have a5 := abs_le_of_exp_close a1.le
      have a6 : ‖exp ((θ (u (j + 1)) - θ (u j) : ℝ) * Complex.I) - 1‖ =
          ‖exp (θ (u (j + 1)) * Complex.I) - exp (θ (u j) * Complex.I)‖ := by
        have : exp ((θ (u (j + 1)) - θ (u j) : ℝ) * Complex.I) - 1 =
          (exp (θ (u (j + 1)) * Complex.I) - exp (θ (u j) * Complex.I)) * exp (-(θ (u j)) * Complex.I) := by
          rw [sub_mul, ← exp_add, ← exp_add]; congr 2
          · push_cast; ring
          · rw [show (θ (u j) * Complex.I + -(θ (u j)) * Complex.I : ℂ) = 0 by ring, exp_zero]
        rw [this, norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
      rw [a6] at a5
      linarith
    have hsum : θ (u N) - θ (u 0) = ∑ j ∈ Finset.range N, (θ (u (j + 1)) - θ (u j)) :=
      (Finset.sum_range_sub (fun j => θ (u j)) N).symm
    rw [abs_sub_comm, ← hu0, ← huN, hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hpt j).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_dist_le c hℓ hv hmono N) (by positivity)
  intro s t
  rcases le_total s t with h | h
  · exact key s t h
  · rw [abs_sub_comm]; exact key t s h

lemma near_bound {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H (ball 0 1)) (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖H z‖ < 1) {u : ℂ}
    (hu : ‖u‖ ≤ 1 / 3) {η : ℝ} (hη : 1 - η ≤ ‖H 0‖) : ‖H u - H 0‖ ≤ 3 * η * ‖u‖ := by
  have hu1 : ‖u‖ < 1 := by linarith
  have h0 := hm 0 (by simp)
  have h1 := UnboundedCenterPick.φ_le hd hm hu1 (v := 0) (by simp)
  have h2 : UnboundedCenterPick.φ 0 u = u := by simp [UnboundedCenterPick.φ]
  rw [h2] at h1
  have hne := UnboundedCenterPick.den_ne h0 (hm u hu1)
  have h3 : ‖H u - H 0‖ ≤ ‖u‖ * ‖1 - conj (H 0) * H u‖ := by
    rwa [UnboundedCenterPick.φ, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)] at h1
  have h4 : ‖1 - conj (H 0) * H u‖ ≤ (1 - ‖H 0‖ ^ 2) + ‖H u - H 0‖ := by
    have e : 1 - conj (H 0) * H u = ((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ) - conj (H 0) * (H u - H 0) := by
      have : conj (H 0) * H 0 = ((‖H 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq]
      push_cast at this ⊢; linear_combination -this
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg (H 0)]), norm_mul, RCLike.norm_conj]
    have := mul_le_of_le_one_left (norm_nonneg (H u - H 0)) h0.le
    linarith
  have h5 : 1 - ‖H 0‖ ^ 2 ≤ 2 * η := by nlinarith [norm_nonneg (H 0)]
  have h6 := norm_nonneg u
  have h7 := norm_nonneg (H u - H 0)
  have h8 : ‖H u - H 0‖ ≤ ‖u‖ * (2 * η) + 1 / 3 * ‖H u - H 0‖ := by
    calc _ ≤ ‖u‖ * (2 * η + ‖H u - H 0‖) := h3.trans (mul_le_mul_of_nonneg_left (by linarith) h6)
      _ ≤ _ := by nlinarith
  linarith

lemma tanh_half_lower : (2 : ℝ) / 5 ≤ Real.tanh (1 / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  have h1 : (13 : ℝ) / 8 ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num); linarith
  have h2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-(1 / 2 : ℝ))
  have h4 : Real.exp (-(1 / 2)) ≤ 8 / 13 := by nlinarith
  linarith

/-- `q : ℍ → ℂ` maps the unit ball about `z₀` into `Ω` and `g : Ω → 𝔻`: near `z₀` the composition moves at most
by `4 η d` where `|g q| ≥ 1 - η`. -/
lemma step_bound {q : ℍ → ℂ} (hq : Hol q) {Ω : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω)
    (hgm : ∀ z ∈ Ω, ‖g z‖ < 1) {z₀ z : ℍ} (h0 : ∀ v, dist v z₀ < 1 → q v ∈ Ω) (hz : dist z z₀ ≤ 1 / 4) {η : ℝ}
    (hη : 1 - η ≤ ‖g (q z₀)‖) : ‖g (q z) - g (q z₀)‖ ≤ 4 * η * dist z z₀ := by
  set T := Real.tanh (1 / 2) with hT
  have hT1 := tanh_half_lower
  have hT2 : T < 1 := Real.tanh_lt_one _
  have hT0 : 0 < T := by linarith
  have hTn : ‖(T : ℂ)‖ = T := by rw [norm_real, Real.norm_of_nonneg hT0.le]
  have hsm : ∀ u : ℂ, ‖u‖ < 1 → ‖(T : ℂ) * u‖ < T := fun u hu => by
    rw [norm_mul, hTn]; exact mul_lt_of_lt_one_right hT0 hu
  have hin : ∀ u : ℂ, ‖u‖ < 1 → dk q z₀ (T * u) ∈ Ω := fun u hu => by
    obtain ⟨v, hv⟩ := exists_chart z₀ ((hsm u hu).trans hT2)
    rw [← hv, dk_ycay]
    exact h0 v ((dist_lt_iff_ycay _ _ _).2 (by rw [hv]; exact hsm u hu))
  have hd : DifferentiableOn ℂ (fun u => g (dk q z₀ (T * u))) (ball 0 1) := by
    refine hg.comp ((dk_diff hq z₀).comp (by fun_prop) fun u hu => ?_) fun u hu => hin u (by simpa using hu)
    rw [mem_ball_zero_iff]; exact (hsm u (by simpa using hu)).trans hT2
  have hu : ‖ycay z₀ z / T‖ ≤ 5 / 4 * dist z z₀ := by
    rw [norm_div, hTn, norm_ycay, div_le_iff₀ hT0]
    have h1 := tanh_le (x := dist z z₀ / 2) (by positivity)
    have h2 := dist_nonneg (x := z) (y := z₀)
    nlinarith
  have e1 : (T : ℂ) * (ycay z₀ z / T) = ycay z₀ z := mul_div_cancel₀ _ (by exact_mod_cast hT0.ne')
  have h1 := near_bound hd (fun u hu => hgm _ (hin u hu)) (u := ycay z₀ z / T) (by linarith) (η := η)
    (by simpa [dk_zero] using hη)
  simp only [e1, dk_ycay, mul_zero, dk_zero] at h1
  have hη0 : 0 ≤ η := by have := hgm _ (h0 z₀ (by simp)); linarith
  calc _ ≤ _ := h1
    _ ≤ 3 * η * (5 / 4 * dist z z₀) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hη0 (dist_nonneg (x := z) (y := z₀))]


section Good
variable {Ω : Set ℂ} {g : ℤ → ℂ → ℂ}
lemma good_piece {p : ℂ → ℂ} {J : Set ℤ} (hg : ∀ l ∈ J, DifferentiableOn ℂ (g l) Ω) (hgm : ∀ l ∈ J, ∀ z ∈ Ω, ‖g l z‖ < 1) {F : ℍ → ℂ}
    (hF : Continuous F) (hFB : ∀v, ‖F v‖<1) {q : ℍ → ℂ} (hq : Hol q) (hFq : ∀ v, p (F v) = q v) {x y : ℍ} (κ : Path x y) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hv : eVariationOn κ univ ≤ ENNReal.ofReal ℓ) (hΩ : ∀ t v, dist v (κ t) < 1 → q v ∈ Ω) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (hfar : ∀ l ∈ J, ∀ t, 1 - 3 * ε ≤ ‖g l (q (κ t))‖) : Good Ω g p J (F x) (F y) (96 * ε * ℓ) := by
  have h0 : ∀ t, q (κ t) ∈ Ω := fun t => hΩ t _ (by simp)
  refine ⟨κ.map hF, fun t=>hFB (κ t), fun t => by rw [Path.map_coe, Function.comp_apply, hFq]; exact h0 t, fun l hl => ⟨fun t => ?_, ?_⟩⟩
  · rw [Path.map_coe, Function.comp_apply, hFq]
    exact norm_pos_iff.1 (by linarith [hfar l hl t])
  · have h1 := ang_of_var κ.continuous hℓ hv (h := fun t => g l (q (κ t))) (A := 4 * (3 * ε)) (r₀ := 1 / 4) (by positivity) (by norm_num)
      (fun t => by linarith [hfar l hl t]) (fun s t hst => step_bound hq (hg l hl) (hgm l hl) (hΩ t) hst (hfar l hl t))
    have h2 : ((g l ∘ p) ∘ (κ.map hF)) = fun t => g l (q (κ t)) := by
      funext t; simp only [Function.comp_apply, Path.map_coe]; rw [hFq]
    rw [h2]; exact h1.mono (le_of_eq (by ring))

end Good
end GeneralMultibrot.UnboundedShorten
