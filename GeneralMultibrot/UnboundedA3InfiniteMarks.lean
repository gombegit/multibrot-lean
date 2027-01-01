/-
Private GeneralMultibrot research development.
Degree-neutral stationary limit-mark contradiction, adapted from
Kurik MLC/PropositionA3.lean section intcase through section stepF,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Actual general-degree displacement and phase transport imported.
-/
module
public import GeneralMultibrot.UnboundedA3Lattice

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex MeasureTheory Function Bornology
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearNeutralExtraction (pfr diff_term exists_plim tlu_tendsto zero_of_integral bdd_or_atTop PLim)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
section intcase
open MeasureTheory

lemma im_ne_ZZ {x : ℂ} (h : x.im ≠ 0) : x ∉ ZZ := by rintro ⟨n, rfl⟩; simp at h

lemma tendsto_WW : Tendsto WW (comap Complex.im atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_WW]
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 * π * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  exact h1.comp tendsto_comap

/-- the order of `Q` at the upper end -/
lemma upper_order {Q : ℂ → ℂ} {A₀ A₁ A₂ : ℂ} (hA : A₀ + A₁ + A₂ ≠ 0)
    (hQ : ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 = A₀ + A₁ * WW x + A₂ * WW x ^ 2) :
    ∃ (m : ℕ) (c : ℂ), c ≠ 0 ∧ Tendsto (fun x => Q x / WW x ^ m) (comap Complex.im atTop) (𝓝 c) ∧ (A₀ = 0 → 1 ≤ m) ∧ (A₀ ≠ 0 → m = 0) := by
  have hev : ∀ᶠ x in comap Complex.im atTop, x ∉ ZZ ∧ WW x - 1 ≠ 0 := by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    have h1 := im_ne_ZZ hx.ne'
    exact ⟨h1, fun h => h1 (WW_eq_one'.1 (sub_eq_zero.1 h))⟩
  have key : ∀ (m : ℕ) (P : ℂ → ℂ), Continuous P → (∀ W, A₀ + A₁ * W + A₂ * W ^ 2 = W ^ m * P W) →
      Tendsto (fun x => Q x / WW x ^ m) (comap Complex.im atTop) (𝓝 (P 0)) := by
    intro m P hP h
    have h1 : Tendsto (fun x => P (WW x) / (WW x - 1) ^ 2) (comap Complex.im atTop) (𝓝 (P 0 / (0 - 1) ^ 2)) :=
      ((hP.tendsto 0).comp tendsto_WW).div ((tendsto_WW.sub_const 1).pow 2) (by norm_num)
    rw [show P 0 / (0 - 1) ^ 2 = P 0 by norm_num] at h1
    refine h1.congr' (hev.mono fun x hx => ?_)
    have h2 := hQ x hx.1
    rw [h] at h2
    have h3 := pow_ne_zero m (WW_ne x)
    have h4 := hx.2
    rw [div_eq_div_iff (pow_ne_zero 2 h4) h3, h2]; ring
  by_cases h0 : A₀ = 0
  · by_cases h1 : A₁ = 0
    · refine ⟨2, A₂, by rw [h0, h1] at hA; simpa using hA, key 2 (fun _ => A₂) continuous_const fun W => by rw [h0, h1]; ring, fun _ => by norm_num,
        fun h => absurd h0 h⟩
    · refine ⟨1, A₁, h1, ?_, fun _ => le_rfl, fun h => absurd h0 h⟩
      have := key 1 (fun W => A₁ + A₂ * W) (by fun_prop) fun W => by rw [h0]; ring
      simpa using this
  · refine ⟨0, A₀, h0, ?_, fun h => absurd h h0, fun _ => rfl⟩
    have := key 0 (fun W => A₀ + A₁ * W + A₂ * W ^ 2) (by fun_prop) fun W => by ring
    simpa using this

/-- conclusions at the upper end -/
lemma upper_concl {s Q : ℂ → ℂ} (hs : Differentiable ℂ s) (hsp : ∀ x, s (x + 1) = s x) (hQp : ∀ x ∉ ZZ, Q (x + 1) = Q x) {A₀ A₁ A₂ : ℂ}
    (hA : A₀ + A₁ + A₂ ≠ 0) (hQ : ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 = A₀ + A₁ * WW x + A₂ * WW x ^ 2) {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hint : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s x) (Q x) ≤ (4 * r + 7) * (2 * π)) :
    (∃ y₀ M : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖s z‖ ≤ M) ∧ (A₀ = 0 → ∀ σ : ℂ, (∀ x, s x = σ) → σ = 0) ∧
      (A₀ ≠ 0 → ∃ y₀ a : ℝ, 0 < a ∧ ∀ z : ℂ, y₀ ≤ z.im → a ≤ ‖Q z‖) := by
  obtain ⟨m, c, hc, hlim, hm1, hm0⟩ := upper_order hA hQ
  have hE0 : ∀ x, 0 ≤ Ed θ (s x) (Q x) := fun x => Ed_nonneg hθ _ _
  have hEp : ∀ x ∉ ZZ, Ed θ (s (x + 1)) (Q (x + 1)) = Ed θ (s x) (Q x) := fun x hx => by rw [hsp, hQp x hx]
  have hsum := sq_sum (E := fun x => Ed θ (s x) (Q x)) hE0 hEp hint
  refine ⟨?_, ?_, ?_⟩
  · have hgd : Differentiable ℂ fun x => s x * (WW x ^ m)⁻¹ := hs.mul ((differentiable_WW.pow m).inv fun x => pow_ne_zero m (WW_ne x))
    obtain ⟨G, hG⟩ := hgd.isExactOn_univ
    have hG : ∀ x, HasDerivAt G (s x * (WW x ^ m)⁻¹) x := fun x => hG x (mem_univ x)
    have hd : ∀ x, HasDerivAt (fun x => G (x + 1) - G x) 0 x := fun x => by
      have h1 := (HasDerivAt.comp_add_const x 1 (hG (x + 1))).fun_sub (hG x)
      rwa [hsp, WW_add_one, sub_self] at h1
    have hγ : ∀ x, G (x + 1) - G x = G (0 + 1) - G 0 := fun x =>
      is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    obtain ⟨y₀, hy₀⟩ := upper_end hs hc hlim hθ (fun r hr => (hint r hr).1) hG hγ
    refine ⟨y₀, 4 * (8 * π) + 4 * ‖G (0 + 1) - G 0‖, fun z hz => (hy₀ z hz).trans ?_⟩
    have := hsum z (Or.inl rfl) 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero] at this
    linarith
  · intro h0 σ hσ
    have hm := hm1 h0
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hG : ∀ x, HasDerivAt (fun x => -σ / (2 * π * I * m) * (WW x ^ m)⁻¹) (s x * (WW x ^ m)⁻¹) x := fun x => by
      have hW := WW_ne x
      have h1 := (((hasDerivAt_WW x).fun_pow m).fun_inv (pow_ne_zero m hW)).const_mul (-σ / (2 * π * I * m))
      refine h1.congr_deriv ?_
      rw [hσ]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := I_ne_zero
      rw [Nat.add_sub_cancel]
      field_simp
      ring
    obtain ⟨y₀, hy₀⟩ := upper_end hs hc hlim hθ (fun r hr => (hint r hr).1) hG (γ := 0) (fun x => by rw [WW_add_one, sub_self])
    by_contra hne
    have hσ0 := norm_pos_iff.2 hne
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * (8 * π) / ‖σ‖)
    rw [div_lt_iff₀ hσ0] at hK
    have h1 := hsum ((y₀ : ℂ) * I) (Or.inl rfl) K
    have h2 : ∑ k ∈ Finset.range K, ‖σ‖ ≤ ∑ k ∈ Finset.range K, 4 * ∫ x in sq ((y₀ : ℂ) * I + k * I), Ed θ (s x) (Q x) :=
      Finset.sum_le_sum fun k _ => by
        have := hy₀ ((y₀ : ℂ) * I + k * I) (by simp)
        rwa [hσ, norm_zero, mul_zero, add_zero] at this
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith
  · intro h0
    have hm := hm0 h0
    subst hm
    have hc0 := norm_pos_iff.2 hc
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (eventually_comap.1 (hlim.norm.eventually (lt_mem_nhds (show ‖c‖ / 2 < ‖c‖ by linarith))))
    refine ⟨y₀, ‖c‖ / 2, half_pos hc0, fun z hz => ?_⟩
    have := hy₀ z.im hz z rfl
    simp only [pow_zero, div_one] at this
    exact this.le

/-- a continuous function of period `1` is bounded on horizontal strips; the maximum is attained -/
lemma strip_max {F : ℂ → ℝ} (hF : Continuous F) (hp : ∀ x, F (x + 1) = F x) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x₀ : ℂ, |x₀.im| ≤ y ∧ ∀ x : ℂ, |x.im| ≤ y → F x ≤ F x₀ := by
  have hK : IsCompact (closedBall (0 : ℂ) (1 + y) ∩ {x | |x.im| ≤ y}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_im.abs continuous_const)
  obtain ⟨x₀, h1, h2⟩ := hK.exists_isMaxOn ⟨0, mem_closedBall_self (by positivity), by simpa using hy⟩ hF.continuousOn
  refine ⟨x₀, h1.2, fun x hx => ?_⟩
  have h3 : F (x + (-⌊x.re⌋ : ℤ)) = F x := periodic_int hp x _
  rw [← h3]
  have h4 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).re = Int.fract x.re := by
    rw [Complex.add_re, Complex.intCast_re, Int.cast_neg]; exact (sub_eq_add_neg _ _).symm
  have h5 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).im = x.im := by simp
  refine h2 ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_), by show |_| ≤ y; rw [h5]; exact hx⟩
  rw [h4, h5, abs_of_nonneg (Int.fract_nonneg _)]
  linarith [Int.fract_lt_one x.re]

/-- the growth of `v` if `Q` stays away from `0` at both ends -/
lemma vert_growth {v Q : ℂ → ℂ} {σ : ℂ} (hv : Differentiable ℂ v) (hvp : ∀ x, v (x + 1) = v x) (hQ : DifferentiableOn ℂ Q ZZᶜ)
    (hQp : ∀ x ∉ ZZ, Q (x + 1) = Q x) (hSS : ∀ x ∉ ZZ, σ = SS v Q x) {a Y : ℝ} (ha : 0 < a) (hY : 1 ≤ Y)
    (hlow : ∀ x : ℂ, Y ≤ |x.im| → a ≤ ‖Q x‖) : ∃ C, ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖) := by
  have hY0 : 0 ≤ Y := by linarith
  have hZ : ∀ x : ℂ, Y ≤ |x.im| → x ∉ ZZ := fun x hx => im_ne_ZZ fun h => by rw [h, abs_zero] at hx; linarith
  have hd : ∀ x : ℂ, Y ≤ |x.im| → HasDerivAt (fun x => v x ^ 2 * Q x) (v x * σ) x := fun x hx =>
    hasDerivAt_sq (s := fun _ => σ) (hv x) (hQ.differentiableAt (isClosed_ZZ.isOpen_compl.mem_nhds (hZ x hx))) (hSS x (hZ x hx))
  obtain ⟨x₁, -, hV₀⟩ := strip_max hv.continuous.norm (fun x => by rw [hvp]) hY0
  -- the values on `|Im x| = Y`
  obtain ⟨C4, hC4⟩ : ∃ C4, ∀ x : ℂ, |x.im| = Y → ‖v x ^ 2 * Q x‖ ≤ C4 := by
    have hK : IsCompact (closedBall (0 : ℂ) (1 + Y) ∩ {x | |x.im| = Y}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_eq Complex.continuous_im.abs continuous_const)
    have hc : ContinuousOn (fun x => v x ^ 2 * Q x) (closedBall (0 : ℂ) (1 + Y) ∩ {x | |x.im| = Y}) := fun x hx =>
      (hd x (le_of_eq hx.2.symm)).continuousAt.continuousWithinAt
    obtain ⟨C4, hC4⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨C4, fun x hx => ?_⟩
    classical
    have h3 := periodic_int (F := fun x => if x ∈ ZZ then (0 : ℂ) else v x ^ 2 * Q x) (fun y => by
      have h1 : y + 1 ∈ ZZ ↔ y ∈ ZZ := by simpa using add_int_mem (x := y) 1
      by_cases hy : y ∈ ZZ
      · simp [h1, hy]
      · simp only [h1, hy, ite_false]; rw [hvp, hQp y hy]) x (-⌊x.re⌋)
    have hxZ := hZ x hx.ge
    have hxZ' : x + ((-⌊x.re⌋ : ℤ) : ℂ) ∉ ZZ := fun h => hxZ ((add_int_mem _).1 h)
    simp only [hxZ, hxZ', ite_false] at h3
    rw [← h3]
    have h4 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).re = Int.fract x.re := by
      rw [Complex.add_re, Complex.intCast_re, Int.cast_neg]; exact (sub_eq_add_neg _ _).symm
    have h5 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).im = x.im := by simp
    refine hC4 _ ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_), by show |_| = Y; rw [h5]; exact hx⟩
    rw [h4, h5, hx, abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one x.re]
  have hC40 : 0 ≤ C4 := (norm_nonneg _).trans (hC4 ((Y : ℂ) * I) (by simp [abs_of_nonneg hY0]))
  refine ⟨‖v x₁‖ + 1 + (C4 + ‖σ‖) / a, fun x => ?_⟩
  obtain ⟨w, hw, hmax⟩ := strip_max hv.continuous.norm (fun x => by rw [hvp]) (abs_nonneg x.im)
  have h1 := hmax x le_rfl
  have hxi := Complex.abs_im_le_norm x
  have h0 := norm_nonneg x
  have hq : 0 ≤ (C4 + ‖σ‖) / a := by positivity
  have hv1 := norm_nonneg (v x₁)
  have hgoal : ‖v x₁‖ + 1 + (C4 + ‖σ‖) / a * (1 + ‖x‖) ≤ (‖v x₁‖ + 1 + (C4 + ‖σ‖) / a) * (1 + ‖x‖) := by nlinarith
  refine le_trans ?_ hgoal
  have hq2 : 0 ≤ (C4 + ‖σ‖) / a * (1 + ‖x‖) := by positivity
  rcases le_total |w.im| Y with hwY | hwY
  · have := hV₀ w hwY; linarith
  rcases le_total ‖v w‖ 1 with hV1 | hV1
  · linarith
  -- a vertical segment
  set u : ℂ := (w.re : ℂ) + (Y / |w.im| * w.im : ℝ) * I
  have hwp : 0 < |w.im| := by linarith
  have hsegm : ∀ z ∈ segment ℝ u w, Y ≤ |z.im| ∧ |z.im| ≤ |w.im| := by
    rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
    have h2 : (α • u + β • w).im = (α * (Y / |w.im|) + β) * w.im := by simp [u]; ring
    have h3 : 0 ≤ α * (Y / |w.im|) + β := by positivity
    rw [h2, abs_mul, abs_of_nonneg h3]
    have h4 : (α * (Y / |w.im|) + β) * |w.im| = α * Y + β * |w.im| := by field_simp
    rw [h4]
    constructor <;> nlinarith
  have hmv := (convex_segment u w).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => v x ^ 2 * Q x) (C := ‖v w‖ * ‖σ‖)
    (fun z hz => (hd z (hsegm z hz).1).hasDerivWithinAt) (fun z hz => by
      rw [norm_mul]; gcongr; exact hmax z ((hsegm z hz).2.trans hw)) (left_mem_segment ℝ u w) (right_mem_segment ℝ u w)
  have hu : |u.im| = Y := by
    simp only [u]
    simp [abs_mul, abs_div, abs_of_nonneg hY0]
    field_simp
  have hwu : ‖w - u‖ ≤ ‖x‖ := by
    have h2 : w - u = ((1 - Y / |w.im|) * w.im : ℝ) * I := Complex.ext (by simp [u]) (by simp [u]; ring)
    rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by
      rw [sub_nonneg, div_le_one hwp]; exact hwY)]
    have h3 : (1 - Y / |w.im|) * |w.im| = |w.im| - Y := by field_simp
    rw [h3]; linarith
  have h2 : a * ‖v w‖ ^ 2 ≤ C4 * ‖v w‖ + ‖v w‖ * ‖σ‖ * ‖x‖ := by
    have h3 := hC4 u hu
    have h4 := norm_sub_norm_le (v w ^ 2 * Q w) (v u ^ 2 * Q u)
    have h5 : ‖v w‖ * ‖σ‖ * ‖w - u‖ ≤ ‖v w‖ * ‖σ‖ * ‖x‖ := by gcongr
    have h6 : a * ‖v w‖ ^ 2 ≤ ‖v w ^ 2 * Q w‖ := by
      rw [norm_mul, norm_pow, mul_comm]; gcongr; exact hlow w hwY
    have h7 : C4 ≤ C4 * ‖v w‖ := le_mul_of_one_le_right hC40 hV1
    linarith
  have h3 : a * ‖v w‖ ≤ C4 + ‖σ‖ * ‖x‖ := by
    have hp : 0 < ‖v w‖ := by linarith
    refine le_of_mul_le_mul_left ?_ hp
    linarith [show ‖v w‖ * (a * ‖v w‖) = a * ‖v w‖ ^ 2 by ring, show ‖v w‖ * (C4 + ‖σ‖ * ‖x‖) = C4 * ‖v w‖ + ‖v w‖ * ‖σ‖ * ‖x‖ by ring]
  have h4 : ‖v w‖ ≤ (C4 + ‖σ‖ * ‖x‖) / a := by rw [le_div_iff₀ ha]; linarith
  have h5 : (C4 + ‖σ‖ * ‖x‖) / a ≤ (C4 + ‖σ‖) / a * (1 + ‖x‖) := by
    rw [div_mul_eq_mul_div]; gcongr; nlinarith [norm_nonneg σ]
  linarith

end intcase

section intcase2
open MeasureTheory

/-- two entire functions with the same square and the same derivative `≠ 0` at `0` are equal -/
lemma eq_of_sq {v g : ℂ → ℂ} (hv : Differentiable ℂ v) (hg : Differentiable ℂ g) (h : ∀ x ∉ ZZ, v x ^ 2 = g x ^ 2)
    (hv1 : deriv v 0 = 1) (hg1 : deriv g 0 = 1) : v = g := by
  have hd : Dense ZZᶜ := countable_ZZ.dense_compl ℝ
  have h1 : (fun x => v x ^ 2) = fun x => g x ^ 2 :=
    Continuous.ext_on hd (hv.continuous.pow 2) (hg.continuous.pow 2) fun x hx => h x hx
  have h2 : ∀ x, (v x - g x) * (v x + g x) = 0 := fun x => by have := congrFun h1 x; linear_combination this
  have ha : AnalyticAt ℂ (fun x => v x - g x) 0 := (hv.sub hg).analyticAt 0
  have hb : AnalyticAt ℂ (fun x => v x + g x) 0 := (hv.add hg).analyticAt 0
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · have h4 := AnalyticOnNhd.eq_of_eventuallyEq (f := v) (g := g) (z₀ := 0) (fun x _ => hv.analyticAt x) (fun x _ => hg.analyticAt x)
      (h3.mono fun x hx => sub_eq_zero.1 hx)
    exact h4
  · exfalso
    have h4 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), v x + g x = 0 := h3.mono fun x hx => (mul_eq_zero.1 (h2 x)).resolve_left hx
    have h5 : ∀ᶠ x in 𝓝 (0 : ℂ), v x + g x = 0 := hb.frequently_zero_iff_eventually_zero.1 h4.frequently
    have h6 : deriv (fun x => v x + g x) 0 = 0 := by
      have : (fun x => v x + g x) =ᶠ[𝓝 0] fun _ => 0 := h5
      rw [this.deriv_eq]; simp
    have h7 : deriv (fun x => v x + g x) 0 = deriv v 0 + deriv g 0 := ((hv 0).hasDerivAt.add (hg 0).hasDerivAt).deriv
    rw [h7, hv1, hg1] at h6; norm_num at h6

/-- the displacement is not `± sin(π x) / π` -/
lemma no_sine {v : ℂ → ℂ} (hv : Differentiable ℂ v) (hv1 : ∀ x ∈ ZZ, deriv v x = 1) {A₁ : ℂ} (hA1' : A₁ = -(4 * π ^ 2))
    (key : ∀ x ∉ ZZ, v x ^ 2 * (A₁ * WW x) = (WW x - 1) ^ 2) : False := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h0Z : (0 : ℂ) ∈ ZZ := ⟨0, by simp⟩
  have h1Z : (1 : ℂ) ∈ ZZ := ⟨1, by simp⟩
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  set E : ℂ → ℂ := fun x => Complex.exp (π * I * x)
  have hE : ∀ x, HasDerivAt E (π * I * E x) x := fun x => by
    have h := (((hasDerivAt_id' x).const_mul (π * I : ℂ))).cexp
    exact h.congr_deriv (by simp only [E]; ring)
  have hEne : ∀ x, E x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hEW : ∀ x, WW x = E x ^ 2 := fun x => by simp only [E]; rw [WW, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set g : ℂ → ℂ := fun x => (E x - (E x)⁻¹) / (2 * π * I)
  have hgd : ∀ x, HasDerivAt g ((E x + (E x)⁻¹) / 2) x := fun x => by
    have hW := hEne x
    refine (((hE x).fun_sub ((hE x).fun_inv hW)).div_const (2 * π * I)).congr_deriv ?_
    field_simp; ring
  have hE0 : E 0 = 1 := by simp [E]
  have hvg : v = g := eq_of_sq hv (fun x => (hgd x).differentiableAt) (fun x hx => by
    have h2 := key x hx
    have hW := hEne x
    rw [hA1', hEW] at h2
    have h3 : (4 * π ^ 2 * E x ^ 2 : ℂ) ≠ 0 := by simp [hpi, hW]
    refine mul_left_cancel₀ h3 ?_
    have : (4 * π ^ 2 * E x ^ 2) * g x ^ 2 = -(E x ^ 2 - 1) ^ 2 := by
      simp only [g]; rw [div_pow, mul_pow, mul_pow, hI2]; field_simp; ring
    rw [this, ← h2]; ring) (hv1 0 h0Z) (by rw [(hgd 0).deriv, hE0]; norm_num)
  have h2 := hv1 1 h1Z
  have hE1 : E 1 = -1 := by simp only [E]; rw [mul_one]; exact Complex.exp_pi_mul_I
  rw [hvg, (hgd 1).deriv, hE1] at h2
  norm_num at h2

/-- the classification (A.24), (A.25) of the displacement -/
lemma classify {v Q : ℂ → ℂ} (hv : Differentiable ℂ v) (hv1 : ∀ x ∈ ZZ, deriv v x = 1) {A₀ A₁ A₂ : ℂ} (hA : A₀ + A₁ + A₂ = -(4 * π ^ 2))
    (hQ : ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 = A₀ + A₁ * WW x + A₂ * WW x ^ 2) (h1 : ∀ x ∉ ZZ, v x ^ 2 * Q x = 1) (h0 : A₀ = 0 ∨ A₂ = 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x, 1 - deriv v x = κ * v x := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [hpi]
  have hAne : A₀ + A₁ + A₂ ≠ 0 := by rw [hA]; simp [hpi]
  have key : ∀ x ∉ ZZ, v x ^ 2 * (A₀ + A₁ * WW x + A₂ * WW x ^ 2) = (WW x - 1) ^ 2 := fun x hx => by
    rw [← hQ x hx, ← mul_assoc, h1 x hx, one_mul]
  have hroot : ∀ W : ℂ, W ≠ 0 → A₀ + A₁ * W + A₂ * W ^ 2 ≠ 0 := fun W hW h => by
    obtain ⟨x, rfl⟩ := WW_surj hW
    by_cases hx : x ∈ ZZ
    · rw [WW_eq_one'.2 hx] at h; exact hAne (by linear_combination h)
    · have h2 := key x hx
      rw [h, mul_zero] at h2
      exact hx (WW_eq_one'.1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2.symm)))
  have h0Z : (0 : ℂ) ∈ ZZ := ⟨0, by simp⟩
  have h1Z : (1 : ℂ) ∈ ZZ := ⟨1, by simp⟩
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  by_cases hA1 : A₁ = 0
  · subst hA1
    rcases h0 with h0 | h0
    · -- `v = (1 - 1/W) / (2 π i)`
      subst h0
      have hA2 : A₂ = -(4 * π ^ 2) := by linear_combination hA
      set g : ℂ → ℂ := fun x => (1 - (WW x)⁻¹) / (2 * π * I)
      have hgd : ∀ x, HasDerivAt g ((WW x)⁻¹) x := fun x => by
        have hW := WW_ne x
        refine ((((hasDerivAt_WW x).fun_inv hW).const_sub 1).div_const (2 * π * I)).congr_deriv ?_
        field_simp
      have hvg : v = g := eq_of_sq hv (fun x => (hgd x).differentiableAt) (fun x hx => by
        have h2 := key x hx
        have hW := WW_ne x
        rw [hA2] at h2
        have h3 : (4 * π ^ 2 * WW x ^ 2 : ℂ) ≠ 0 := by simp [hpi, hW]
        refine mul_left_cancel₀ h3 ?_
        have : (4 * π ^ 2 * WW x ^ 2) * g x ^ 2 = -(WW x - 1) ^ 2 := by
          simp only [g]; rw [div_pow, mul_pow, mul_pow, hI2]; field_simp; ring
        rw [this, ← h2]; ring) (hv1 0 h0Z) (by rw [(hgd 0).deriv, WW_zero, inv_one])
      refine ⟨2 * π * I, h2pi, fun x => ?_⟩
      rw [hvg, (hgd x).deriv]; simp only [g]; field_simp
    · -- `v = (W - 1) / (2 π i)`
      subst h0
      have hA0 : A₀ = -(4 * π ^ 2) := by linear_combination hA
      set g : ℂ → ℂ := fun x => (WW x - 1) / (2 * π * I)
      have hgd : ∀ x, HasDerivAt g (WW x) x := fun x => by
        refine (((hasDerivAt_WW x).sub_const 1).div_const (2 * π * I)).congr_deriv ?_
        field_simp
      have hvg : v = g := eq_of_sq hv (fun x => (hgd x).differentiableAt) (fun x hx => by
        have h2 := key x hx
        rw [hA0] at h2
        have h3 : (4 * π ^ 2 : ℂ) ≠ 0 := by simp [hpi]
        refine mul_left_cancel₀ h3 ?_
        have : (4 * π ^ 2 : ℂ) * g x ^ 2 = -(WW x - 1) ^ 2 := by
          simp only [g]; rw [div_pow, mul_pow, mul_pow, hI2]; field_simp; ring
        rw [this, ← h2]; ring) (hv1 0 h0Z) (by rw [(hgd 0).deriv, WW_zero])
      refine ⟨-(2 * π * I), neg_ne_zero.2 h2pi, fun x => ?_⟩
      rw [hvg, (hgd x).deriv]; simp only [g]; field_simp; ring
  · exfalso
    rcases h0 with h0 | h0
    · subst h0
      by_cases hA2 : A₂ = 0
      · subst hA2
        exact no_sine (A₁ := A₁) hv hv1 (by linear_combination hA) fun x hx => by have := key x hx; linear_combination this
      · refine hroot (-A₁ / A₂) (div_ne_zero (neg_ne_zero.2 hA1) hA2) ?_
        field_simp; ring
    · subst h0
      by_cases hA0 : A₀ = 0
      · subst hA0
        exact no_sine (A₁ := A₁) hv hv1 (by linear_combination hA) fun x hx => by have := key x hx; linear_combination this
      · refine hroot (-A₀ / A₁) (div_ne_zero (neg_ne_zero.2 hA0) hA1) ?_
        field_simp; ring

end intcase2

section intcase3
open MeasureTheory

lemma cnt_ZZ {r : ℝ} (hr : 0 ≤ r) : (cnt ZZ r : ℝ) ≤ 4 * r + 7 := by
  set N : ℕ := ⌊2 * r + 3⌋₊
  have hN : (N : ℝ) ≤ 2 * r + 3 := Nat.floor_le (by positivity)
  have hsub : ZZ ∩ closedBall 0 (2 * r + 3) ⊆ ((Finset.Icc (-(N : ℤ)) N).image (fun n : ℤ => (n : ℂ)) : Finset ℂ) := by
    rintro x ⟨⟨n, rfl⟩, hx⟩
    rw [mem_closedBall_zero_iff, Complex.norm_intCast] at hx
    rw [Finset.coe_image]
    refine ⟨n, ?_, rfl⟩
    have h1 : n.natAbs ≤ N := Nat.le_floor (by rw [Nat.cast_natAbs]; push_cast; exact hx)
    rw [Finset.coe_Icc]; constructor <;> omega
  have h1 : cnt ZZ r ≤ 2 * N + 1 := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]; omega
  have h2 : (cnt ZZ r : ℝ) ≤ 2 * N + 1 := by exact_mod_cast h1
  linarith

variable {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {S : Set ℂ}
  {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- **The marks are the integers.** -/
theorem Disp.eq_ZZ (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : S = ZZ := by
  have hη := H.partC.infinite (D.infinite H)
  have hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb => by
    rw [← H.partC.onto a ha]; exact ⟨b, hb, by simp only [hη a ha, one_mul]⟩
  have hneg : ∀ a ∈ S, -a ∈ S := fun a ha => by
    have h1 : (0 : ℂ) ∈ (fun x => a + η a * x) '' S := by rw [H.partC.onto a ha]; exact H.partC.zero
    obtain ⟨x, hx, h2⟩ := h1
    simp only [hη a ha, one_mul] at h2
    rwa [← eq_neg_of_add_eq_zero_right h2]
  have hint : ∀ n : ℤ, ∀ a ∈ S, (n : ℂ) * a ∈ S := by
    have hnat : ∀ n : ℕ, ∀ a ∈ S, (n : ℂ) * a ∈ S := fun n a ha => by
      induction n with
      | zero => simpa using H.partC.zero
      | succ n ih => have := hadd _ ih _ ha; push_cast; rwa [add_mul, one_mul]
    intro n a ha
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact_mod_cast hnat m a ha
    · have := hneg _ (hnat m a ha); push_cast; rwa [neg_mul]
  have hper : ∀ a ∈ S, ∀ x, v (x + a) = v x := fun a ha x => by
    have := D.equivariant H ha x
    rwa [hη a ha, one_mul, one_mul, add_comm] at this
  have hreal : ∀ a ∈ S, a.im = 0 := by
    intro a ha
    by_contra him
    obtain ⟨x₀, -, hx₀⟩ := strip_max D.dv.continuous.norm (fun x => by rw [hper 1 H.partC.one]) (abs_nonneg a.im)
    refine D.not_affine H (C := ‖v x₀‖) fun x => ?_
    have h1 : v (x + ((-⌊x.im / a.im⌋ : ℤ) : ℂ) * a) = v x := hper _ (hint _ a ha) x
    rw [← h1]
    have h2 : |(x + ((-⌊x.im / a.im⌋ : ℤ) : ℂ) * a).im| ≤ |a.im| := by
      have h3 : (x + ((-⌊x.im / a.im⌋ : ℤ) : ℂ) * a).im = Int.fract (x.im / a.im) * a.im := by
        rw [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Int.fract, sub_mul, div_mul_cancel₀ _ him]
        push_cast; ring
      rw [h3, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
    refine (hx₀ _ h2).trans ?_
    have := norm_nonneg (v x₀); have := norm_nonneg x
    nlinarith
  ext a
  constructor
  · intro ha
    have h1 : a + ((-⌊a.re⌋ : ℤ) : ℂ) * 1 ∈ S := hadd _ ha _ (hint _ 1 H.partC.one)
    have h2 : a + ((-⌊a.re⌋ : ℤ) : ℂ) * 1 = ((Int.fract a.re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [mul_one, Complex.add_re, Complex.intCast_re, Int.cast_neg, Complex.ofReal_re]; exact (sub_eq_add_neg _ _).symm
      · simp [hreal a ha]
    by_contra hne
    have h3 : a + ((-⌊a.re⌋ : ℤ) : ℂ) * 1 ≠ 0 := fun h => hne ⟨⌊a.re⌋, by push_cast at h; linear_combination -h⟩
    have h4 := H.partC.sep _ h1 0 H.partC.zero h3
    rw [sub_zero, h2, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)] at h4
    linarith [Int.fract_lt_one a.re]
  · rintro ⟨n, rfl⟩
    simpa using hint n 1 H.partC.one

/-- the integral over a ball of the reflected function -/
lemma ball_neg {E : ℂ → ℝ} {r : ℝ} (h : IntegrableOn E (ball 0 r)) :
    IntegrableOn (fun x => E (-x)) (ball 0 r) ∧ ∫ x in ball 0 r, E (-x) = ∫ x in ball 0 r, E x := by
  have hpre : (fun x : ℂ => -x) ⁻¹' ball 0 r = ball 0 r := by ext x; simp
  have hm : MeasurePreserving (fun x : ℂ => -x) volume volume := Measure.measurePreserving_neg volume
  have he : MeasurableEmbedding (fun x : ℂ => -x) := (MeasurableEquiv.neg ℂ).measurableEmbedding
  have h1 := (hm.integrableOn_comp_preimage he (f := E) (s := ball 0 r)).2 h
  have h2 := hm.setIntegral_preimage_emb he E (ball 0 r)
  rw [hpre] at h1 h2
  exact ⟨h1, h2⟩

/-- **(A.23) to (A.25)**: the marks are the integers, `v² Q_* = 1`, and `1 - v' = κ v` with a constant `κ ≠ 0`. -/
theorem Disp.final (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) :
    S = ZZ ∧ (∀ x ∉ ZZ, v x ^ 2 * Q x = 1) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x, 1 - deriv v x = κ * v x := by
  have hSZ := D.eq_ZZ H
  subst hSZ
  have hη : η 1 = 1 := H.partC.infinite (D.infinite H) 1 H.partC.one
  have hvp : ∀ x, v (x + 1) = v x := fun x => by
    have := D.equivariant H H.partC.one x
    rwa [hη, one_mul, one_mul, add_comm] at this
  have hQp : ∀ x ∉ ZZ, Q (x + 1) = Q x := fun x hx => by
    have := D.invariant H H.partC.one hx
    rwa [hη, one_mul, one_pow, mul_one, add_comm] at this
  have hQd := D.nrm.diff
  obtain ⟨K, hK, hgr⟩ := D.nrm.growth
  obtain ⟨h, hh, hhQ, hh0, -⟩ := D.pole
  obtain ⟨A₀, A₁, A₂, hA, hQ⟩ := Q_form hQd hQp hK (fun x hx => by
    have := hgr x (im_ne_ZZ fun h => by rw [h, abs_zero] at hx; linarith) 1 one_pos le_rfl (by
      rintro s ⟨n, rfl⟩
      refine hx.trans ?_
      have := Complex.abs_im_le_norm (x - (n : ℂ))
      simpa using this)
    simpa using this) hh hhQ hh0
  have hAne : A₀ + A₁ + A₂ ≠ 0 := by rw [hA]; simp [Real.pi_ne_zero]
  obtain ⟨s, hs, hsS⟩ := D.exists_S0 H
  obtain ⟨θ, hθ, hare⟩ := D.area H
  have hdens : Dense ZZᶜ := countable_ZZ.dense_compl ℝ
  have hsp : ∀ x, s (x + 1) = s x := by
    have : (fun x => s (x + 1)) = s := Continuous.ext_on hdens (hs.continuous.comp (by fun_prop)) hs.continuous fun x hx => by
      have hx1 : x + 1 ∉ ZZ := fun h => hx ((add_int_mem 1).1 (by simpa using h))
      have := SS_equivariant (a := 1) (e := 1) isClosed_ZZ D.dv hQd one_ne_zero (fun x => by rw [one_mul, one_mul, add_comm]; exact hvp x)
        (fun x hx => ⟨by rw [one_mul, add_comm]; exact fun h => hx ((add_int_mem 1).1 (by simpa using h)), by rw [one_mul, one_pow, mul_one, add_comm]; exact hQp x hx⟩) hx
      show s (x + 1) = s x
      rw [hsS _ hx1, hsS _ hx, ← this, one_mul, one_pow, mul_one, add_comm]
    exact congrFun this
  have hint : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s x) (Q x) ≤ (4 * r + 7) * (2 * π) := fun r hr =>
    ⟨(hare s hs hsS r hr).1, (hare s hs hsS r hr).2.trans (by gcongr; exact cnt_ZZ hr)⟩
  obtain ⟨⟨y₁, M₁, hb₁⟩, hz₁, hl₁⟩ := upper_concl hs hsp hQp hAne hQ hθ hint
  -- the lower end
  have hnZ : ∀ x : ℂ, -x ∈ ZZ ↔ x ∈ ZZ := fun x => ⟨by
    rintro ⟨n, hn⟩; exact ⟨-n, by have hn : (n : ℂ) = -x := hn; push_cast; rw [hn, neg_neg]⟩, by
    rintro ⟨n, hn⟩; exact ⟨-n, by have hn : (n : ℂ) = x := hn; push_cast; rw [hn]⟩⟩
  have hint' : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s (-x)) (Q (-x))) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s (-x)) (Q (-x)) ≤ (4 * r + 7) * (2 * π) := fun r hr => by
    obtain ⟨h1, h2⟩ := hint r hr
    obtain ⟨h3, h4⟩ := ball_neg h1
    exact ⟨h3, h4.trans_le h2⟩
  obtain ⟨⟨y₂, M₂, hb₂⟩, hz₂, hl₂⟩ := upper_concl (s := fun x => s (-x)) (Q := fun x => Q (-x)) (A₀ := A₂) (A₁ := A₁) (A₂ := A₀)
    (hs.comp differentiable_neg) (fun x => by
      show s (-(x + 1)) = s (-x)
      rw [← hsp (-(x + 1))]; congr 1; ring)
    (fun x hx => by
      show Q (-(x + 1)) = Q (-x)
      have h1 : -(x + 1) ∉ ZZ := fun h => hx ((add_int_mem 1).1 (by simpa using (hnZ (x + 1)).1 h))
      rw [← hQp _ h1]; congr 1; ring)
    (by rw [show A₂ + A₁ + A₀ = A₀ + A₁ + A₂ by ring]; exact hAne) (fun x hx => by
      show Q (-x) * _ = _
      have h1 := hQ (-x) (fun h => hx ((hnZ x).1 h))
      have hW := WW_ne x
      have h2 : WW (-x) = (WW x)⁻¹ := by rw [WW, WW, ← Complex.exp_neg]; congr 1; ring
      rw [h2] at h1
      field_simp at h1
      linear_combination h1) hθ hint'
  -- `s` is constant
  have hsc : ∀ x, s x = s 0 := by
    obtain ⟨x₀, -, h0⟩ := strip_max hs.continuous.norm (fun x => by rw [hsp]) (le_max_right (max y₁ y₂) 0)
    refine fun x => hs.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨max (max M₁ M₂) ‖s x₀‖, ?_⟩) x 0
    rintro _ ⟨x, rfl⟩
    rcases le_total |x.im| (max (max y₁ y₂) 0) with h1 | h1
    · exact (h0 x h1).trans (le_max_right _ _)
    · rcases le_total 0 x.im with h2 | h2
      · rw [abs_of_nonneg h2] at h1
        exact (hb₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans h1)).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [abs_of_nonpos h2] at h1
        have := hb₂ (-x) (by rw [neg_im]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans h1)
        simp only [neg_neg] at this
        exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h0 : A₀ = 0 ∨ A₂ = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨u₁, a₁, ha₁, hq₁⟩ := hl₁ hne.1
    obtain ⟨u₂, a₂, ha₂, hq₂⟩ := hl₂ hne.2
    obtain ⟨C, hC⟩ := vert_growth (σ := s 0) (a := min a₁ a₂) (Y := max (max u₁ u₂) 1) D.dv hvp hQd hQp
      (fun x hx => by rw [← hsS x hx, hsc x]) (lt_min ha₁ ha₂) (le_max_right _ _) fun x hx => by
        rcases le_total 0 x.im with h2 | h2
        · rw [abs_of_nonneg h2] at hx
          exact (min_le_left _ _).trans (hq₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans hx))
        · rw [abs_of_nonpos h2] at hx
          have := hq₂ (-x) (by rw [neg_im]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans hx)
          simp only [neg_neg] at this
          exact (min_le_right _ _).trans this
    exact D.not_affine H hC
  have hσ : s 0 = 0 := by
    rcases h0 with h0 | h0
    · exact hz₁ h0 _ hsc
    · exact hz₂ h0 _ fun x => hsc (-x)
  have h1 := D.sq_eq_one H fun x hx => by rw [← hsS x hx, hsc x, hσ]
  exact ⟨rfl, h1, classify D.dv D.one hA hQ h1 h0⟩

end intcase3


end GeneralMultibrot.UnboundedA2
