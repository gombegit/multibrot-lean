/-
Private GeneralMultibrot research development.
General-degree port of Kaarel Kurik MLC/Cusps.lean Prop 3.4,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
Actual multiplier is the product of d z^(d-1) factors, and
return maps are actual degree-d iterates in cusp charts.
License retained in ported/LICENSE-Kurik-Apache-2.0.
-/
module
public import GeneralMultibrot.UnboundedCuspBoundedTransport

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable [Deg : CuspDegree]
variable {c : ℂ} {n : ℕ} {b : ℕ→ℂ}
/-! ## 13. Proposition 3.4 -/

lemma hasDerivAt_iterate_cycle (hC : Cycle c n b) (i l : ℕ) :
    HasDerivAt (P c)^[l] (∏ j ∈ Finset.range l, factor Deg.d (b (i + j))) (b i) ∧
      (P c)^[l] (b i) = b (i + l) := by
  induction l with
  | zero => simpa using hasDerivAt_id (b i)
  | succ l ih =>
    have h1 : HasDerivAt (P c) (factor Deg.d (b (i+l))) ((P c)^[l] (b i)) := by
      rw [ih.2]; exact hasDerivAt_criticalIter Deg.d c (b (i+l))
    constructor
    · rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
      exact h1.comp _ ih.1
    · rw [Function.iterate_succ_apply', ih.2, ← add_assoc, hC.step]; rfl

lemma mult_ne (hb : ∀ i, b i ≠ 0) : mult n b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => factor_ne_zero Deg.hd (hb i)

lemma prod_period (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (i : ℕ) : ∏ j ∈ Finset.range n, factor Deg.d (b (i + j)) = mult n b := by
  induction i with
  | zero => simp [mult]
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.prod_range_succ (fun m => factor Deg.d (b (i + m))) n
    have h2 := Finset.prod_range_succ' (fun m => factor Deg.d (b (i + m))) n
    rw [h1, hC.per i, add_zero] at h2
    have h3 := mul_right_cancel₀ (factor_ne_zero Deg.hd (hb i)) h2
    rw [h3]
    exact Finset.prod_congr rfl fun m _ => by congr 2; omega

/-- **Proposition 3.4, quantitative form**: for every `h < 1` and `ε > 0` there is `δ > 0`, independent of the period
and of `#E`, such that if `∑ κ_i ≤ δ` and `|log |μ|| ≤ δ` then `∑ κ^*_i ≤ ε` and all `P^l`, `1 ≤ l ≤ n`, are
`ε`-close to rotations in the cusp charts, on `|t| < h`. -/
theorem prop_3_4_quant (hU : Uniformization) {h ε : ℝ} (hh0 : 0 < h) (hh : h < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (E V : Set ℂ) (pr : ℂ → ℂ → ℂ),
      Cycle c n b → (∀ i, b i ≠ 0) → Added c b E V → (∀ i, CuspChart E (b i) (pr (b i))) →
      ∑ i ∈ Finset.range n, cost E (E ∪ V) (b i) ≤ δ → |Real.log ‖mult n b‖| ≤ δ →
      ∑ i ∈ Finset.range n, cost E (pre c (E ∪ V)) (b i) ≤ ε ∧
      ∀ i l, 1 ≤ l → l ≤ n → ∃ (Φ : ℂ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧ DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧
        MapsTo Φ (ball 0 h) (ball 0 1) ∧
        (∀ t ∈ ball (0 : ℂ) h, (P c)^[l] (pr (b i) t) = pr (b (i + l)) (Φ t)) ∧
        (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧ (l = n → ζ = mult n b / ‖mult n b‖) := by
  set h₁ := (1 + h) / 2 with hh₁
  set ρ := (3 + h) / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have h1ρ : h₁ < ρ := by rw [hh₁, hρ]; linarith
  have h₁0 : 0 < h₁ := by positivity
  have hA0 := A₁_nonneg hρ0
  -- the choice of `δ`
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A₁ ρ * (3 * δ) ≤ 1 / 8 ∧ h₁ * Real.exp ((2 + 2 * A₁ ρ) * (3 * δ)) ≤ ρ ∧
      (1 + A₁ ρ) * (3 * δ) ≤ 1 ∧ 2 * ((1 + A₁ ρ) * (3 * δ)) * (1 + 4 / (1 - h)) ≤ ε ∧ 2 * δ ≤ ε := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have c1 : ContinuousAt (fun δ => A₁ ρ * (3 * δ)) 0 := by fun_prop
    have c2 : ContinuousAt (fun δ => h₁ * Real.exp ((2 + 2 * A₁ ρ) * (3 * δ))) 0 := by fun_prop
    have c3 : ContinuousAt (fun δ => (1 + A₁ ρ) * (3 * δ)) 0 := by fun_prop
    have c4 : ContinuousAt (fun δ => 2 * ((1 + A₁ ρ) * (3 * δ)) * (1 + 4 / (1 - h))) 0 := by fun_prop
    have c5 : ContinuousAt (fun δ : ℝ => 2 * δ) 0 := by fun_prop
    filter_upwards [c1.eventually_lt continuousAt_const (by simp : A₁ ρ * (3 * 0) < 1 / 8),
      c2.eventually_lt continuousAt_const (by simpa using h1ρ : h₁ * Real.exp ((2 + 2 * A₁ ρ) * (3 * 0)) < ρ),
      c3.eventually_lt continuousAt_const (by simp : (1 + A₁ ρ) * (3 * 0) < 1),
      c4.eventually_lt continuousAt_const (by simpa using hε : 2 * ((1 + A₁ ρ) * (3 * 0)) * (1 + 4 / (1 - h)) < ε),
      c5.eventually_lt continuousAt_const (by simpa using hε : (2 : ℝ) * 0 < ε)] with δ a b c d e
    exact ⟨a.le, b.le, c.le, d.le, e.le⟩
  obtain ⟨δ, ⟨d1, d2, d3, d4, d5⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  refine ⟨δ, hδ, fun c n b E V pr hC hb hAd hpr hκ hμ => ?_⟩
  obtain ⟨-, -, -, hsum⟩ := lemma_2_4_a hU hC hb hAd
  have hμ' := abs_le.1 hμ
  have hκs : ∑ i ∈ Finset.range n, cost E (pre c (E ∪ V)) (b i) ≤ 2 * δ := by linarith
  refine ⟨hκs.trans d5, fun i l hl1 hl => ?_⟩
  obtain ⟨s1, s2, s0⟩ := partial_sums hU hC hAd (S := 3 * δ) (by rw [Finset.sum_add_distrib]; linarith) i
  have hpos : ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)) := fun j =>
    add_nonneg (s0 _).1 (s0 _).2
  have hone : ∀ m < l, cost E (pre c (E ∪ V)) (b (i + m)) + cost E (E ∪ V) (b (i + m + 1)) ≤ 3 * δ := fun m hm =>
    (Finset.single_le_sum (f := fun j => cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)))
      (fun j _ => hpos j) (Finset.self_mem_range_succ m)).trans (s1 _ (by omega))
  obtain ⟨ζ, Er, H⟩ := chain hU hC hb hAd hpr i hρ0 hρ1 (r := h₁) (by linarith) l
    (fun m hm => (mul_le_mul_of_nonneg_left (hone m hm) hA0).trans d1) (fun m hm => by
      have a1 := (abs_le.1 (s2 m (by omega))).2
      have a2 := s1 m (by omega)
      have a3 := hone m hm
      have a4 := (s0 (i + m + 1)).2
      have a5 : cost E (pre c (E ∪ V)) (b (i + m)) ≤ 3 * δ := by linarith
      refine le_trans ?_ d2
      gcongr
      have a6 := mul_le_mul_of_nonneg_left a2 hA0
      have a7 := mul_le_mul_of_nonneg_left a5 hA0
      linarith)
  set D := ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1)))
  set Φ : ℂ → ℂ := fun x => ζ * x * Complex.exp (Er x) with hΦ
  set η := (1 + A₁ ρ) * (3 * δ) with hη
  have hη0 : 0 < η := by positivity
  have hEr : ∀ x ∈ ball (0 : ℂ) h₁, ‖Er x‖ ≤ η := fun x hx => by
    have a1 := H.bound x hx
    have a2 := s2 l hl
    have a3 := mul_le_mul_of_nonneg_left (s1 l hl) hA0
    have a4 := norm_add_le (Er x - D) (D : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at a4
    rw [hη]; linarith
  have hclose : ∀ x ∈ ball (0 : ℂ) h₁, ‖Φ x - ζ * x‖ ≤ 2 * η := fun x hx => by
    have a1 : Φ x - ζ * x = ζ * x * (Complex.exp (Er x) - 1) := by rw [hΦ]; ring
    rw [a1, norm_mul, norm_mul, H.norm, one_mul]
    have a2 := Complex.norm_exp_sub_one_le ((hEr x hx).trans d3)
    have a3 := mem_ball_zero_iff.1 hx
    have a4 : ‖x‖ ≤ 1 := by linarith
    calc _ ≤ 1 * (2 * η) := mul_le_mul a4 (a2.trans (by linarith [hEr x hx])) (norm_nonneg _) one_pos.le
      _ = _ := one_mul _
  have hhh : h < h₁ := by rw [hh₁]; linarith
  have hsub : ball (0 : ℂ) h ⊆ ball 0 h₁ := ball_subset_ball hhh.le
  refine ⟨Φ, ζ, H.norm, H.diffΦ.mono hsub, H.inj.mono hsub, fun x hx => mem_ball_zero_iff.2 (H.lt x (hsub hx)),
    fun t ht => H.semi t (hsub ht), fun t ht => ?_, fun hln => ?_⟩
  · have hr0 : 0 < (1 - h) / 4 := by linarith
    have hcb : closedBall t ((1 - h) / 4) ⊆ ball (0 : ℂ) h₁ := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      have := mem_ball_zero_iff.1 ht
      have h3 := norm_sub_norm_le z t
      rw [mem_ball_zero_iff, hh₁]; linarith
    have hd : DifferentiableOn ℂ (fun x => Φ x - ζ * x) (ball 0 h₁) := H.diffΦ.sub (by fun_prop)
    have a1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      ((hd.mono hcb).diffContOnCl_ball subset_rfl) (fun z hz => hclose z (hcb (sphere_subset_closedBall hz)))
    have a2 : HasDerivAt (fun x => Φ x - ζ * x) (deriv Φ t - ζ) t := by
      have := (H.diffΦ.differentiableAt (isOpen_ball.mem_nhds (hsub ht))).hasDerivAt.sub
        ((hasDerivAt_id' t).const_mul ζ)
      rwa [mul_one] at this
    rw [a2.deriv] at a1
    have a3 := hclose t (hsub ht)
    calc _ ≤ 2 * η + 2 * η / ((1 - h) / 4) := add_le_add a3 a1
      _ = 2 * η * (1 + 4 / (1 - h)) := by field_simp
      _ ≤ ε := d4
  · subst hln
    have a1 := H.hasDerivAt h₁0
    have a2 := (hpr i).hasDerivAt
    have a3 := hasDerivAt_iterate_cycle hC i l
    have a4 : HasDerivAt (P c)^[l] (mult l b) (pr (b i) 0) := by
      rw [(hpr i).zero, ← prod_period hC hb i]; exact a3.1
    have a5 := a4.comp 0 a2
    have a6 : HasDerivAt (pr (b (i + l))) (deriv (pr (b i)) 0) (Φ 0) := by
      rw [hC.per]; simp only [hΦ, mul_zero, zero_mul]; exact a2
    have a7 := a6.comp 0 a1
    have a8 : pr (b (i + l)) ∘ Φ =ᶠ[𝓝 0] (P c)^[l] ∘ pr (b i) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) h₁0] with x hx using (H.semi x hx).symm
    have a9 := (a5.congr_of_eventuallyEq a8).unique a7
    rw [mul_comm] at a9
    have a10 := mul_left_cancel₀ (hpr i).deriv_ne a9
    have a11 : ((Real.exp D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos D).ne'
    rw [a10, norm_mul, H.norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_div_cancel_right₀ _ a11]

/-- **Proposition 3.4**, as in the paper, for sequences of cycles. -/
theorem prop_3_4 (hU : Uniformization) {c : ℕ → ℂ} {n : ℕ → ℕ} {b : ℕ → ℕ → ℂ} {E V : ℕ → Set ℂ} {pr : ℕ → ℂ → ℂ → ℂ}
    (hC : ∀ k, Cycle (c k) (n k) (b k)) (hb : ∀ k i, b k i ≠ 0) (hA : ∀ k, Added (c k) (b k) (E k) (V k))
    (hpr : ∀ k i, CuspChart (E k) (b k i) (pr k (b k i))) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hμ : Tendsto (fun k => mult (n k) (b k)) atTop (𝓝 ξ))
    (hκ : Tendsto (fun k => ∑ i ∈ Finset.range (n k), cost (E k) (E k ∪ V k) (b k i)) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i ∈ Finset.range (n k), cost (E k) (pre (c k) (E k ∪ V k)) (b k i)) atTop (𝓝 0) ∧
    ∀ h, 0 < h → h < 1 → ∀ ε > 0, ∀ᶠ k in atTop, ∀ i l, 1 ≤ l → l ≤ n k → ∃ (Φ : ℂ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧ MapsTo Φ (ball 0 h) (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) h, (P (c k))^[l] (pr k (b k i) t) = pr k (b k (i + l)) (Φ t)) ∧
      (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧
      (l = n k → ζ = mult (n k) (b k) / ‖mult (n k) (b k)‖) := by
  have hlog : Tendsto (fun k => |Real.log ‖mult (n k) (b k)‖|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => Real.log ‖mult (n k) (b k)‖) atTop (𝓝 (Real.log ‖ξ‖)) :=
      (Real.continuousAt_log (by rw [hξ]; norm_num)).tendsto.comp hμ.norm
    rw [hξ, Real.log_one] at h1
    simpa using h1.abs
  have key : ∀ δ > 0, ∀ᶠ k in atTop, ∑ i ∈ Finset.range (n k), cost (E k) (E k ∪ V k) (b k i) ≤ δ ∧
      |Real.log ‖mult (n k) (b k)‖| ≤ δ := fun δ hδ =>
    ((hκ.eventually_lt_const hδ).and (hlog.eventually_lt_const hδ)).mono fun k hk => ⟨hk.1.le, hk.2.le⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := prop_3_4_quant hU (h := 1 / 2) (by norm_num) (by norm_num) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key δ hδ)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := (H (c k) (n k) (b k) (E k) (V k) (pr k) (hC k) (hb k) (hA k) (hpr k) (hN k hk).1 (hN k hk).2).1
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (n k)) => (lemma_2_4_a hU (hC k) (hb k) (hA k)).1 i
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
  · intro h h0 h1 ε hε
    obtain ⟨δ, hδ, H⟩ := prop_3_4_quant hU h0 h1 hε
    filter_upwards [key δ hδ] with k hk
    exact (H (c k) (n k) (b k) (E k) (V k) (pr k) (hC k) (hb k) (hA k) (hpr k) hk.1 hk.2).2


end GeneralMultibrot.UnboundedCuspTheory
