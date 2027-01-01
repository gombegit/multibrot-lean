/-
Private GeneralMultibrot research development.
General-degree cusp transport Proposition 2.5. Adapted from
Kurik MLC/Cusps.lean Part J, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. Actual cusp map chain and sharp Koebe bounds are
proved in the imported modules.
-/
module
public import GeneralMultibrot.UnboundedCuspTransport
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
section PartJ

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E V : Set ℂ} {c e : ℂ} {n : ℕ} {b : ℕ → ℂ} {p : ℂ → ℂ}

/-! ## 12. Lemma 2.5 -/

/-- Koebe bounds for a chart near the cusp. -/
lemma CuspChart.near (h : CuspChart E e p) (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial) (he : e ∈ E)
    {x : ℂ} (hx : ‖x‖ ≤ u₀ / 2) : rad E e * ‖x‖ / 4 ≤ ‖p x - e‖ ∧ ‖p x - e‖ ≤ 4 * rad E e * ‖x‖ := by
  have hu := u₀_pos hU
  have hu1 := u₀_le hU
  have hinj := (h.lemma_2_1_b hU hE hE' he).1
  have hd : DifferentiableOn ℂ p (ball 0 u₀) := h.diff.mono (ball_subset_ball (by linarith))
  have hxu : x ∈ ball (0 : ℂ) u₀ := mem_ball_zero_iff.2 (by linarith)
  constructor
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hx0' := norm_pos_iff.2 hx0
    have hsub : ball (0 : ℂ) ‖x‖ ⊆ ball 0 u₀ := ball_subset_ball (by linarith)
    have h1 := quarter' hx0' (hd.mono hsub) (hinj.mono hsub)
    by_contra hcon
    push Not at hcon
    have h2 : p x ∈ ball (p 0) (‖x‖ * ‖deriv p 0‖ / 4) := by
      rw [mem_ball, dist_eq_norm, h.zero, ← h.rad_eq he, mul_comm]; exact hcon
    obtain ⟨y, hy, hyx⟩ := h1 h2
    have := hinj (hsub hy) hxu hyx
    rw [this] at hy; simp at hy
  · have hu0 : (u₀ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hm : MapsTo (fun z : ℂ => u₀ * z) (ball 0 1) (ball 0 u₀) := fun z hz => by
      have := mem_ball_zero_iff.1 hz
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]; nlinarith
    have hz : ‖x / u₀‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_le_iff₀ hu]; linarith
    have h1 := UnboundedKoebeGrowth.growth (f := fun z => p (u₀ * z)) (hd.comp (by fun_prop) hm)
      (fun a ha b hb hab => mul_left_cancel₀ hu0 (hinj (hm ha) (hm hb) hab)) (z := x / u₀) (by linarith)
    have h2 : HasDerivAt (fun z => p (u₀ * z)) (deriv p 0 * u₀) 0 := by
      refine HasDerivAt.comp (h₂ := p) 0 (by rw [mul_zero]; exact h.hasDerivAt) ?_
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (u₀ : ℂ)
    rw [h2.deriv, mul_zero, h.zero, mul_div_cancel₀ _ hu0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
      ← h.rad_eq he] at h1
    refine h1.trans ?_
    have h3 : u₀ * ‖x / (u₀ : ℂ)‖ = ‖x‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le]; field_simp
    rw [mul_assoc, h3, div_le_iff₀ (by nlinarith [norm_nonneg (x / (u₀ : ℂ))])]
    have h4 : 1 / 4 ≤ (1 - ‖x / (u₀ : ℂ)‖) ^ 2 := by nlinarith [norm_nonneg (x / (u₀ : ℂ))]
    have h5 := (h.rad_pos he).le
    nlinarith [mul_nonneg h5 (norm_nonneg x)]

lemma Steps.hasDerivAt {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l h D A ζ Er)
    (hh : 0 < h) : HasDerivAt (fun x => ζ * x * Complex.exp (Er x)) (ζ * Real.exp D) 0 := by
  have h1 := (H.diff.differentiableAt (ball_mem_nhds _ hh)).hasDerivAt
  have h2 := ((hasDerivAt_id' (0 : ℂ)).const_mul ζ).fun_mul h1.cexp
  refine h2.congr_deriv ?_
  rw [H.zero]; simp

lemma Steps.diffΦ {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l h D A ζ Er) :
    DifferentiableOn ℂ (fun x => ζ * x * Complex.exp (Er x)) (ball 0 h) :=
  (differentiableOn_id.const_mul ζ).mul H.diff.cexp

/-- The conclusion of Lemma 2.5 for a map `f` near `e₁` with values near `e₂`. -/
structure Compar (E : Set ℂ) (e₁ e₂ : ℂ) (p₂ : ℂ → ℂ) (ρ₀ C : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (ball e₁ (ρ₀ * spacing E e₁))
  inj : InjOn f (ball e₁ (ρ₀ * spacing E e₁))
  bound : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), C⁻¹ * (‖z - e₁‖ / spacing E e₁) ≤ ‖f z - e₂‖ / spacing E e₂ ∧
    ‖f z - e₂‖ / spacing E e₂ ≤ C * (‖z - e₁‖ / spacing E e₁)
  maps : MapsTo f (ball e₁ (ρ₀ * spacing E e₁)) (p₂ '' ball 0 u₀)
  maps' : MapsTo f (ball e₁ (ρ₀ * spacing E e₁)) (ball e₂ (spacing E e₂ / 3))

/-- A map which is `Φ` in the cusp charts, with `|x| / M ≤ |Φ x| ≤ M |x|`. -/
lemma compar_of_chart (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial) {e₁ e₂ : ℂ} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    {p₁ p₂ : ℂ → ℂ} (h₁ : CuspChart E e₁ p₁) (h₂ : CuspChart E e₂ p₂) {Φ f : ℂ → ℂ} {ρ₀ M : ℝ} (hM : 1 ≤ M)
    (hρ₀ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hρu : ρ₀ * M ≤ u₀ / 2) (hΦd : DifferentiableOn ℂ Φ (ball 0 ρ₀)) (hΦi : InjOn Φ (ball 0 ρ₀))
    (hΦ : ∀ x ∈ ball (0 : ℂ) ρ₀, ‖x‖ ≤ M * ‖Φ x‖ ∧ ‖Φ x‖ ≤ M * ‖x‖) (hf : ∀ x ∈ ball (0 : ℂ) ρ₀, f (p₁ x) = p₂ (Φ x)) :
    Compar E e₁ e₂ p₂ ρ₀ (16 * C₀ * M) f := by
  have hs1 := spacing_pos hE hE' e₁
  have hs2 := spacing_pos hE hE' e₂
  have hC := one_le_C₀ hU
  have hu := u₀_pos hU
  obtain ⟨φ, hφd, -, hφ0, hφ1, -, hφ2⟩ := h₁.exists_inverse he₁ hs1
  have hsub : ball e₁ (ρ₀ * spacing E e₁) ⊆ ball e₁ (spacing E e₁) := ball_subset_ball (by nlinarith)
  have hφm : MapsTo φ (ball e₁ (ρ₀ * spacing E e₁)) (ball 0 ρ₀) := fun z hz => by
    have h1 := hφ2 z (hsub hz)
    rw [mem_ball_zero_iff]
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ hs1, ← dist_eq_norm]; exact hz
  have hfeq : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), f z = p₂ (Φ (φ z)) := fun z hz => by
    rw [← hf _ (hφm hz), hφ1 z (hsub hz)]
  have hΦu : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), ‖Φ (φ z)‖ ≤ u₀ / 2 := fun z hz => by
    have h1 := (hΦ _ (hφm hz)).2
    have h2 := mem_ball_zero_iff.1 (hφm hz)
    calc _ ≤ M * ‖φ z‖ := h1
      _ ≤ M * ρ₀ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact hρu
  have hΦb : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), Φ (φ z) ∈ ball (0 : ℂ) u₀ := fun z hz =>
    mem_ball_zero_iff.2 (by linarith [hΦu z hz])
  have hub := h₂.lemma_2_1_b hU hE hE' he₂
  have hu1 := u₀_le hU
  refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine DifferentiableOn.congr (f := fun z => p₂ (Φ (φ z))) ?_ hfeq
    exact DifferentiableOn.fun_comp (g := p₂) (h₂.diff.mono (ball_subset_ball (by linarith : u₀ ≤ 1)))
      (hΦd.fun_comp (hφd.mono hsub) hφm) hΦb
  · intro z hz w hw hzw
    rw [hfeq z hz, hfeq w hw] at hzw
    have h1 := hΦi (hφm hz) (hφm hw) (hub.1 (hΦb z hz) (hΦb w hw) hzw)
    rw [← hφ1 z (hsub hz), ← hφ1 w (hsub hw), h1]
  · rw [hfeq z hz]
    have h1 := h₂.near hU hE hE' he₂ (hΦu z hz)
    have h2 := lemma_2_1_a hU hE hE' he₂
    have h3 := hΦ _ (hφm hz)
    have h4 := hφ2 z (hsub hz)
    have h5 := lemma_2_1_a hU hE hE' he₁
    have hφu : ‖φ z‖ ≤ u₀ / 2 := by
      have := mem_ball_zero_iff.1 (hφm hz); nlinarith
    have h6 := (h₁.near hU hE hE' he₁ hφu).2
    rw [hφ1 z (hsub hz)] at h6
    have h7 : ‖z - e₁‖ / spacing E e₁ ≤ 4 * C₀ * ‖φ z‖ := by
      rw [div_le_iff₀ hs1]
      calc _ ≤ 4 * rad E e₁ * ‖φ z‖ := h6
        _ ≤ 4 * (C₀ * spacing E e₁) * ‖φ z‖ := by gcongr; exact h5.2
        _ = _ := by ring
    constructor
    · have h8 : ‖Φ (φ z)‖ / 4 ≤ ‖p₂ (Φ (φ z)) - e₂‖ / spacing E e₂ := by
        rw [le_div_iff₀ hs2]
        calc _ = spacing E e₂ * ‖Φ (φ z)‖ / 4 := by ring
          _ ≤ rad E e₂ * ‖Φ (φ z)‖ / 4 := by gcongr; exact h2.1
          _ ≤ _ := h1.1
      rw [inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ 4 * C₀ * ‖φ z‖ := h7
        _ ≤ 4 * C₀ * (M * ‖Φ (φ z)‖) := by gcongr; exact h3.1
        _ = 16 * C₀ * M * (‖Φ (φ z)‖ / 4) := by ring
        _ ≤ _ := by gcongr
    · rw [div_le_iff₀ hs2]
      calc _ ≤ 4 * rad E e₂ * ‖Φ (φ z)‖ := h1.2
        _ ≤ 4 * (C₀ * spacing E e₂) * (M * ‖φ z‖) := by gcongr; exacts [h2.2, h3.2]
        _ ≤ 4 * (C₀ * spacing E e₂) * (M * (‖z - e₁‖ / spacing E e₁)) := by gcongr
        _ = 4 * (C₀ * M * (‖z - e₁‖ / spacing E e₁) * spacing E e₂) := by ring
        _ ≤ 16 * (C₀ * M * (‖z - e₁‖ / spacing E e₁) * spacing E e₂) := by gcongr; norm_num
        _ = _ := by ring
  · rw [hfeq z hz]; exact mem_image_of_mem _ (hΦb z hz)
  · rw [hfeq z hz]; exact hub.2 (hΦb z hz)

/-- **Lemma 2.5.** For every `S` there are `ρ₀` and `C`, depending on `S` only (not on the period, nor on `#E`), such that
if the costs of `V` and of the full preimage have sum at most `S`, then `P^l`, `1 ≤ l ≤ n`, and the branch `Ψ` of
its inverse with `Ψ(b_{i+l}) = b_i`, are univalent and nearly linear on the disks of radius `ρ₀` times the spacing. -/
theorem lemma_2_5 (hU : Uniformization) {S : ℝ} (hS0 : 0 ≤ S) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 / 3 ∧ 1 ≤ C ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (E V : Set ℂ) (pr : ℂ → ℂ → ℂ),
      Cycle c n b → (∀ i, b i ≠ 0) → Added c b E V → (∀ i, CuspChart E (b i) (pr (b i))) →
      ∑ i ∈ Finset.range n, (cost E (E ∪ V) (b i) + cost E (pre c (E ∪ V)) (b i)) ≤ S →
      ∀ i l, 1 ≤ l → l ≤ n →
        Compar E (b i) (b (i + l)) (pr (b (i + l))) ρ₀ C (fun z => z ^ Deg.d + c)^[l] ∧
        ∃ Ψ : ℂ → ℂ, Compar E (b (i + l)) (b i) (pr (b i)) ρ₀ C Ψ ∧ Ψ (b (i + l)) = b i ∧
          ∀ w ∈ ball (b (i + l)) (ρ₀ * spacing E (b (i + l))), (fun z => z ^ Deg.d + c)^[l] (Ψ w) = w := by
  have hu := u₀_pos hU
  have hu1 := u₀_le hU
  have hC0 := one_le_C₀ hU
  set ρ := min (u₀ / 2) (1 / (64 * (S + 1))) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρu : ρ ≤ u₀ / 2 := min_le_left _ _
  have hρS : ρ ≤ 1 / (64 * (S + 1)) := min_le_right _ _
  have hA0 := A₁_nonneg hρ
  have hA8 : A₁ ρ ≤ 8 * ρ := by
    rw [A₁, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hρ.le (by nlinarith : 0 ≤ (1 - ρ) ^ 2 - 1 / 4)]
  have hAS : A₁ ρ * (S + 1) ≤ 1 / 8 := by
    calc _ ≤ 8 * (1 / (64 * (S + 1))) * (S + 1) := by gcongr; linarith
      _ = 1 / 8 := by field_simp; norm_num
  set M := Real.exp (S + 1 / 8) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by linarith)
  set r := ρ * Real.exp (-(2 * S + 1 / 4)) with hrdef
  have hr : 0 < r := by positivity
  have hrM : r * M ≤ ρ := by
    rw [hrdef, hM, mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 (by linarith))
  have hrρ : r ≤ ρ := (le_mul_of_one_le_right hr.le hM1).trans hrM
  set ρ₀ := r * Real.exp (-S) / 4 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρ₀r : ρ₀ ≤ r := by
    have : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hρ₀]; nlinarith
  refine ⟨ρ₀, 16 * C₀ * M, hρ₀0, by linarith, by nlinarith, fun c n b E V pr hC hb h hpr hS i l hl1 hl => ?_⟩
  obtain ⟨s1, s2, s0⟩ := partial_sums hU hC h hS i
  have hpos : ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)) := fun j =>
    add_nonneg (s0 _).1 (s0 _).2
  have hone : ∀ m < l, cost E (pre c (E ∪ V)) (b (i + m)) + cost E (E ∪ V) (b (i + m + 1)) ≤ S := fun m hm =>
    (Finset.single_le_sum (f := fun j => cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)))
      (fun j _ => hpos j) (Finset.self_mem_range_succ m)).trans (s1 _ (by omega))
  obtain ⟨ζ, Er, H⟩ := chain hU hC hb h hpr i hρ (by linarith) (r := r) (by linarith) l
    (fun m hm => by nlinarith [hone m hm, hpos m]) (fun m hm => by
      have a1 := (abs_le.1 (s2 m (by omega))).2
      have a2 := s1 m (by omega)
      have a3 := hone m hm
      have a4 := (s0 (i + m + 1)).2
      have a5 : cost E (pre c (E ∪ V)) (b (i + m)) ≤ S := by linarith
      rw [hrdef, mul_assoc, ← Real.exp_add]
      refine mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 ?_)
      have a6 := mul_le_mul_of_nonneg_left a2 hA0
      have a7 := mul_le_mul_of_nonneg_left a5 hA0
      linarith)
  set D := ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1)))
  have hD := abs_le.1 (s2 l hl)
  have hAl : A₁ ρ * ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1))) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (s1 l hl) hA0; linarith
  set Φ : ℂ → ℂ := fun x => ζ * x * Complex.exp (Er x) with hΦ
  have hΦb : ∀ x ∈ ball (0 : ℂ) r, ‖x‖ ≤ M * ‖Φ x‖ ∧ ‖Φ x‖ ≤ M * ‖x‖ := fun x hx => by
    have h1 := H.re_bound hx
    simp only [hΦ, H.norm_eq]
    constructor
    · rw [mul_left_comm, hM, ← Real.exp_add]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by linarith [h1.1, hD.1]))
    · rw [mul_comm, hM]
      gcongr
      linarith [h1.2, hD.2]
  have hsub : ball (0 : ℂ) ρ₀ ⊆ ball 0 r := ball_subset_ball hρ₀r
  have hρ₀M : ρ₀ * M ≤ u₀ / 2 := (mul_le_mul_of_nonneg_right hρ₀r (by positivity)).trans (hrM.trans hρu)
  refine ⟨compar_of_chart hU h.fin h.nontriv (h.cycle _) (h.cycle _) (hpr _) (hpr _) hM1 hρ₀0 (by linarith) hρ₀M
    (H.diffΦ.mono hsub) (H.inj.mono hsub) (fun x hx => hΦb x (hsub hx)) (fun x hx => H.semi x (hsub hx)), ?_⟩
  -- the inverse branch
  have hq := quarter' hr H.diffΦ H.inj
  rw [(H.hasDerivAt hr).deriv, mul_zero, zero_mul, norm_mul, H.norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hq
  have hq' : ∀ y ∈ ball (0 : ℂ) ρ₀, ∃ x ∈ ball (0 : ℂ) r, Φ x = y := fun y hy => hq (ball_subset_ball (by
    rw [hρ₀]; gcongr; linarith [hD.1]) hy)
  choose! T hT1 hT2 using hq'
  have hTd := differentiableOn_of_rightInverse isOpen_ball H.diffΦ H.inj isOpen_ball hT1 hT2
  have hTi : InjOn T (ball 0 ρ₀) := fun x hx y hy hxy => by rw [← hT2 x hx, ← hT2 y hy, hxy]
  have hT0 : T 0 = 0 := by
    have h1 := hT2 0 (mem_ball_self hρ₀0)
    refine H.inj (hT1 0 (mem_ball_self hρ₀0)) (mem_ball_self hr) ?_
    change Φ (T 0) = Φ 0
    rw [h1]; simp [hΦ]
  obtain ⟨φ, -, -, hφ0, hφ1, -, hφ2⟩ := (hpr (i + l)).exists_inverse (h.cycle _) (spacing_pos h.fin h.nontriv _)
  have hinj2 := ((hpr (i + l)).lemma_2_1_b hU h.fin h.nontriv (h.cycle _)).1
  have hρ₀1 : ρ₀ ≤ 1 := by linarith
  have hs := spacing_pos h.fin h.nontriv (b (i + l))
  have hφb : ∀ y ∈ ball (0 : ℂ) ρ₀, ∀ w ∈ ball (b (i + l)) (ρ₀ * spacing E (b (i + l))), pr (b (i + l)) y = w → φ w = y := by
    intro y hy w hw hyw
    have hw' : w ∈ ball (b (i + l)) (spacing E (b (i + l))) := ball_subset_ball (by nlinarith) hw
    have h1 := hφ2 w hw'
    have h2 : ‖φ w‖ < ρ₀ := h1.trans_lt (by rw [div_lt_iff₀ hs, ← dist_eq_norm]; exact hw)
    refine hinj2 (mem_ball_zero_iff.2 (by linarith)) (ball_subset_ball (by linarith) hy) ?_
    rw [hφ1 w hw', hyw]
  -- `Ψ` is defined through the chart on all of the image of the disk
  classical
  set Ψ : ℂ → ℂ := fun w => pr (b i) (T (Function.invFunOn (pr (b (i + l))) (ball 0 ρ₀) w)) with hΨ
  have hΨ' : ∀ y ∈ ball (0 : ℂ) ρ₀, Ψ (pr (b (i + l)) y) = pr (b i) (T y) := fun y hy => by
    have h1 : InjOn (pr (b (i + l))) (ball 0 ρ₀) := hinj2.mono (ball_subset_ball (by linarith))
    simp only [hΨ, h1.leftInvOn_invFunOn hy]
  refine ⟨Ψ, compar_of_chart hU h.fin h.nontriv (h.cycle _) (h.cycle _) (hpr _) (hpr _) hM1 hρ₀0 (by linarith) hρ₀M
    hTd hTi (fun y hy => ?_) hΨ', ?_, fun w hw => ?_⟩
  · have h1 := hΦb _ (hT1 _ hy)
    rw [hT2 y hy] at h1
    exact ⟨h1.2, h1.1⟩
  · have := hΨ' 0 (mem_ball_self hρ₀0)
    rw [(hpr _).zero, hT0, (hpr _).zero] at this; exact this
  · have hw' : w ∈ ball (b (i + l)) (spacing E (b (i + l))) := ball_subset_ball (by nlinarith) hw
    have h2 : φ w ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.2
      ((hφ2 w hw').trans_lt (by rw [div_lt_iff₀ hs, ← dist_eq_norm]; exact hw))
    have h3 := hΨ' _ h2
    rw [hφ1 w hw'] at h3
    rw [h3, H.semi _ (hT1 _ h2)]
    have h4 := hT2 _ h2
    simp only [hΦ] at h4
    rw [h4, hφ1 w hw']

end PartJ
end GeneralMultibrot.UnboundedCuspTheory
