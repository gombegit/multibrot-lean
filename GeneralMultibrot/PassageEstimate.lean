/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 853-1326.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.PassageModel

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage
/-! ## Uniformity over compact sets -/

lemma unif {P Y : Type*} [PseudoMetricSpace P] [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {f : P × Y → ℂ} {p₀ : P} (hf : ∀ y ∈ K, ContinuousAt f (p₀, y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ p, dist p p₀ < δ' → ∀ y ∈ K, ‖f (p, y) - f (p₀, y)‖ < δ := by
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p y => ‖f (p, y) - f (p₀, y)‖ < δ) (fun y hy => by
      have h1 : ContinuousAt (fun z : P × Y => f (p₀, z.2)) (p₀, y) :=
        ContinuousAt.comp (f := fun z : P × Y => (p₀, z.2)) (hf y hy) (by fun_prop)
      have h2 : ContinuousAt (fun z : P × Y => ‖f z - f (p₀, z.2)‖) (p₀, y) := ((hf y hy).sub h1).norm
      exact h2.eventually_lt continuousAt_const (by simpa using hδ))
  obtain ⟨δ', h1, h2⟩ := Metric.eventually_nhds_iff.1 this
  exact ⟨δ', h1, fun p hp => h2 hp⟩

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

lemma iter_analytic (i : ι) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 r)) (j : ℕ) :
    AnalyticOnNhd ℂ (fun v => ((S i).F v)^[j] (f v)) (ball 0 r) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    intro v hv
    simp only [Function.iterate_succ_apply']
    exact (H.analytic i (v, _) ⟨hv, mem_univ _⟩).comp (f := fun v => (v, ((S i).F v)^[j] (f v)))
      (analyticAt_id.prod (ih v hv))

lemma u_an (i : ι) (j : ℕ) : AnalyticOnNhd ℂ ((S i).u j) (ball 0 r) :=
  iter_analytic H i (H.analytic_z0 i) j

lemma e_an (i : ι) (j : ℕ) : AnalyticOnNhd ℂ ((S i).e j) (ball 0 r) :=
  (iter_analytic H i (H.analytic_zh i) j).sub (u_an H i j)

lemma F_diff (i : ι) {v : ℂ} (hv : ‖v‖ < r) : Differentiable ℂ ((S i).F v) := fun z =>
  ((H.analytic i (v, z) ⟨by simpa using hv, mem_univ _⟩).comp (f := fun z => (v, z))
    (analyticAt_const.prod analyticAt_id)).differentiableAt

lemma D_diffAt (i : ι) (j : ℕ) (x : ℂ) {v : ℂ} (hv : ‖v‖ < r) (he : (S i).e j v ≠ 0) :
    DifferentiableAt ℂ (fun v => (S i).D j v x) v := by
  have hv' : v ∈ ball (0 : ℂ) r := by simpa using hv
  have h1 : AnalyticAt ℂ (fun v => (S i).ch j v x) v :=
    (u_an H i j v hv').add ((e_an H i j v hv').mul analyticAt_const)
  have h2 : AnalyticAt ℂ (fun v => (S i).F v ((S i).ch j v x)) v :=
    (H.analytic i (v, _) ⟨hv', mem_univ _⟩).comp (f := fun v => (v, (S i).ch j v x))
      (analyticAt_id.prod h1)
  exact ((h2.sub h1).div (e_an H i j v hv') he).differentiableAt

end

lemma log_natMul {J : ℕ} (hJ : 0 < J) {v : ℂ} (hv : v ≠ 0) :
    Complex.log v + Real.log J = Complex.log (J * v) := by
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  have h := Complex.log_ofReal_mul this hv
  rw [← Complex.ofReal_natCast, h, Complex.ofReal_log this.le]
  push_cast; ring

/-- `|J (e^v - 1) - J v| ≤ |J v|² / J`. -/
lemma mul_exp_sub {J : ℕ} (hJ : 0 < J) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖J * (exp v - 1) - J * v‖ ≤ ‖J * v‖ ^ 2 / J := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h := Complex.norm_exp_sub_one_sub_id_le hv
  have e : J * (exp v - 1) - J * v = J * (exp v - 1 - v) := by ring
  rw [e, norm_mul, norm_mul, Complex.norm_natCast, le_div_iff₀ hJ']
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ J * J)]

/-- The return map in the chart, times `J`, as a function of the errors. -/
noncomputable def errMap (p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  p.1.2.1⁻¹ * (exp p.2.1 + p.1.2.2.1) * (V (X p.2.1 + p.1.1 + p.1.2.1 * p.2.2) + p.1.2.2.2)

set_option maxHeartbeats 1000000 in
lemma errMap_cont {y : ℂ × ℂ} (hy : y.1 ∈ cover) : ContinuousAt errMap ((0, 1, 0, 0), y) := by
  have h2 : ContinuousAt X y.1 := X_contOn.continuousAt (isOpen_cover.mem_nhds hy)
  have h3 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => X p.2.1) ((0, 1, 0, 0), y) :=
    ContinuousAt.comp (g := X) (x := (((0, 1, 0, 0), y) : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)))
      (f := fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.2.1) h2
      (continuous_fst.comp continuous_snd).continuousAt
  have c1 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.1) := by fun_prop
  have c2 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.1) := by fun_prop
  have c3 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.2.1) := by fun_prop
  have c4 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.2.2) := by fun_prop
  have c5 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.2.2) := by fun_prop
  have c6 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => exp p.2.1) := by fun_prop
  have h5 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      X p.2.1 + p.1.1 + p.1.2.1 * p.2.2) ((0, 1, 0, 0), y) :=
    (h3.add c1.continuousAt).add (c2.mul c5).continuousAt
  have h4 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      V (X p.2.1 + p.1.1 + p.1.2.1 * p.2.2)) ((0, 1, 0, 0), y) :=
    ContinuousAt.comp (g := V) V_cont.continuousAt h5
  have h6 : ContinuousAt (fun p : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => p.1.2.1⁻¹) ((0, 1, 0, 0), y) :=
    ContinuousAt.inv₀ c2.continuousAt (by simp)
  have h7 := (h6.mul (c6.add c3).continuousAt).mul (h4.add c4.continuousAt)
  unfold errMap
  exact h7

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- `e_J/δ_0 → 1` and the position of the chart at the turn `J` in the directed coordinate at `w_0`, for
`Jv` in a compact subset of `𝒜` and all turns `r'J ≤ j ≤ J`. This is the first part of the proof of
Proposition 16.5(a). -/
lemma e_div_d0 {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) {r' : ℝ} (hr' : 0 < r') (hr1 : r' ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ,
      s + Real.log J ∈ K → ∀ j : ℕ, r' * J ≤ j → j ≤ J →
        ‖(S i).e j (exp s) / (S i).d0 s - 1‖ ≤ δ ∧
        ‖((S i).u j (exp s) - (S i).w0 s) / (S i).d0 s - X (s + Real.log j)‖ ≤ δ := by
  -- the points `s + log j` stay in a compact set
  set K' : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc (Real.log r') 0) with hK'
  have hK'c : IsCompact K' := (hK.prod isCompact_Icc).image (by fun_prop)
  have hK's : K' ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨hσ, ht⟩, rfl⟩
    have := hKc hσ
    simp only [cover, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at this ⊢
    linarith [ht.2]
  obtain ⟨M, hM⟩ := (hK'c.image_of_continuousOn (X_contOn.mono hK's)).isBounded.exists_norm_le
  have hM' : ∀ σ ∈ K', ‖X σ‖ ≤ M := fun σ hσ => hM _ (mem_image_of_mem X hσ)
  set M' := |M| + 2 with hM'def
  have hM'pos : 0 < M' := by positivity
  set δ₁ := min (δ / 4) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  obtain ⟨k₁, J₁, h1⟩ := H.prop_16_3 K hK hKc r' hr' hr1 δ₁ hδ₁0
  obtain ⟨k₂, η, hη, h2⟩ := H.prop_15_5b (min (δ / (4 * M')) (1 / 2)) (by positivity)
  -- `exp s = e^σ / J` is small
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * π / min η (r / 2))
  have hηr : 0 < min η (r / 2) := lt_min hη (by linarith [H.r_pos])
  refine ⟨max k₁ k₂, max J₁ (max J₂ 1), fun i hi J hJ s hs j hj1 hj2 => ?_⟩
  have hJ1 : J₁ ≤ J := (le_max_left _ _).trans hJ
  have hJ2 : J₂ ≤ J := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have hJ3 : 1 ≤ J := ((le_max_right _ _).trans (le_max_right _ _)).trans hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ3
  have hjpos : (0 : ℝ) < j := (by positivity : (0 : ℝ) < r' * J).trans_le hj1
  have hes : ‖exp s‖ < min η (r / 2) := by
    have h3 := norm_exp_lt (hKc hs)
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hJpos, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hJpos.le] at h3
    have h4 : 2 * π / min η (r / 2) < J := hJ₂.trans_le (by exact_mod_cast hJ2)
    rw [div_lt_iff₀ hηr] at h4
    by_contra h5
    push Not at h5
    nlinarith
  have hesr : ‖exp s‖ < r := hes.trans_le ((min_le_right _ _).trans (by linarith [H.r_pos]))
  have hd0 := H.d0_ne i s hesr
  obtain ⟨h3, h4⟩ := h1 i ((le_max_left _ _).trans hi) J hJ1 s hs j hj1 hj2
  have h5 := h2 i ((le_max_right _ _).trans hi) s (hes.le.trans (min_le_left _ _))
  have hmem : s + Real.log j ∈ K' := by
    refine ⟨(s + Real.log J, Real.log j - Real.log J), ⟨hs, ?_, ?_⟩, ?_⟩
    · rw [← Real.log_div hjpos.ne' hJpos.ne']
      exact Real.log_le_log hr' ((le_div_iff₀ hJpos).2 hj1)
    · have : Real.log j ≤ Real.log J := Real.log_le_log hjpos (by exact_mod_cast hj2)
      simp only []; linarith
    · push_cast; ring
  have h6 := hM' _ hmem
  set y₀ := ((S i).u j (exp s) - (S i).w0 s) / (S i).d0 s with hy0
  set yh := ((S i).uh j (exp s) - (S i).wh s) / (S i).dh s with hyh
  set q := (S i).dh s / (S i).d0 s with hq
  set x := X (s + Real.log j) with hx
  have hδδ : δ₁ ≤ δ / 4 := min_le_left _ _
  refine ⟨?_, h3.trans (by linarith)⟩
  have hdh : (S i).dh s ≠ 0 := by
    intro h0
    have h7 : q = 0 := by rw [hq, h0, zero_div]
    have h8 : (1 : ℝ) ≤ min (δ / (4 * M')) (1 / 2) := by simpa [h7] using h5
    linarith [min_le_right (δ / (4 * M')) (1 / 2)]
  have e1 : (S i).e j (exp s) / (S i).d0 s - 1 = (q - 1) * yh + (yh - x) - (y₀ - x) := by
    have h7 : (S i).uh j (exp s) = (S i).wh s + (S i).dh s * yh := by
      rw [hyh, mul_div_cancel₀ _ hdh]; ring
    have h8 : (S i).u j (exp s) = (S i).w0 s + (S i).d0 s * y₀ := by
      rw [hy0, mul_div_cancel₀ _ hd0]; ring
    have h9 : (S i).wh s - (S i).w0 s = (S i).d0 s := rfl
    unfold Comp.e
    rw [h7, h8, hq]
    field_simp
    linear_combination h9
  have h7 : ‖yh‖ ≤ M' := by
    calc ‖yh‖ = ‖(yh - x) + x‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + |M| := add_le_add (h4.trans (min_le_right _ _)) (h6.trans (le_abs_self M))
      _ ≤ _ := by rw [hM'def]; linarith
  rw [e1]
  have h8 : ‖(q - 1) * yh‖ ≤ δ / 4 := by
    rw [norm_mul]
    calc _ ≤ δ / (4 * M') * M' := mul_le_mul (h5.trans (min_le_left _ _)) h7 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ‖(q - 1) * yh‖ + ‖yh - x‖ + ‖y₀ - x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **Proposition 16.5(a)** of [Jas26b] in the phase 0, for the notion of closeness used in the paper
("as `k, J → ∞`, uniformly for `|a| ≤ 2π - ε` and `x` in compact sets"). -/
theorem prop_16_5a {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε →
      ‖v‖ < r ∧ (S i).e J v ≠ 0 ∧ ∀ x : ℂ, ‖x‖ ≤ R → ‖J * (S i).D J v x - g (J * v) x‖ ≤ δ := by
  obtain ⟨k₁, J₁, h1⟩ := H.lemma_16_4 (ε / 2) (by positivity) (by linarith)
  set A : ℝ := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  -- the circle `|a| = 2π - ε`, lifted to the covering
  set K : Set ℂ := (fun t : ℝ => (Real.log A : ℂ) + t * I) '' Icc (-π) π with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKs : K ⊆ cover := by
    rintro _ ⟨t, _, rfl⟩
    have : Real.log A < Real.log (2 * π) := Real.log_lt_log hA0 (by linarith)
    simpa [cover] using this
  -- the return map in the chart, as a function of the errors
  have hfc : ∀ y ∈ K ×ˢ closedBall (0 : ℂ) (max R 0), ContinuousAt errMap ((0, 1, 0, 0), y) :=
    fun y hy => errMap_cont (hKs hy.1)
  obtain ⟨δ', hδ', h2⟩ := unif (hKc.prod (isCompact_closedBall (0 : ℂ) (max R 0))) hfc hδ
  obtain ⟨M, hM⟩ := (hKc.image_of_continuousOn (X_contOn.mono hKs)).isBounded.exists_norm_le
  have hM' : ∀ σ ∈ K, ‖X σ‖ ≤ M := fun σ hσ => hM _ (mem_image_of_mem X hσ)
  set δ₁ := min (δ' / 2) (1 / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁' : δ₁ < δ' := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k₂, J₂, h3⟩ := e_div_d0 H hKc hKs (r' := 1) one_pos le_rfl hδ₁0
  obtain ⟨k₃, η, hη, h4⟩ := H.prop_15_6a (|M| + 1 + 2 * max R 0) δ₁ hδ₁0
  obtain ⟨J₃, hJ₃⟩ := exists_nat_gt (2 * π / min η (min 1 r))
  obtain ⟨J₄, hJ₄⟩ := exists_nat_gt (A ^ 2 / δ₁)
  have hηr : 0 < min η (min 1 r) := lt_min hη (lt_min one_pos H.r_pos)
  refine ⟨max k₁ (max k₂ k₃), max J₁ (max J₂ (max J₃ (max J₄ 1))), by simp, fun i hi J hJ => ?_⟩
  simp only [max_le_iff] at hi hJ
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hJ1, hJ2, hJ3, hJ4, hJ5⟩ := hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ5
  have hJne : (J : ℂ) ≠ 0 := by exact_mod_cast hJpos.ne'
  have hsmall : ∀ v : ℂ, ‖(J : ℂ) * v‖ ≤ 2 * π → ‖v‖ < min η (min 1 r) := by
    intro v hv
    rw [norm_mul, Complex.norm_natCast] at hv
    have h5 : 2 * π / min η (min 1 r) < J := hJ₃.trans_le (by exact_mod_cast hJ3)
    rw [div_lt_iff₀ hηr] at h5
    by_contra h6
    push Not at h6
    nlinarith
  have hrr : min η (min 1 r) ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hgood : ∀ v : ℂ, ‖(J : ℂ) * v‖ < 2 * π - ε / 2 → ‖v‖ < r ∧ (S i).e J v ≠ 0 := fun v hv =>
    ⟨(hsmall v (by linarith)).trans_le hrr, h1 i hi1 J hJ1 v hv.le⟩
  -- the estimate on the circle
  have hcirc : ∀ v : ℂ, ‖(J : ℂ) * v‖ = A → ∀ x : ℂ, ‖x‖ ≤ R →
      ‖J * (S i).D J v x - g (J * v) x‖ ≤ δ := by
    intro v hv x hx
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv; linarith
    obtain ⟨hvr, he⟩ := hgood v (by rw [hv]; linarith)
    have hvs := hsmall v (by rw [hv]; linarith)
    set s := Complex.log v with hs
    have hes : exp s = v := Complex.exp_log hv0
    set σ := s + Real.log J with hσ
    have hσv : σ = Complex.log (J * v) := log_natMul hJ5 hv0
    have hσK : σ ∈ K := by
      refine ⟨(J * v).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
      rw [hσv, Complex.log, hv]
    have heσ : exp σ = J * v := by
      rw [hσv, Complex.exp_log (mul_ne_zero hJne hv0)]
    obtain ⟨h5, h6⟩ := h3 i hi2 J hJ2 s hσK J (by simp) le_rfl
    rw [hes] at h5 h6
    have hd0 := H.d0_ne i s (by rw [hes]; exact hvr)
    set ρ := (S i).e J v / (S i).d0 s with hρ
    set y₀ := ((S i).u J v - (S i).w0 s) / (S i).d0 s with hy0
    set t := (J : ℂ) * (exp v - 1) - J * v with ht
    set y := y₀ + ρ * x with hy
    set w := (S i).V0 s y - V y with hw
    have hρ0 : ρ ≠ 0 := div_ne_zero he hd0
    have hρ2 : ‖ρ‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' ρ 1
      rw [norm_one] at this
      linarith [min_le_right (δ' / 2) (1 / 2 : ℝ)]
    have hx' : ‖x‖ ≤ max R 0 := hx.trans (le_max_left _ _)
    have hyn : ‖y‖ ≤ |M| + 1 + 2 * max R 0 := by
      calc ‖y‖ = ‖(y₀ - X σ) + X σ + ρ * x‖ := by rw [hy]; ring_nf
        _ ≤ _ := norm_add₃_le
        _ ≤ δ₁ + M + 2 * max R 0 := by
            rw [norm_mul]
            exact add_le_add (add_le_add h6 (hM' σ hσK))
              (mul_le_mul hρ2 hx' (norm_nonneg _) zero_le_two)
        _ ≤ _ := by linarith [min_le_right (δ' / 2) (1 / 2 : ℝ), le_abs_self M]
    have hw' : ‖w‖ ≤ δ₁ := h4 i hi3 s (by rw [hes]; exact hvs.le.trans (min_le_left _ _)) y hyn
    have ht' : ‖t‖ ≤ δ₁ := by
      have h7 := mul_exp_sub hJ5 (hvs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [hv] at h7
      refine h7.trans ?_
      have h8 : A ^ 2 / δ₁ < J := hJ₄.trans_le (by exact_mod_cast hJ4)
      rw [div_lt_iff₀ hδ₁0] at h8
      rw [div_le_iff₀ hJpos]; linarith
    have key := h2 (y₀ - X σ, ρ, t, w) (by
      simp only [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨h6.trans_lt hδ₁', by rw [dist_eq_norm]; exact h5.trans_lt hδ₁', ht'.trans_lt hδ₁',
        hw'.trans_lt hδ₁'⟩) (σ, x) ⟨hσK, by simpa using hx'⟩
    have e1 : errMap ((y₀ - X σ, ρ, t, w), (σ, x)) = J * (S i).D J v x := by
      have hμ : exp v - 1 ≠ 0 := by
        intro h0
        have h8 : (J : ℂ) * v * hq (J * v) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero hJne hv0) (hq_ne (by rw [hv]; linarith))
        rw [hq_mul, Complex.exp_nat_mul, sub_eq_zero.1 h0, one_pow, sub_self] at h8
        exact h8 rfl
      have h7 : (S i).ch J v x = (S i).w0 s + (S i).d0 s * y := by
        have h8 : (S i).u J v = (S i).w0 s + (S i).d0 s * y₀ := by
          rw [hy0, mul_div_cancel₀ _ hd0]; ring
        have h9 : (S i).e J v = (S i).d0 s * ρ := by rw [hρ, mul_div_cancel₀ _ hd0]
        rw [Comp.ch, h8, h9, hy]; ring
      have h8 : (S i).e J v = (S i).d0 s * ρ := by rw [hρ, mul_div_cancel₀ _ hd0]
      have h9 : V (X σ + (y₀ - X σ) + ρ * x) + w = (S i).V0 s y := by
        rw [hw, hy]; ring_nf
      simp only [errMap]
      rw [h9, heσ, Comp.D, h7, h8, Comp.V0, hes, ht]
      field_simp; ring
    have e2 : errMap ((0, 1, 0, 0), (σ, x)) = g (J * v) x := by
      simp only [errMap]
      rw [← heσ, ← V_X (hKs hσK)]; simp
    rw [e1, e2] at key
    exact key.le
  intro v hv
  obtain ⟨hvr, he⟩ := hgood v (by linarith)
  refine ⟨hvr, he, fun x hx => ?_⟩
  -- the maximum principle in `a`
  set G : ℂ → ℂ := fun a => J * (S i).D J (a / J) x - g a x with hG
  have hJa : ∀ a : ℂ, (J : ℂ) * (a / J) = a := fun a => by field_simp
  have hGd : DifferentiableOn ℂ G (ball 0 (2 * π - ε / 2)) := by
    intro a ha
    have ha' : ‖a‖ < 2 * π - ε / 2 := by simpa using ha
    obtain ⟨h5, h6⟩ := hgood (a / J) (by rw [hJa]; exact ha')
    have h7 : DifferentiableAt ℂ (fun a : ℂ => (S i).D J (a / J) x) a :=
      (D_diffAt H i J x h5 h6).comp a (f := fun a : ℂ => a / J) (by fun_prop)
    have h8 : DifferentiableAt ℂ kap a :=
      kap_diffOn.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
    have h9 : DifferentiableAt ℂ (fun a => g a x) a := by
      unfold g; exact ((h8.mul_const _).sub differentiableAt_id).div_const _
    exact ((h7.const_mul _).sub h9).differentiableWithinAt
  have hcl : closedBall (0 : ℂ) A ⊆ ball 0 (2 * π - ε / 2) := closedBall_subset_ball (by linarith)
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := G) (U := ball 0 A) (C := δ)
    isBounded_ball (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ hA0.ne']; exact hGd.mono hcl))
    (fun a ha => by
      rw [frontier_ball _ hA0.ne', mem_sphere_zero_iff_norm] at ha
      have h5 := hcirc (a / J) (by rw [hJa]; exact ha) x hx
      rwa [hJa] at h5) (z := J * v) (by
        rw [closure_ball _ hA0.ne', mem_closedBall_zero_iff]; exact hv)
  simp only [hG] at this
  rwa [mul_div_cancel_left₀ _ hJne] at this

end

/-! ## The sets `𝒩` and `𝒩'` -/

/-- The open `1/8`-neighborhood `𝒩` of the segment `[-1/2, 0]`. -/
noncomputable def Nn : Set ℂ := thickening (1 / 8) (segment ℝ (-1 / 2 : ℂ) 0)

/-- The closed `1/4`-neighborhood `𝒩'` of the segment `[-1/2, 0]`. -/
noncomputable def Nn' : Set ℂ := cthickening (1 / 4) (segment ℝ (-1 / 2 : ℂ) 0)

lemma Nn_convex : Convex ℝ Nn := (convex_segment _ _).thickening _
lemma Nn_open : IsOpen Nn := isOpen_thickening

lemma seg_sub {x : ℂ} (hx : x ∈ segment ℝ (-1 / 2 : ℂ) 0) : ‖x‖ ≤ 1 / 2 ∧ x.im = 0 := by
  constructor
  · have : segment ℝ (-1 / 2 : ℂ) 0 ⊆ closedBall 0 (1 / 2) :=
      (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset (by simp) (by simp)
    simpa using this hx
  · obtain ⟨a, b, _, _, _, rfl⟩ := hx
    simp

lemma Nn'_sub {x : ℂ} (hx : x ∈ Nn') : ‖x‖ ≤ 3 / 4 ∧ |x.im| ≤ 1 / 4 := by
  have hc : IsCompact (segment ℝ (-1 / 2 : ℂ) 0) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  rw [Nn', hc.cthickening_eq_biUnion_closedBall (by norm_num)] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  obtain ⟨h1, h2⟩ := seg_sub hz
  rw [mem_closedBall, dist_eq_norm] at hxz
  constructor
  · have := norm_le_norm_add_norm_sub' x z
    linarith
  · have := (Complex.abs_im_le_norm (x - z)).trans hxz
    simpa [h2] using this

lemma Nn_ball {x : ℂ} (hx : x ∈ Nn) : closedBall x (1 / 8) ⊆ Nn' := by
  intro y hy
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  refine mem_cthickening_of_dist_le y z _ _ hz ?_
  rw [mem_closedBall] at hy
  linarith [dist_triangle y x z]

lemma Nn_sub : Nn ⊆ Nn' := fun _ hx => Nn_ball hx (mem_closedBall_self (by norm_num))

lemma ball_zero_sub : ball (0 : ℂ) (1 / 8) ⊆ Nn := fun _ hx =>
  mem_thickening_iff.2 ⟨0, right_mem_segment _ _ _, hx⟩

lemma ball_half_sub : ball (-1 / 2 : ℂ) (1 / 8) ⊆ Nn := fun _ hx =>
  mem_thickening_iff.2 ⟨-1 / 2, left_mem_segment _ _ _, hx⟩

lemma zero_mem_Nn : (0 : ℂ) ∈ Nn := ball_zero_sub (mem_ball_self (by norm_num))

lemma Nn_norm {x : ℂ} (hx : x ∈ Nn) : ‖x‖ ≤ 1 := by linarith [(Nn'_sub (Nn_sub hx)).1]

/-! ## The absolute constant `c_ω` -/

/-- A lower bound of `|g_0|` on `𝒩'`. -/
noncomputable def m0 : ℝ := Real.exp (-(π / 2)) / (2 * π)

lemma m0_pos : 0 < m0 := by unfold m0; positivity

lemma m0_le : m0 ≤ 1 := by
  unfold m0
  rw [div_le_one (by positivity)]
  have h1 : Real.exp (-(π / 2)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [Real.pi_pos])
  linarith [Real.pi_gt_three]

lemma g_zero (x : ℂ) : g 0 x = -exp (2 * π * I * x) / (2 * π * I) := by
  simp [g, kap, hq_zero]

lemma norm_tpi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
  simp [abs_of_pos Real.pi_pos]

lemma norm_exp_tpi (x : ℂ) : ‖exp (2 * π * I * x)‖ = Real.exp (-(2 * π * x.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma norm_g_zero {x : ℂ} (hx : x ∈ Nn') : m0 ≤ ‖g 0 x‖ := by
  rw [g_zero, norm_div, norm_neg, norm_tpi, norm_exp_tpi, m0]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have := (abs_le.1 (Nn'_sub hx).2).2
  nlinarith [Real.pi_pos]

lemma norm_exp_le {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖exp (2 * π * I * x)‖ ≤ Real.exp (2 * π) := by
  rw [norm_exp_tpi]
  refine Real.exp_le_exp.2 ?_
  have := (abs_le.1 ((Complex.abs_im_le_norm x).trans hx)).1
  nlinarith [Real.pi_pos]

lemma exists_cw : ∃ c C₁ : ℝ, 0 < c ∧ c < 1 / 8 ∧ 0 < C₁ ∧
    (∀ a : ℂ, ‖a‖ ≤ 2 * c → ∀ x : ℂ, ‖x‖ ≤ 1 → ‖g a x - g 0 x‖ ≤ C₁ * ‖a‖) ∧
    2 * c * C₁ ≤ m0 / 4 ∧ 2 * c * (2 * C₁ / m0 ^ 2) ≤ 1 / 400 := by
  have hk : DifferentiableAt ℂ kap 0 :=
    kap_diffOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  obtain ⟨K, hK0, hK⟩ := hk.isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hK.bound
  have hm := m0_pos
  set C₁ := K * Real.exp (2 * π) + 1 with hC₁
  have hC0 : 0 < C₁ := by positivity
  set c := min (min (ρ / 4) (1 / 16)) (min (m0 / (8 * C₁)) (m0 ^ 2 / (1600 * C₁))) with hc
  have hcpos : 0 < c := by positivity
  have h1 : c ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : c ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : c ≤ m0 / (8 * C₁) := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : c ≤ m0 ^ 2 / (1600 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, C₁, hcpos, by linarith, hC0, fun a ha x hx => ?_, ?_, ?_⟩
  · have h5 : ‖kap a - kap 0‖ ≤ K * ‖a‖ := by
      simpa using hρ' (y := a) (by rw [dist_zero_right]; linarith)
    have e : g a x - g 0 x = ((kap a - kap 0) * exp (2 * π * I * x) - a) / (2 * π * I) := by
      unfold g; ring
    rw [e, norm_div, norm_tpi, div_le_iff₀ (by positivity)]
    have h6 : ‖(kap a - kap 0) * exp (2 * π * I * x)‖ ≤ K * ‖a‖ * Real.exp (2 * π) := by
      rw [norm_mul]; exact mul_le_mul h5 (norm_exp_le hx) (norm_nonneg _) (by positivity)
    have h7 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
    calc _ ≤ K * ‖a‖ * Real.exp (2 * π) + ‖a‖ := (norm_sub_le _ _).trans (add_le_add_left h6 _)
      _ = C₁ * ‖a‖ * 1 := by rw [hC₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  · rw [le_div_iff₀ (by positivity)] at h3; linarith
  · rw [le_div_iff₀ (by positivity)] at h4
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith

/-- The absolute constant `c_ω` of Lemma 16.7. It depends on `g_a` only, not on the family. -/
noncomputable def cw : ℝ := Classical.choose exists_cw
noncomputable def C1 : ℝ := Classical.choose (Classical.choose_spec exists_cw)
lemma cw_spec : 0 < cw ∧ cw < 1 / 8 ∧ 0 < C1 ∧
    (∀ a : ℂ, ‖a‖ ≤ 2 * cw → ∀ x : ℂ, ‖x‖ ≤ 1 → ‖g a x - g 0 x‖ ≤ C1 * ‖a‖) ∧
    2 * cw * C1 ≤ m0 / 4 ∧ 2 * cw * (2 * C1 / m0 ^ 2) ≤ 1 / 400 :=
  Classical.choose_spec (Classical.choose_spec exists_cw)
lemma cw_pos : 0 < cw := cw_spec.1

/-- The constant in Lemma 16.7(a). -/
noncomputable def C2 : ℝ := 2 * C1 / m0 ^ 2
/-- The displacement at the turn `j` is at most `C0/j`. -/
noncomputable def C0 : ℝ := Real.exp (2 * π) + 2
lemma C0_pos : 0 < C0 := by unfold C0; positivity
lemma C2_pos : 0 < C2 := by unfold C2; have := cw_spec.2.2.1; have := m0_pos; positivity

end GeneralMultibrot.Passage
