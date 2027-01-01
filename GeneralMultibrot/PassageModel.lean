/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 35-852.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.UnboundedPortraitEntry
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage

/-! ## Tools -/

/-- The integral of `φ dz` along the segment from `a` to `b`. -/
noncomputable def segInt (φ : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, φ (a + t * (b - a)) * (b - a)

lemma seg_mem {U : Set ℂ} (hU : Convex ℝ U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ U := by
  have := hU.add_smul_sub_mem ha hb ht
  simpa using this

lemma segInt_eq {φ Φ : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U) (hφ : ContinuousOn φ U)
    (h : ∀ z ∈ U, HasDerivAt Φ (φ z) z) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    segInt φ a b = Φ b - Φ a := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + (t : ℂ) * (b - a)) (b - a) t := by
    intro t
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)).const_add a
  have hm : ∀ t ∈ uIcc (0 : ℝ) 1, a + (t : ℂ) * (b - a) ∈ U := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact seg_mem hU ha hb ht
  unfold segInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Φ (a + (t : ℂ) * (b - a)))]
  · simp
  · intro t ht
    exact (h _ (hm t ht)).comp t (hline t)
  · apply ContinuousOn.intervalIntegrable
    exact (hφ.comp (fun t _ => (hline t).continuousAt.continuousWithinAt) hm).mul continuousOn_const

lemma exists_primitive {φ : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U) (hU' : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) : ∃ Φ : ℂ → ℂ, ∀ z ∈ U, HasDerivAt Φ (φ z) z := by
  obtain ⟨Φ, h⟩ := hU.exists_forall_hasDerivWithinAt hφ
  exact ⟨Φ, fun z hz => (h z hz).hasDerivAt (hU'.mem_nhds hz)⟩

/-- Cauchy's estimate on a disk contained in the domain. -/
lemma cauchy {f : ℂ → ℂ} {U : Set ℂ} (_hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} {r M : ℝ}
    (hr : 0 < r) (hz : closedBall z r ⊆ U) (hM : ∀ w ∈ closedBall z r, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M / r := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_
    (fun w hw => hM w (sphere_subset_closedBall hw))
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball _ hr.ne']
  exact hf.mono hz

lemma incr {f f' : ℂ → ℂ} {B : Set ℂ} (hB : Convex ℝ B) (hf : ∀ x ∈ B, HasDerivAt f (f' x) x)
    {m : ℂ} {κ : ℝ} (hκ : ∀ x ∈ B, ‖f' x - m‖ ≤ κ) {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B) :
    ‖f x - f y - m * (x - y)‖ ≤ κ * ‖x - y‖ := by
  have h : ∀ x ∈ B, HasDerivWithinAt (fun z => f z - m * z) (f' x - m) B x := by
    intro x hx
    simpa using ((hf x hx).fun_sub ((hasDerivAt_id x).const_mul m)).hasDerivWithinAt
  have := hB.norm_image_sub_le_of_norm_hasDerivWithin_le h hκ hy hx
  convert this using 2
  ring

/-- Banach's fixed point theorem in the form used for all inverse functions of the section (the paper
uses Rouché's theorem): a map close to `x ↦ m x` takes every value close to its value at the center. -/
lemma solve {f : ℂ → ℂ} {c m β : ℂ} {r : ℝ} (hr : 0 ≤ r) (hm : m ≠ 0)
    (h : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖f x - f y - m * (x - y)‖ ≤ ‖m‖ / 2 * ‖x - y‖)
    (hβ : ‖f c - β‖ ≤ ‖m‖ * r / 2) : ∃ x ∈ closedBall c r, f x = β := by
  have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm
  set T : ℂ → ℂ := fun x => x - (f x - β) / m with hT
  have hL : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x hx y hy
    have e : T x - T y = -(f x - f y - m * (x - y)) / m := by
      simp only [hT]; field_simp; ring
    rw [e, norm_div, norm_neg, div_le_iff₀ hm']
    calc _ ≤ _ := h x hx y hy
      _ = _ := by ring
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmaps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    have h1 := hL x hx c hc
    have h2 : ‖T c - c‖ ≤ r / 2 := by
      have e : T c - c = -(f c - β) / m := by simp only [hT]; ring
      rw [e, norm_div, norm_neg, div_le_iff₀ hm']
      linarith
    have hx' : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hx
    rw [mem_closedBall, dist_eq_norm]
    calc ‖T x - c‖ = ‖(T x - T c) + (T c - c)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ r := by linarith
  have hcon : ContractingWith (1 / 2) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hL x hx y hy
  obtain ⟨y, hy, hfy, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hc
    (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have : T y = y := hfy
  simp only [hT] at this
  have h3 : (f y - β) / m = 0 := by linear_combination -this
  rcases div_eq_zero_iff.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 hm

/-- Lower and upper Lipschitz bounds of a map close to `x ↦ m x`. -/
lemma lips {a m d : ℂ} (h : ‖a - m * d‖ ≤ ‖m‖ / 2 * ‖d‖) :
    ‖m‖ / 2 * ‖d‖ ≤ ‖a‖ ∧ ‖a‖ ≤ 3 * ‖m‖ / 2 * ‖d‖ := by
  have h1 : ‖m * d‖ = ‖m‖ * ‖d‖ := norm_mul _ _
  constructor
  · have := norm_sub_norm_le (m * d) (m * d - a)
    have e : m * d - (m * d - a) = a := by ring
    rw [e, norm_sub_rev (m * d) a, h1] at this
    linarith
  · have := norm_le_norm_add_norm_sub' a (m * d)
    rw [h1] at this
    linarith

/-! ## Lemma 16.1 -/

/-- The closed `r`-neighborhood of the path `x([0, s₁])`. -/
def pathNhd (x : ℝ → ℂ) (s₁ r : ℝ) : Set ℂ := {y | ∃ s ∈ Icc (0 : ℝ) s₁, ‖y - x s‖ ≤ r}

/-- The open `r`-neighborhood of the path `x([0, s₁])`. -/
def pathNhd' (x : ℝ → ℂ) (s₁ r : ℝ) : Set ℂ := {y | ∃ s ∈ Icc (0 : ℝ) s₁, ‖y - x s‖ < r}

/-- One step of the flow, to second order. -/
lemma flow_step {x : ℝ → ℂ} {g : ℂ → ℂ} {s₁ ϱ Cg t h : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hx : ∀ s ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt x (g (x s)) (Icc 0 s₁) s)
    (hNU : pathNhd x s₁ (2 * ϱ) ⊆ U) (hg : DifferentiableOn ℂ g U) (hϱ : 0 < ϱ)
    (hC1 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖g y‖ ≤ Cg)
    (hC2 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖deriv g y‖ ≤ Cg)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ s₁) :
    ‖x (t + h) - x t - h * g (x t)‖ ≤ Cg ^ 2 * h ^ 2 := by
  have hsub : Icc t (t + h) ⊆ Icc 0 s₁ := Icc_subset_Icc ht hth
  have hon : ∀ s ∈ Icc (0 : ℝ) s₁, x s ∈ pathNhd x s₁ (2 * ϱ) := fun s hs =>
    ⟨s, hs, by simp; positivity⟩
  have hx' : ∀ s ∈ Icc t (t + h), HasDerivWithinAt x (g (x s)) (Icc t (t + h)) s :=
    fun s hs => (hx s (hsub hs)).mono hsub
  have hC0 : 0 ≤ Cg := (norm_nonneg _).trans (hC1 _ (hon t (hsub ⟨le_rfl, by linarith⟩)))
  have hgx : ∀ s ∈ Icc t (t + h), HasDerivWithinAt (fun s => g (x s)) (deriv g (x s) * g (x s))
      (Icc t (t + h)) s := by
    intro s hs
    have h1 : HasDerivAt g (deriv g (x s)) (x s) :=
      (hg.differentiableAt (hU.mem_nhds (hNU (hon s (hsub hs))))).hasDerivAt
    exact h1.comp_hasDerivWithinAt s (hx' s hs)
  have hconv : Convex ℝ (Icc t (t + h)) := convex_Icc t (t + h)
  have hl : t ∈ Icc t (t + h) := ⟨le_rfl, by linarith⟩
  have hr : t + h ∈ Icc t (t + h) := ⟨by linarith, le_rfl⟩
  have h2 : ∀ s ∈ Icc t (t + h), ‖g (x s) - g (x t)‖ ≤ Cg ^ 2 * h := by
    intro s hs
    have : ‖g (x s) - g (x t)‖ ≤ Cg ^ 2 * ‖s - t‖ :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun s => g (x s)) hgx (fun s hs => by
      rw [norm_mul, sq]
      exact mul_le_mul (hC2 _ (hon s (hsub hs))) (hC1 _ (hon s (hsub hs))) (norm_nonneg _) hC0) hl hs
    have h0 : ‖s - t‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]
    exact this.trans (mul_le_mul_of_nonneg_left h0 (sq_nonneg Cg))
  have h3 : ∀ s ∈ Icc t (t + h), HasDerivWithinAt (fun s : ℝ => x s - s * g (x t))
      (g (x s) - g (x t)) (Icc t (t + h)) s := by
    intro s hs
    have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (g (x t))
    simpa using (hx' s hs).fun_sub this.hasDerivWithinAt
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le h3 h2 hl hr
  rw [show t + h - t = h by ring, Real.norm_of_nonneg hh] at this
  calc _ = ‖x (t + h) - ((t + h : ℝ) : ℂ) * g (x t) - (x t - (t : ℂ) * g (x t))‖ := by
        congr 1; push_cast; ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **Lemma 16.1(a)** of [Jas26b]. `N` may be any real number `≥ 1` (it is `1/λ` in Lemma 16.2). The
functions are holomorphic on an open set `U` that contains the closed neighborhood `N_{2ϱ}`. Since the
bound is below `ϱ`, it contains the statement that all the iterates stay in `N_{2ϱ}`. -/
theorem lemma_16_1a {x : ℝ → ℂ} {g G : ℂ → ℂ} {s₁ ϱ Cg η d₀ N : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hs₁' : s₁ ≤ 1) (hN : 1 ≤ N)
    (hx : ∀ s ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt x (g (x s)) (Icc 0 s₁) s)
    (hNU : pathNhd x s₁ (2 * ϱ) ⊆ U) (hg : DifferentiableOn ℂ g U) (hCg : 1 ≤ Cg)
    (hC1 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖g y‖ ≤ Cg)
    (hC2 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖deriv g y‖ ≤ Cg) (hη : 0 ≤ η)
    (hG : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖G y - y - g y / N‖ ≤ η / N)
    {y₀ : ℂ} (hd : ‖y₀ - x 0‖ ≤ d₀) (hsmall : Real.exp Cg * (d₀ + η + Cg ^ 2 / N) < ϱ)
    (m : ℕ) (hm : m ≤ N * s₁) :
    ‖G^[m] y₀ - x (m / N)‖ ≤ Real.exp Cg * (d₀ + η + Cg ^ 2 / N) := by
  have hN0 : 0 < N := by linarith
  have hd0 : 0 ≤ d₀ := (norm_nonneg _).trans hd
  have hCg0 : 0 ≤ Cg := by linarith
  have hE0 : 0 ≤ Real.exp Cg * (d₀ + η + Cg ^ 2 / N) := by positivity
  have hϱ : 0 < ϱ := hE0.trans_lt hsmall
  have key : ∀ m : ℕ, (m : ℝ) ≤ N * s₁ →
      ‖G^[m] y₀ - x (m / N)‖ ≤ Real.exp (Cg * (m / N)) * (d₀ + m / N * (η + Cg ^ 2 / N)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hd
    | succ m ih =>
      intro hm1
      push_cast at hm1
      have hm0 : (m : ℝ) ≤ N * s₁ := by linarith
      have IH := ih hm0
      set t : ℝ := m / N with ht
      have ht0 : 0 ≤ t := by positivity
      have hth : t + 1 / N ≤ s₁ := by
        rw [ht, ← add_div, div_le_iff₀ hN0]; linarith
      have hNi : 0 < 1 / N := by positivity
      have hts : t ∈ Icc (0 : ℝ) s₁ := ⟨ht0, by linarith⟩
      have ht1 : t ≤ 1 := hts.2.trans hs₁'
      set y := G^[m] y₀ with hy
      have hb : Real.exp (Cg * t) * (d₀ + t * (η + Cg ^ 2 / N))
          ≤ Real.exp Cg * (d₀ + η + Cg ^ 2 / N) := by
        have h1 : Real.exp (Cg * t) ≤ Real.exp Cg := Real.exp_le_exp.2 (by nlinarith)
        have h2 : t * (η + Cg ^ 2 / N) ≤ 1 * (η + Cg ^ 2 / N) :=
          mul_le_mul_of_nonneg_right ht1 (by positivity)
        have : 0 ≤ t * (η + Cg ^ 2 / N) := by positivity
        exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      have hyϱ : ‖y - x t‖ < ϱ := IH.trans_lt (hb.trans_lt hsmall)
      have hyN : y ∈ pathNhd x s₁ (2 * ϱ) := ⟨t, hts, by linarith⟩
      have hball : ball (x t) (2 * ϱ) ⊆ pathNhd x s₁ (2 * ϱ) := fun z hz =>
        ⟨t, hts, by rw [mem_ball, dist_eq_norm] at hz; exact hz.le⟩
      have hgl : ‖g y - g (x t)‖ ≤ Cg * ‖y - x t‖ := by
        refine (convex_ball (x t) (2 * ϱ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := deriv g) (fun z hz => ?_) (fun z hz => hC2 z (hball hz)) (mem_ball_self (by positivity))
          (by rw [mem_ball, dist_eq_norm]; linarith)
        exact ((hg.differentiableAt (hU.mem_nhds (hNU (hball hz)))).hasDerivAt).hasDerivWithinAt
      have hstep := flow_step hU hx hNU hg hϱ hC1 hC2 ht0 (h := 1 / N) (by positivity) hth
      have hGy := hG y hyN
      rw [Function.iterate_succ_apply', ← hy]
      have et : ((m + 1 : ℕ) : ℝ) / N = t + 1 / N := by rw [ht]; push_cast; ring
      rw [et]
      have e : G y - x (t + 1 / N) = (G y - y - g y / N) + (y - x t) + (g y - g (x t)) / N
          - (x (t + 1 / N) - x t - ((1 / N : ℝ) : ℂ) * g (x t)) := by push_cast; ring
      have h1 : ‖G y - x (t + 1 / N)‖ ≤ (1 + Cg / N) * ‖y - x t‖ + 1 / N * (η + Cg ^ 2 / N) := by
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h2 := norm_add₃_le (a := G y - y - g y / N) (b := y - x t) (c := (g y - g (x t)) / N)
        have h3 : ‖(g y - g (x t)) / (N : ℂ)‖ ≤ Cg * ‖y - x t‖ / N := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
          exact div_le_div_of_nonneg_right hgl hN0.le
        calc _ ≤ (η / N + ‖y - x t‖ + Cg * ‖y - x t‖ / N) + Cg ^ 2 * (1 / N) ^ 2 := by linarith
          _ = _ := by field_simp; ring
      have h4 : 1 + Cg / N ≤ Real.exp (Cg / N) := by linarith [Real.add_one_le_exp (Cg / N)]
      have h5 : Real.exp (Cg * (t + 1 / N)) = Real.exp (Cg * t) * Real.exp (Cg / N) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : (1 : ℝ) ≤ Real.exp (Cg * (t + 1 / N)) := Real.one_le_exp (by positivity)
      calc _ ≤ _ := h1
        _ ≤ Real.exp (Cg / N) * (Real.exp (Cg * t) * (d₀ + t * (η + Cg ^ 2 / N)))
            + Real.exp (Cg * (t + 1 / N)) * (1 / N * (η + Cg ^ 2 / N)) := by
            refine add_le_add (mul_le_mul h4 IH (norm_nonneg _) (by positivity)) ?_
            exact le_mul_of_one_le_left (by positivity) h6
        _ = _ := by rw [h5]; ring
  refine (key m hm).trans ?_
  have ht1 : (m : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; nlinarith
  have ht0 : 0 ≤ (m : ℝ) / N := by positivity
  have h1 : Real.exp (Cg * (m / N)) ≤ Real.exp Cg := Real.exp_le_exp.2 (by nlinarith)
  have h2 : (m : ℝ) / N * (η + Cg ^ 2 / N) ≤ 1 * (η + Cg ^ 2 / N) :=
    mul_le_mul_of_nonneg_right ht1 (by positivity)
  exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)

/-- **Lemma 16.1(b)** of [Jas26b]. -/
theorem lemma_16_1b {x : ℝ → ℂ} {g G : ℂ → ℂ} {s₁ ϱ Cg η N : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hN : 1 ≤ N) (hNU : pathNhd x s₁ (2 * ϱ) ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hGd : DifferentiableOn ℂ G U) (hCg : 1 ≤ Cg)
    (hC1 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖g y‖ ≤ Cg)
    (hC2 : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖deriv g y‖ ≤ Cg) (hη : 0 ≤ η)
    (hG : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖G y - y - g y / N‖ ≤ η / N)
    (hsmall : (Cg + η) / N < ϱ / 4) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (pathNhd' x s₁ ϱ) ∧ ∀ y ∈ pathNhd' x s₁ ϱ,
      H y ∈ pathNhd x s₁ (2 * ϱ) ∧ G (H y) = y ∧
        ‖H y - y + g y / N‖ ≤ (η + 2 * Cg * (Cg + η) / N) / N := by
  have hN0 : 0 < N := by linarith
  set κ := (Cg + η) / N with hκ
  have hκ0 : 0 < κ := by positivity
  have hϱ : 0 < ϱ := by linarith
  have hnear : ∀ y ∈ pathNhd' x s₁ ϱ, closedBall y ϱ ⊆ pathNhd x s₁ (2 * ϱ) := by
    rintro y ⟨s, hs, hy⟩ z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨s, hs, ?_⟩
    calc ‖z - x s‖ = ‖(z - y) + (y - x s)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hdisp : ∀ y ∈ pathNhd x s₁ (2 * ϱ), ‖G y - y‖ ≤ κ := by
    intro y hy
    calc ‖G y - y‖ = ‖(G y - y - g y / N) + g y / N‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ η / N + Cg / N := by
          refine add_le_add (hG y hy) ?_
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
          exact div_le_div_of_nonneg_right (hC1 y hy) hN0.le
      _ = κ := by rw [hκ]; ring
  have hGat : ∀ y ∈ pathNhd' x s₁ ϱ, ∀ z ∈ closedBall y (ϱ / 2), HasDerivAt G (deriv G z) z ∧
      ‖deriv G z - 1‖ ≤ 1 / 2 := by
    intro y hy z hz
    have hzU : closedBall z (ϱ / 2) ⊆ pathNhd x s₁ (2 * ϱ) :=
      (closedBall_subset_closedBall' (by rw [mem_closedBall] at hz; linarith)).trans (hnear y hy)
    have hz1 : DifferentiableAt ℂ G z :=
      hGd.differentiableAt (hU.mem_nhds (hNU (hzU (mem_closedBall_self (by positivity)))))
    refine ⟨hz1.hasDerivAt, ?_⟩
    have h1 := cauchy hU (hGd.sub differentiableOn_id) (r := ϱ / 2) (M := κ) (by positivity)
      (hzU.trans hNU) (fun w hw => hdisp w (hzU hw))
    have h2 : deriv (G - id) z = deriv G z - 1 := by
      rw [deriv_sub hz1 differentiableAt_id]; simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have hinc : ∀ y ∈ pathNhd' x s₁ ϱ, ∀ a ∈ closedBall y (ϱ / 2), ∀ b ∈ closedBall y (ϱ / 2),
      ‖G a - G b - 1 * (a - b)‖ ≤ ‖(1 : ℂ)‖ / 2 * ‖a - b‖ := by
    intro y hy a ha b hb
    have := incr (convex_closedBall y (ϱ / 2)) (fun z hz => (hGat y hy z hz).1)
      (fun z hz => (hGat y hy z hz).2) ha hb
    simpa using this
  have hex : ∀ y ∈ pathNhd' x s₁ ϱ, ∃ z ∈ closedBall y (2 * κ), G z = y := by
    intro y hy
    have hsub : closedBall y (2 * κ) ⊆ closedBall y (ϱ / 2) :=
      closedBall_subset_closedBall (by linarith)
    refine solve (m := 1) (by positivity) one_ne_zero
      (fun a ha b hb => hinc y hy a (hsub ha) b (hsub hb)) ?_
    have := hdisp y (hnear y hy (mem_closedBall_self hϱ.le))
    simp only [norm_one]; linarith
  choose! H hH1 hH2 using hex
  have hopen : IsOpen (pathNhd' x s₁ ϱ) := by
    have : pathNhd' x s₁ ϱ = ⋃ s ∈ Icc (0 : ℝ) s₁, ball (x s) ϱ := by
      ext y; simp [pathNhd', dist_eq_norm]
    rw [this]; exact isOpen_biUnion fun _ _ => isOpen_ball
  have hHs : ∀ y ∈ pathNhd' x s₁ ϱ, H y ∈ closedBall y (ϱ / 2) := fun y hy =>
    closedBall_subset_closedBall (by linarith) (hH1 y hy)
  refine ⟨H, ?_, fun y hy => ⟨hnear y hy (closedBall_subset_closedBall (by linarith) (hH1 y hy)),
    hH2 y hy, ?_⟩⟩
  · intro y hy
    obtain ⟨hd1, hd2⟩ := hGat y hy (H y) (hHs y hy)
    have hne : deriv G (H y) ≠ 0 := by
      intro h0; rw [h0] at hd2; norm_num at hd2
    have hcont : ContinuousAt H y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hgap : 0 < ϱ / 2 - 2 * κ := by linarith
      obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hopen y hy
      refine ⟨min δ (min (ϱ / 2 - 2 * κ) (ε / 2)), by positivity, fun {z} hz => ?_⟩
      have hz1 : z ∈ pathNhd' x s₁ ϱ := hδ' (hz.trans_le (min_le_left _ _))
      have hz2 : dist z y < ϱ / 2 - 2 * κ :=
        hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hz3 : dist z y < ε / 2 := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hz4 : H z ∈ closedBall y (ϱ / 2) := by
        have := hH1 z hz1
        rw [mem_closedBall] at this ⊢
        linarith [dist_triangle (H z) z y]
      have := (lips (hinc y hy _ hz4 _ (hHs y hy))).1
      rw [hH2 z hz1, hH2 y hy, norm_one] at this
      rw [dist_eq_norm] at hz3 ⊢
      linarith
    have := HasDerivAt.of_local_left_inverse hcont hd1 hne
      (by filter_upwards [hopen.mem_nhds hy] with z hz using hH2 z hz)
    exact this.differentiableAt.differentiableWithinAt
  · have hHN := hnear y hy (closedBall_subset_closedBall (by linarith) (hH1 y hy))
    have h1 := hG (H y) hHN
    rw [hH2 y hy] at h1
    have h2 : ‖g (H y) - g y‖ ≤ Cg * (2 * κ) := by
      have h3 := (convex_closedBall y ϱ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := deriv g) (f := g) (C := Cg) (fun z hz =>
          ((hg.differentiableAt (hU.mem_nhds (hNU (hnear y hy hz)))).hasDerivAt).hasDerivWithinAt)
        (fun z hz => hC2 z (hnear y hy hz)) (mem_closedBall_self hϱ.le)
        (closedBall_subset_closedBall (by linarith) (hH1 y hy))
      have h4 := hH1 y hy
      rw [mem_closedBall, dist_eq_norm] at h4
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have e : H y - y + g y / N = -(y - H y - g (H y) / N) - (g (H y) - g y) / N := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    calc _ ≤ η / N + Cg * (2 * κ) / N := add_le_add h1 (div_le_div_of_nonneg_right h2 hN0.le)
      _ = _ := by rw [hκ]; ring

/-! ## Lemma 16.6 -/

/-- The density of the form `ω = (F'(z) + 1) / (2 (F(z) - z)) dz` of (16.4). -/
noncomputable def om (F : ℂ → ℂ) (z : ℂ) : ℂ := (deriv F z + 1) / (2 * (F z - z))

lemma om_diffOn {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (h0 : ∀ z ∈ U, F z ≠ z) : DifferentiableOn ℂ (om F) U := by
  unfold om
  exact ((hF.deriv hU).add_const 1).div ((hF.sub differentiableOn_id).const_mul 2)
    (fun z hz => mul_ne_zero two_ne_zero (sub_ne_zero.2 (h0 z hz)))

set_option maxHeartbeats 1000000 in
/-- **Lemma 16.6** of [Jas26b], with the constant 100. -/
theorem lemma_16_6 : ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2 := by
  refine ⟨100, by norm_num, fun F x₀ ϱ η hϱ hη hF hb h0 => ?_⟩
  set Δ : ℂ → ℂ := fun z => F z - z with hΔ
  set d := Δ x₀ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 h0
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hdle : ‖d‖ ≤ η * ϱ := hb x₀ (mem_ball_self hϱ)
  have hη0 : 0 < η := by by_contra h; nlinarith
  have hdϱ : ‖d‖ ≤ ϱ / 8 := by nlinarith
  have hΔd : DifferentiableOn ℂ Δ (ball x₀ ϱ) := hF.sub differentiableOn_id
  have hΔ'd : DifferentiableOn ℂ (deriv Δ) (ball x₀ ϱ) := hΔd.deriv isOpen_ball
  have h1 : ∀ y ∈ closedBall x₀ (ϱ / 4), ‖deriv Δ y‖ ≤ 2 * η := by
    intro y hy
    have hs : closedBall y (ϱ / 2) ⊆ ball x₀ ϱ :=
      closedBall_subset_ball' (by rw [mem_closedBall] at hy; linarith)
    have := cauchy isOpen_ball hΔd (r := ϱ / 2) (by positivity) hs (fun w hw => hb w (hs hw))
    refine this.trans (le_of_eq ?_); field_simp
  have h2 : ∀ y ∈ closedBall x₀ (ϱ / 8), ‖deriv (deriv Δ) y‖ ≤ 16 * η / ϱ := by
    intro y hy
    have hs : closedBall y (ϱ / 8) ⊆ closedBall x₀ (ϱ / 4) :=
      closedBall_subset_closedBall' (by rw [mem_closedBall] at hy; linarith)
    have := cauchy isOpen_ball hΔ'd (r := ϱ / 8) (by positivity)
      (hs.trans (closedBall_subset_ball (by linarith))) (fun w hw => h1 w (hs hw))
    refine this.trans (le_of_eq ?_); field_simp; ring
  set p := deriv Δ x₀ with hp
  have hp2 : ‖p‖ ≤ 2 * η := h1 x₀ (mem_closedBall_self (by positivity))
  have hsub8 : closedBall x₀ (ϱ / 8) ⊆ ball x₀ ϱ := closedBall_subset_ball (by linarith)
  -- points of the segment
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s * d ∈ closedBall x₀ ‖d‖ := by
    intro s hs
    simp only [mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hsub : closedBall x₀ ‖d‖ ⊆ closedBall x₀ (ϱ / 8) := closedBall_subset_closedBall hdϱ
  have hder : ∀ y ∈ closedBall x₀ ‖d‖, ‖deriv Δ y - p‖ ≤ 16 * η ^ 2 := by
    intro y hy
    have := (convex_closedBall x₀ ‖d‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv Δ) (f' := deriv (deriv Δ)) (C := 16 * η / ϱ)
      (fun z hz => (hΔ'd.differentiableAt
        (isOpen_ball.mem_nhds (hsub8 (hsub hz)))).hasDerivAt.hasDerivWithinAt)
      (fun z hz => h2 z (hsub hz)) (mem_closedBall_self (norm_nonneg _)) hy
    rw [mem_closedBall, dist_eq_norm] at hy
    calc _ ≤ _ := this
      _ ≤ 16 * η / ϱ * (η * ϱ) := mul_le_mul_of_nonneg_left (hy.trans hdle) (by positivity)
      _ = _ := by field_simp
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ‖Δ (x₀ + s * d) / d - 1 - s * p‖ ≤ 16 * η ^ 2 := by
    intro s hs
    have := incr (f := Δ) (f' := deriv Δ) (convex_closedBall x₀ ‖d‖)
      (fun z hz => (hΔd.differentiableAt (isOpen_ball.mem_nhds (hsub8 (hsub hz)))).hasDerivAt)
      hder (hseg s hs) (mem_closedBall_self (norm_nonneg _))
    have e : Δ (x₀ + s * d) / d - 1 - s * p
        = (Δ (x₀ + s * d) - Δ x₀ - p * (x₀ + s * d - x₀)) / d := by
      rw [← hd]; field_simp; ring
    rw [e, norm_div, div_le_iff₀ hdn]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := hseg s hs
    rwa [mem_closedBall, dist_eq_norm] at this
  have hη2 : 16 * η ^ 2 ≤ 1 / 4 := by nlinarith
  have hsp : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * p‖ ≤ 1 / 4 := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ _ := by linarith
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖Δ (x₀ + s * d) / d‖ := by
    intro s hs
    have h3 := hval s hs
    have h4 := hsp s hs
    have e : (1 : ℂ) = Δ (x₀ + s * d) / d - (Δ (x₀ + s * d) / d - 1 - s * p) - s * p := by ring
    have h5 : ‖(1 : ℂ)‖ ≤ ‖Δ (x₀ + s * d) / d‖ + ‖Δ (x₀ + s * d) / d - 1 - s * p‖ + ‖(s : ℂ) * p‖ := by
      calc ‖(1 : ℂ)‖ = _ := congrArg norm e
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := add_le_add_left (norm_sub_le _ _) _
    rw [norm_one] at h5; linarith
  have hΔne : ∀ s ∈ Icc (0 : ℝ) 1, Δ (x₀ + s * d) ≠ 0 := by
    intro s hs h; have := hlow s hs; rw [h] at this; norm_num at this
  have hF' : ∀ y ∈ closedBall x₀ ‖d‖, deriv F y = deriv Δ y + 1 := by
    intro y hy
    have h3 : DifferentiableAt ℂ F y := hF.differentiableAt (isOpen_ball.mem_nhds (hsub8 (hsub hy)))
    simp only [hΔ]
    rw [deriv_fun_sub h3 differentiableAt_fun_id]; simp
  have hFx : F x₀ - x₀ = d := rfl
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ‖om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀)
      - (1 + (1 / 2 - s) * p)‖ ≤ 100 * η ^ 2 := by
    intro s hs
    rw [hFx]
    set y := x₀ + (s : ℂ) * d with hy
    set A := Δ y / d with hA
    have hA0 : A ≠ 0 := div_ne_zero (hΔne s hs) hd0
    set e1 := A - 1 - s * p with he1
    set e2 := (deriv Δ y - p) / 2 with he2
    have h3 : ‖e1‖ ≤ 16 * η ^ 2 := hval s hs
    have h4 : ‖e2‖ ≤ 8 * η ^ 2 := by
      rw [he2, norm_div, div_le_iff₀ (by norm_num)]
      have := hder y (hseg s hs)
      norm_num; linarith
    have e0 : om F y * d = (1 + deriv Δ y / 2) / A := by
      have : F y - y = Δ y := rfl
      have h5 := hΔne s hs
      rw [om, hF' y (hseg s hs), this, hA]
      rw [← hy] at h5
      field_simp; ring
    have e3 : om F y * d - (1 + (1 / 2 - s) * p)
        = (e2 - e1 * (1 + (1 / 2 - s) * p) - s * (1 / 2 - s) * (p * p)) / A := by
      rw [e0, eq_div_iff hA0, sub_mul, div_mul_cancel₀ _ hA0]
      have : A = 1 + s * p + e1 := by rw [he1]; ring
      have h6 : deriv Δ y = p + 2 * e2 := by rw [he2]; ring
      rw [h6]
      linear_combination -(1 + (1 / 2 - (s : ℂ)) * p) * this
    have hs2 : ‖(1 / 2 - s : ℂ)‖ ≤ 1 := by
      have : (1 / 2 - s : ℂ) = ((1 / 2 - s : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hs3 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
    have h7 : ‖1 + (1 / 2 - (s : ℂ)) * p‖ ≤ 5 / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      have := mul_le_mul hs2 (hp2.trans (by linarith : 2 * η ≤ 1 / 4)) (norm_nonneg _) zero_le_one
      linarith
    have h8 : ‖(s : ℂ) * (1 / 2 - s) * (p * p)‖ ≤ 4 * η ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul]
      have h9 : ‖(s : ℂ)‖ * ‖(1 / 2 - s : ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (s : ℂ), norm_nonneg (1 / 2 - s : ℂ)]
      have h10 : ‖p‖ * ‖p‖ ≤ 4 * η ^ 2 := by nlinarith [norm_nonneg p]
      calc _ ≤ 1 * (4 * η ^ 2) := mul_le_mul h9 h10 (by positivity) zero_le_one
        _ = _ := by ring
    rw [e3, norm_div, div_le_iff₀ (norm_pos_iff.2 hA0)]
    have h11 : ‖e1 * (1 + (1 / 2 - (s : ℂ)) * p)‖ ≤ 16 * η ^ 2 * (5 / 4) := by
      rw [norm_mul]; exact mul_le_mul h3 h7 (norm_nonneg _) (by positivity)
    have h12 : 1 / 2 ≤ ‖A‖ := hlow s hs
    calc _ ≤ ‖e2‖ + ‖e1 * (1 + (1 / 2 - (s : ℂ)) * p)‖ + ‖(s : ℂ) * (1 / 2 - s) * (p * p)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ 50 * η ^ 2 := by nlinarith
      _ ≤ _ := by nlinarith [sq_nonneg η]
  -- integrate
  have hc1 : ContinuousOn (fun s : ℝ => om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, hFx]
    have hln : Continuous (fun s : ℝ => x₀ + (s : ℂ) * d) := by fun_prop
    set S : Set ℂ := {z | z ∈ ball x₀ ϱ ∧ F z - z ≠ 0} with hS
    have h3 : ContinuousOn (om F) S := by
      have h4 : ContinuousOn (deriv F) S := ((hF.deriv isOpen_ball).continuousOn).mono fun z hz => hz.1
      have h5 : ContinuousOn F S := hF.continuousOn.mono fun z hz => hz.1
      exact (h4.add continuousOn_const).div (continuousOn_const.mul (h5.sub continuousOn_id))
        (fun z hz => mul_ne_zero two_ne_zero hz.2)
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + (s : ℂ) * d ∈ S :=
      fun s hs => ⟨hsub8 (hsub (hseg s hs)), hΔne s hs⟩
    exact (h3.comp hln.continuousOn hm).mul continuousOn_const
  have hc2 : Continuous (fun s : ℝ => (1 + (1 / 2 - (s : ℂ)) * p)) := by fun_prop
  have hI : ∫ s in (0 : ℝ)..1, (1 + (1 / 2 - (s : ℂ)) * p) = 1 := by
    have h3 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ => (s : ℂ) + ((s : ℂ) - (s : ℂ) * s) / 2 * p) (1 + (1 / 2 - (s : ℂ)) * p) s := by
      intro s _
      have h4 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have := h4.add (((h4.sub (h4.mul h4)).div_const 2).mul_const p)
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (hc2.intervalIntegrable _ _)]
    simp
  have : segInt (om F) x₀ (F x₀) - 1 = ∫ s in (0 : ℝ)..1,
      (om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀) - (1 + (1 / 2 - (s : ℂ)) * p)) := by
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.intervalIntegrable _ _), hI]
    rfl
  rw [this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 100 * η ^ 2) (f := fun s : ℝ => om F (x₀ + s * (F x₀ - x₀)) * (F x₀ - x₀)
      - (1 + (1 / 2 - (s : ℂ)) * p)) (fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        exact hint s ⟨hs.1.le, hs.2⟩)
  simpa using this

/-! ## The functions `V`, `E`, `X`, `g_a` -/

/-- `V(x) = (e^{2πix} - 1) / (2πi)`, Section 15.7. -/
noncomputable def V (x : ℂ) : ℂ := (exp (2 * π * I * x) - 1) / (2 * π * I)

/-- `E(x) = 1 - e^{-2πix}`, Section 16.1. -/
noncomputable def E (x : ℂ) : ℂ := 1 - exp (-(2 * π * I * x))

/-- `(e^a - 1)/a`, with the value 1 at 0. -/
noncomputable def hq (a : ℂ) : ℂ := dslope exp 0 a

lemma tpi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma hq_mul (a : ℂ) : a * hq a = exp a - 1 := by
  have := sub_smul_dslope exp 0 a
  simpa [hq] using this

lemma hq_zero : hq 0 = 1 := by simp [hq]

lemma hq_diff : Differentiable ℂ hq := by
  intro a
  have : DifferentiableOn ℂ (dslope exp 0) univ :=
    (Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact (this a (mem_univ a)).differentiableAt univ_mem

lemma hq_ne {a : ℂ} (ha : ‖a‖ < 2 * π) : hq a ≠ 0 := by
  intro h
  have h1 := hq_mul a
  rw [h, mul_zero] at h1
  have h2 : exp a = 1 := by linear_combination -h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have h3 : ‖a‖ = |(n : ℝ)| * (2 * π) := by
    rw [hn, norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos]
  have h4 : |(n : ℝ)| < 1 := by
    rw [h3] at ha
    by_contra h5
    push Not at h5
    nlinarith [Real.pi_pos]
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h5] at h
  simp [hq_zero] at h

/-- A continuous function with `exp f = 1` on a connected set is constant. -/
lemma const_of_exp {α : Type*} [TopologicalSpace α] {f : α → ℂ} {U : Set α} (hU : IsPreconnected U)
    (hf : ContinuousOn f U) (h1 : ∀ s ∈ U, exp (f s) = 1) {s t : α} (hs : s ∈ U) (ht : t ∈ U) :
    f s = f t := by
  have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
    NormedSpace.discreteTopology_zmultiples _
  refine hU.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ)) ⟨hd⟩ hf
    (fun z hz => ?_) hs ht
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 z hz)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn]; simp⟩

lemma exists_ell : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 (2 * π)) ∧ l 0 = 0 ∧
    ∀ a ∈ ball (0 : ℂ) (2 * π), exp (l a) = hq a := by
  have hne : ∀ a ∈ ball (0 : ℂ) (2 * π), hq a ≠ 0 := fun a ha => hq_ne (by simpa using ha)
  obtain ⟨P, hP⟩ := exists_primitive (convex_ball (0 : ℂ) (2 * π)) isOpen_ball
    (φ := fun a => deriv hq a / hq a) ((hq_diff.differentiableOn.deriv isOpen_ball).div
      hq_diff.differentiableOn hne)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * π) := mem_ball_self (by positivity)
  refine ⟨fun a => P a - P 0, fun a ha => ((hP a ha).sub_const _).differentiableAt.differentiableWithinAt,
    by simp, fun a ha => ?_⟩
  have hd : ∀ a ∈ ball (0 : ℂ) (2 * π),
      HasDerivWithinAt (fun a => exp (-(P a - P 0)) * hq a) 0 (ball 0 (2 * π)) a := by
    intro a ha
    have h1 := (((hP a ha).sub_const (P 0)).neg.cexp).mul (hq_diff a).hasDerivAt
    have h2 := hne a ha
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp; ring
  have h3 := (convex_ball (0 : ℂ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ => by simp) h0 ha
  have h4 : exp (-(P a - P 0)) * hq a = 1 := by
    have h5 : exp (-(P a - P 0)) * hq a - exp (-(P 0 - P 0)) * hq 0 = 0 := by simpa using h3
    simp only [sub_self, neg_zero, Complex.exp_zero, hq_zero, mul_one] at h5
    exact sub_eq_zero.1 h5
  have h6 : exp (P a - P 0) * exp (-(P a - P 0)) = 1 := by rw [← Complex.exp_add]; simp
  calc exp (P a - P 0) = exp (P a - P 0) * (exp (-(P a - P 0)) * hq a) := by rw [h4, mul_one]
    _ = _ := by rw [← mul_assoc, h6, one_mul]

/-- The branch of `log((e^a - 1)/a)` on `|a| < 2π` that vanishes at 0. -/
noncomputable def ell : ℂ → ℂ := Classical.choose exists_ell

lemma ell_diff : DifferentiableOn ℂ ell (ball 0 (2 * π)) := (Classical.choose_spec exists_ell).1
lemma ell_zero : ell 0 = 0 := (Classical.choose_spec exists_ell).2.1
lemma exp_ell {a : ℂ} (ha : ‖a‖ < 2 * π) : exp (ell a) = hq a :=
  (Classical.choose_spec exists_ell).2.2 a (by simpa using ha)

/-- The function `X(a) = -(1/(2πi)) log(1 - e^a)` on the universal covering `𝒜` of `0 < |a| < 2π`. The
covering is realized as the half-plane `Re σ < log 2π`, with `a = e^σ`; the interval `(-2π, 0)` is
lifted to the line `Im σ = π`, where the logarithm is real (`X_real`). Since `1 - e^a = -a (e^a-1)/a`,
the logarithm is `σ - iπ + log((e^a-1)/a)`. -/
noncomputable def X (σ : ℂ) : ℂ := -(1 / (2 * π * I)) * (σ - π * I + ell (exp σ))

/-- The half-plane `Re σ < log 2π`. -/
def cover : Set ℂ := {σ | σ.re < Real.log (2 * π)}

lemma isOpen_cover : IsOpen cover := isOpen_lt continuous_re continuous_const

lemma norm_exp_lt {σ : ℂ} (hσ : σ ∈ cover) : ‖exp σ‖ < 2 * π := by
  rw [Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt (by positivity)).1 hσ

lemma X_contOn : ContinuousOn X cover := by
  have h : ContinuousOn (fun σ => ell (exp σ)) cover :=
    ell_diff.continuousOn.comp Complex.continuous_exp.continuousOn
      (fun σ hσ => by simpa using norm_exp_lt hσ)
  unfold X
  exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add h)

lemma exp_X {σ : ℂ} (hσ : σ ∈ cover) : exp (-(2 * π * I * X σ)) = 1 - exp (exp σ) := by
  have e : -(2 * π * I * X σ) = σ - π * I + ell (exp σ) := by
    unfold X; field_simp [tpi_ne]
  rw [e, Complex.exp_add, exp_ell (norm_exp_lt hσ), Complex.exp_sub, Complex.exp_pi_mul_I]
  linear_combination -hq_mul (exp σ)

/-- `E(X(a)) = e^a`. -/
lemma E_X {σ : ℂ} (hσ : σ ∈ cover) : E (X σ) = exp (exp σ) := by
  rw [E, exp_X hσ]; ring

/-- On the lift of `(-2π, 0)` the function `X` is given by the real logarithm. -/
lemma X_real {t : ℝ} (ht : t < Real.log (2 * π)) :
    X (t + π * I) = -(1 / (2 * π * I)) * (Real.log (1 - Real.exp (-Real.exp t)) : ℝ) := by
  have hlt : ∀ s : ℝ, s < 2 * π → 0 ≤ s → ‖(-s : ℂ)‖ < 2 * π := by
    intro s hs hs0; rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0]; exact hs
  have hreal : ∀ s : ℝ, hq (-s : ℂ) = ((hq (-s : ℂ)).re : ℂ) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hq_zero]
    · have h1 := hq_mul (-s : ℂ)
      have h2 : hq (-s : ℂ) = (((Real.exp (-s) - 1) / (-s) : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff (by simpa using hs)]
        linear_combination h1
      rw [h2, Complex.ofReal_re]
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < (hq (-s : ℂ)).re := by
    intro s hs0
    rcases eq_or_lt_of_le hs0 with rfl | hs
    · simp [hq_zero]
    · have h1 := hq_mul (-s : ℂ)
      rw [hreal s] at h1
      have h2 : -s * (hq (-s : ℂ)).re = Real.exp (-s) - 1 := by exact_mod_cast h1
      have h3 : Real.exp (-s) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      nlinarith
  have key := const_of_exp (U := Ico (0 : ℝ) (2 * π))
    (f := fun s : ℝ => ell (-s) - (Real.log (hq (-s : ℂ)).re : ℂ)) isPreconnected_Ico ?_ ?_
    (s := Real.exp t) (t := 0) ⟨(Real.exp_pos t).le, (Real.lt_log_iff_exp_lt (by positivity)).1 ht⟩
    ⟨le_rfl, by positivity⟩
  · simp only [Complex.ofReal_zero, neg_zero, ell_zero, hq_zero, Complex.one_re, Real.log_one,
      sub_zero] at key
    have h1 : exp ((t : ℂ) + π * I) = -(Real.exp t : ℝ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
    have h2 : ell (-(Real.exp t : ℝ)) = (Real.log (hq (-(Real.exp t : ℝ) : ℂ)).re : ℂ) := by
      linear_combination key
    unfold X
    rw [h1, h2]
    have h3 := hq_mul (-(Real.exp t : ℝ) : ℂ)
    rw [hreal] at h3
    have h4 : -Real.exp t * (hq (-(Real.exp t : ℝ) : ℂ)).re = Real.exp (-Real.exp t) - 1 := by
      exact_mod_cast h3
    have h5 : 1 - Real.exp (-Real.exp t) = Real.exp t * (hq (-(Real.exp t : ℝ) : ℂ)).re := by linarith
    rw [h5, Real.log_mul (Real.exp_pos t).ne' (hpos _ (Real.exp_pos t).le).ne', Real.log_exp]
    push_cast; ring
  · refine ContinuousOn.sub ?_ ?_
    · refine ell_diff.continuousOn.comp (by fun_prop) (fun s hs => ?_)
      rw [mem_ball_zero_iff]; exact hlt s hs.2 hs.1
    · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ fun s hs => (hpos s hs.1).ne')
      exact (Complex.continuous_re.comp (hq_diff.continuous.comp (by fun_prop))).continuousOn
  · intro s hs
    rw [Complex.exp_sub, exp_ell (hlt s hs.2 hs.1), ← Complex.ofReal_exp, Real.exp_log (hpos s hs.1),
      ← hreal, div_self (hq_ne (hlt s hs.2 hs.1))]

/-- `a/(1 - e^a)`, with the value `-1` at 0. -/
noncomputable def kap (a : ℂ) : ℂ := -(hq a)⁻¹

/-- The field `g_a` of Section 16.4. -/
noncomputable def g (a x : ℂ) : ℂ := (kap a * exp (2 * π * I * x) - a) / (2 * π * I)

lemma kap_diffOn : DifferentiableOn ℂ kap (ball 0 (2 * π)) :=
  (hq_diff.differentiableOn.inv fun a ha => hq_ne (by simpa using ha)).neg

lemma V_cont : Continuous V := by unfold V; fun_prop

/-- `a V(X(a) + x) = g_a(x)`. -/
lemma V_X {σ : ℂ} (hσ : σ ∈ cover) (x : ℂ) : exp σ * V (X σ + x) = g (exp σ) x := by
  have h1 := exp_X hσ
  have h2 := hq_ne (norm_exp_lt hσ)
  have h3 := hq_mul (exp σ)
  have h4 : exp (2 * π * I * X σ) * exp (-(2 * π * I * X σ)) = 1 := by rw [← Complex.exp_add]; simp
  have h5 : 1 - exp (exp σ) = -(exp σ * hq (exp σ)) := by linear_combination h3
  rw [h1, h5] at h4
  have h6 : exp σ * exp (2 * π * I * X σ) = kap (exp σ) := by
    unfold kap; field_simp; linear_combination -h4
  unfold V g
  rw [mul_add, Complex.exp_add, ← h6]; ring

/-! ## The setting -/

/-- What Section 16 uses of a satellite component `H` near its root.
* `k` is the denominator of `H`.
* `F v` is the return map `f_c^n` at `c = ψ_H(e^v)`, so the multiplier is `μ = e^v`.
* `z0 v = 0` is the critical point and `zh v = z_h = f_c^h(0)`.
* `w0 s, wh s, w2h s` are the points `w_0, w_h, w_{2h}` of the cycle `W`. They are not single valued in
  `v`, so they are functions of a logarithm `s` of `v`, as in Section 15.4 (i). -/
structure Comp where
  k : ℕ
  F : ℂ → ℂ → ℂ
  z0 : ℂ → ℂ
  zh : ℂ → ℂ
  w0 : ℂ → ℂ
  wh : ℂ → ℂ
  w2h : ℂ → ℂ

namespace Comp
variable (c : Comp)

/-- The visit `u_j = u_{j,0} = z_{jn}`. -/
def u (j : ℕ) (v : ℂ) : ℂ := (c.F v)^[j] (c.z0 v)
/-- The visit `u_{j,h} = z_{jn+h}`. -/
def uh (j : ℕ) (v : ℂ) : ℂ := (c.F v)^[j] (c.zh v)
/-- The unit `e_j = u_{j,h} - u_j` of the chart at the turn `j` in the phase 0. -/
def e (j : ℕ) (v : ℂ) : ℂ := c.uh j v - c.u j v
/-- `δ_0 = w_h - w_0`. -/
def d0 (s : ℂ) : ℂ := c.wh s - c.w0 s
/-- `δ_h = w_{2h} - w_h`. -/
def dh (s : ℂ) : ℂ := c.w2h s - c.wh s
/-- The chart at the turn `j` in the phase 0. -/
def ch (j : ℕ) (v x : ℂ) : ℂ := c.u j v + c.e j v * x
/-- The displacement of the return map in the chart at the turn `j`. -/
noncomputable def D (j : ℕ) (v x : ℂ) : ℂ := (c.F v (c.ch j v x) - c.ch j v x) / c.e j v
/-- `V_0(x) = (R_0(x) - x)/(μ - 1)`, the first variation in the directed coordinate at `w_0`. -/
noncomputable def V0 (s x : ℂ) : ℂ :=
  (c.F (exp s) (c.w0 s + c.d0 s * x) - (c.w0 s + c.d0 s * x)) / (c.d0 s * (exp (exp s) - 1))

end Comp

/-- **Hypotheses of the passage estimates**, for a family `S` of components (in the paper: all satellite
components in chains). All `o(1)` terms are cutoffs. Every field is a numbered statement of [Jas26b], or
notation of its Sections 14 to 16, and all of them are NEW (Jaswal). None is proved here for the actual
quadratic family. The estimates for `w_0(s)` are assumed for every logarithm `s` of `v`; another
logarithm renames `w_0` to some `w_{mh}`, so this uses that Propositions 15.5 and 15.6 are uniform in `i`:
* `analytic`: `F`, `z_0`, `z_h` are polynomials in `z` and `c = ψ_H(e^v)`, and `ψ_H` extends to a disk of
  absolute radius about `μ = 1` (Lemma 4.1).
* `fixed`, `mult`, `d0_ne`: `w_0` is a fixed point of `F` with multiplier `μ = e^v`, and `w_h ≠ w_0`
  (Section 15.1; the definition of `W`).
* `lemma_16_4`: the points `z_0, …, z_{(J+1)n}` are distinct for `|Jv| ≤ 2π - ε`; only `e_J ≠ 0` is used.
* `prop_15_5b`: `δ_{i+h}/δ_i → 1`, at `i = 0`.
* `prop_15_6a`: `V_i → V` uniformly on `|x| ≤ A`, at `i = 0`.
* `prop_16_3`: formula (16.1) in the phases `0` and `h`. A compact subset of `𝒜` is a compact `K ⊆ cover`,
  and the point `a = Jv` of `𝒜` is `s + log J`.
PROVED where used (`Visits.passageHyp`); the labels give the origin. -/
structure PassageHyp {ι : Type*} (S : ι → Comp) (r : ℝ) : Prop where
  r_pos : 0 < r
  analytic : ∀ i, AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (S i).F p.1 p.2) (ball 0 r ×ˢ univ)
  analytic_z0 : ∀ i, AnalyticOnNhd ℂ (S i).z0 (ball 0 r)
  analytic_zh : ∀ i, AnalyticOnNhd ℂ (S i).zh (ball 0 r)
  fixed : ∀ i s, ‖exp s‖ < r → (S i).F (exp s) ((S i).w0 s) = (S i).w0 s
  mult : ∀ i s, ‖exp s‖ < r → deriv ((S i).F (exp s)) ((S i).w0 s) = exp (exp s)
  d0_ne : ∀ i s, ‖exp s‖ < r → (S i).d0 s ≠ 0
  lemma_16_4 : ∀ ε : ℝ, 0 < ε → ε < 2 * π → ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J →
    ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε → (S i).e J v ≠ 0
  prop_15_5b : ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, k₀ ≤ (S i).k → ∀ s, ‖exp s‖ ≤ η →
    ‖(S i).dh s / (S i).d0 s - 1‖ ≤ δ
  prop_15_6a : ∀ A δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ i, k₀ ≤ (S i).k → ∀ s, ‖exp s‖ ≤ η →
    ∀ x, ‖x‖ ≤ A → ‖(S i).V0 s x - V x‖ ≤ δ
  prop_16_3 : ∀ K : Set ℂ, IsCompact K → K ⊆ cover → ∀ r' : ℝ, 0 < r' → r' ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∃ k₀ J₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, s + Real.log J ∈ K →
      ∀ j : ℕ, r' * J ≤ j → j ≤ J →
        ‖((S i).u j (exp s) - (S i).w0 s) / (S i).d0 s - X (s + Real.log j)‖ ≤ δ ∧
        ‖((S i).uh j (exp s) - (S i).wh s) / (S i).dh s - X (s + Real.log j)‖ ≤ δ

end GeneralMultibrot.Passage
