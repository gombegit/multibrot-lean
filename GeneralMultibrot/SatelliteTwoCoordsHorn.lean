/- Degree-neutral horn-map comparison adapted from Kaarel Kurik,
MLC/TwoCoords.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.SatelliteTwoCoordsBranchInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.Passage
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg:CuspDegree]
/-- The estimates of Section 16 at `v = 0` with a smaller error `δ`: Lemma 16.7(a) and Proposition 16.5(a) on `|x| ≤ 4`. -/
def Fine (c : Comp) (δ : ℝ) (J : ℕ) : Prop :=
  ∀ l, J ≤ l → Est c l 0 δ ∧ ∀ x : ℂ, ‖x‖ ≤ 4 → ‖l * c.D l 0 x - g 0 x‖ ≤ δ

theorem exists_fine {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J k₀ : ℕ, ∀ i, k₀ ≤ (S i).k → Fine (S i) δ J := by
  obtain ⟨k₁, j₁, hj₁, h1⟩ := exists_est H hδ
  obtain ⟨k₂, j₂, hj₂, h2⟩ := prop_16_5a H Real.pi_pos (by linarith [Real.pi_pos]) 4 hδ
  refine ⟨max j₁ j₂, max k₁ k₂, fun i hi l hl => ?_⟩
  simp only [max_le_iff] at hi hl
  refine ⟨(h1 i hi.1 l hl.1 0 (by simp [cw_pos.le])).2, fun x hx => ?_⟩
  have := (h2 i hi.2 l hl.2 0 (by simp; linarith [Real.pi_pos])).2.2 x hx
  simpa using this

/-- A bound for `2 g₀` and its derivative on `|x| ≤ 4`. -/
noncomputable def Cg7 : ℝ := 2 * Real.exp (8 * π) + 2

lemma g0_bound {x : ℂ} (hx : ‖x‖ ≤ 4) : ‖exp (2 * π * I * x)‖ ≤ Real.exp (8 * π) ∧
    Real.exp (-(8 * π)) ≤ ‖exp (2 * π * I * x)‖ ∧ ‖g 0 x‖ ≤ Real.exp (8 * π) ∧
    Real.exp (-(8 * π)) / (2 * π) ≤ ‖g 0 x‖ := by
  have hpi := Real.pi_gt_three
  have h1 := (abs_le.1 ((abs_im_le_norm x).trans hx))
  have h2 : ‖exp (2 * π * I * x)‖ ≤ Real.exp (8 * π) := by
    rw [norm_exp_tpi, Real.exp_le_exp]; nlinarith
  have h3 : Real.exp (-(8 * π)) ≤ ‖exp (2 * π * I * x)‖ := by
    rw [norm_exp_tpi, Real.exp_le_exp]; nlinarith
  have h4 : ‖g 0 x‖ = ‖exp (2 * π * I * x)‖ / (2 * π) := by rw [g_zero, norm_div, norm_neg, norm_tpi]
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [h4, div_le_iff₀ (by positivity)]
    have := Real.exp_pos (8 * π); nlinarith
  · rw [h4]; gcongr

lemma Cg7_ge : 2 ≤ Cg7 := by unfold Cg7; linarith [Real.exp_pos (8 * π)]

lemma g0_diff : Differentiable ℂ (g 0) := by unfold g; fun_prop

lemma g0_deriv (x : ℂ) : HasDerivAt (fun x => 2 * g 0 x) (-2 * exp (2 * π * I * x)) x := by
  have h1 : (fun x => 2 * g 0 x) = fun x => 2 * (-exp (2 * π * I * x) / (2 * π * I)) := by funext x; rw [g_zero]
  rw [h1]
  have h2 : HasDerivAt (fun x : ℂ => exp (2 * π * I * x)) (exp (2 * π * I * x) * (2 * π * I)) x := by
    have h3 : HasDerivAt (fun x : ℂ => 2 * π * I * x) (2 * π * I) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π * I : ℂ)
    exact h3.cexp
  refine ((h2.neg.div_const (2 * π * I)).const_mul 2).congr_deriv ?_
  have := tpi_ne
  field_simp

/-- `2l` steps in the chart at the turn `l` follow the flow of `g₀` for the time 2. -/
lemma follow {c : Comp} {δ : ℝ} {l : ℕ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hD : ∀ x : ℂ, ‖x‖ ≤ 4 → ‖l * c.D l 0 x - g 0 x‖ ≤ δ) (hsm : Real.exp Cg7 * (2 * δ + Cg7 ^ 2 / (2 * l)) ≤ 1 / 1000)
    {X : ℝ → ℂ} (hX : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (2 * g 0 (X s)) (Icc 0 1) s)
    (hXb : ∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ 3) (m : ℕ) (hm : m ≤ 2 * l) :
    ‖(fun x => x + c.D l 0 x)^[m] (X 0) - X (m / (2 * l))‖ ≤ 1 / 1000 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hC := Cg7_ge
  have hnh : ∀ y ∈ pathNhd X 1 (2 * (1 / 8)), ‖y‖ ≤ 4 := by
    intro y hy
    obtain ⟨t, ht, h1⟩ := hy
    have := norm_le_norm_add_norm_sub' y (X t)
    have := hXb t ht
    linarith
  have := lemma_16_1a (x := X) (g := fun x => 2 * g 0 x) (G := fun x => x + c.D l 0 x) (s₁ := 1) (ϱ := 1 / 8)
    (Cg := Cg7) (η := 2 * δ) (d₀ := 0) (N := 2 * l) (U := univ) isOpen_univ le_rfl (by linarith) hX (subset_univ _)
    (g0_diff.const_mul 2).differentiableOn (by linarith)
    (fun y hy => by
      rw [norm_mul, Complex.norm_ofNat]; have := (g0_bound (hnh y hy)).2.2.1; unfold Cg7; linarith)
    (fun y hy => by
      rw [(g0_deriv y).deriv, norm_mul]
      have := (g0_bound (hnh y hy)).1
      have e : ‖(-2 : ℂ)‖ = 2 := by norm_num
      rw [e]; unfold Cg7; linarith)
    (by linarith)
    (fun y hy => by
      have h1 := hD y (hnh y hy)
      have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
      have e : y + c.D l 0 y - y - 2 * g 0 y / ((2 * l : ℝ) : ℂ) = (l * c.D l 0 y - g 0 y) / l := by
        push_cast; field_simp; ring
      rw [e, norm_div, Complex.norm_natCast, mul_div_mul_left _ _ two_ne_zero]
      exact div_le_div_of_nonneg_right h1 hl0.le)
    (y₀ := X 0) (by simp) (by rw [zero_add]; linarith) m (by rw [mul_one]; exact_mod_cast hm)
  rw [zero_add] at this
  exact this.trans hsm

/-- The sum of the step integrals along `m` steps in the chart at the turn `l`. -/
lemma sum_steps : ∃ K : ℝ, 0 < K ∧ ∀ (c : Comp) (l : ℕ) (δ : ℝ), Differentiable ℂ (c.F 0) → c.e l 0 ≠ 0 → K ≤ l →
    δ ≤ Real.exp (-(8 * π)) / (4 * π) → (∀ x : ℂ, ‖x‖ ≤ 4 → ‖l * c.D l 0 x - g 0 x‖ ≤ δ) →
    ∀ (x : ℂ) (M : ℕ), M ≤ 2 * l → (∀ m ≤ M, ‖(fun x => x + c.D l 0 x)^[m] x‖ ≤ 7 / 2) →
      ‖c.A l 0 (c.ch l 0 ((fun x => x + c.D l 0 x)^[M] x)) - c.A l 0 (c.ch l 0 x) - M‖ ≤ K / l := by
  obtain ⟨C, hC, h6⟩ := lemma_16_6
  set M₁ := Real.exp (8 * π) + 1 with hM₁
  have hM0 : 1 ≤ M₁ := by rw [hM₁]; linarith [Real.exp_pos (8 * π)]
  refine ⟨128 * C * M₁ ^ 2 + 64 * M₁, by positivity, fun c l δ hF he hl hδ hD x M hM hx => ?_⟩
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hpi := Real.pi_gt_three
  have hen := norm_pos_iff.2 he
  have hexp1 : Real.exp (-(8 * π)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hδ1 : δ ≤ 1 := hδ.trans (by rw [div_le_one (by positivity)]; linarith)
  have cp : ∀ z, c.ch l 0 ((z - c.u l 0) / c.e l 0) = z := fun z => by rw [Comp.ch]; field_simp; ring
  have cF : ∀ x, c.F 0 (c.ch l 0 x) = c.ch l 0 (x + c.D l 0 x) := fun x => by
    rw [Comp.D, Comp.ch, Comp.ch]; field_simp; ring
  have hDb : ∀ x : ℂ, ‖x‖ ≤ 4 → ‖c.D l 0 x‖ ≤ M₁ / l := fun x hx => by
    rw [le_div_iff₀ hl0]
    have h1 := norm_le_norm_add_norm_sub' (l * c.D l 0 x) (g 0 x)
    rw [norm_mul, Complex.norm_natCast] at h1
    have h2 := (g0_bound hx).2.2.1
    have h3 := hD x hx
    rw [hM₁]; linarith
  have hD0 : ∀ x : ℂ, ‖x‖ ≤ 4 → c.D l 0 x ≠ 0 := fun x hx h0 => by
    have h1 := hD x hx
    rw [h0, mul_zero, zero_sub, norm_neg] at h1
    have h2 := (g0_bound hx).2.2.2
    have h3 : Real.exp (-(8 * π)) / (4 * π) < Real.exp (-(8 * π)) / (2 * π) := by
      have := Real.exp_pos (-(8 * π)); gcongr; linarith
    linarith
  -- a primitive of `ω` on the disk `|x| < 4` of the chart
  set U : Set ℂ := ball (c.u l 0) (4 * ‖c.e l 0‖) with hU
  have hUm : ∀ x : ℂ, ‖x‖ < 4 → c.ch l 0 x ∈ U := fun x hx => by
    rw [hU, mem_ball, dist_eq_norm, Comp.ch, add_sub_cancel_left, norm_mul]; nlinarith
  have hUi : ∀ z ∈ U, ‖(z - c.u l 0) / c.e l 0‖ < 4 := fun z hz => by
    rw [hU, mem_ball, dist_eq_norm] at hz
    rw [norm_div, div_lt_iff₀ hen]; exact hz
  have hFne : ∀ z ∈ U, c.F 0 z ≠ z := fun z hz h0 => by
    refine hD0 _ (hUi z hz).le ?_
    rw [Comp.D, cp, h0, sub_self, zero_div]
  have hod := om_diffOn isOpen_ball hF.differentiableOn hFne
  obtain ⟨Φ, hΦ⟩ := exists_primitive (convex_ball _ _) isOpen_ball hod
  have hseg : ∀ z ∈ U, ∀ w ∈ U, segInt (om (c.F 0)) z w = Φ w - Φ z := fun z hz w hw =>
    segInt_eq (convex_ball _ _) hod.continuousOn hΦ hz hw
  have huU : c.u l 0 ∈ U := mem_ball_self (by positivity)
  have hA : ∀ x : ℂ, ‖x‖ < 4 → c.A l 0 (c.ch l 0 x) = Φ (c.ch l 0 x) - Φ (c.u l 0) := fun x hx =>
    hseg _ huU _ (hUm x hx)
  have hη : 8 * M₁ / l ≤ 1 / 8 := by
    rw [div_le_iff₀ hl0]
    have : 0 < 128 * C * M₁ ^ 2 := by positivity
    linarith
  -- one step
  have step : ∀ x : ℂ, ‖x‖ ≤ 7 / 2 → ‖x + c.D l 0 x‖ ≤ 7 / 2 →
      ‖Φ (c.ch l 0 (x + c.D l 0 x)) - Φ (c.ch l 0 x) - 1‖ ≤ 64 * C * M₁ ^ 2 / l ^ 2 := by
    intro x hx hx'
    have := h6 (c.F 0) (c.ch l 0 x) (‖c.e l 0‖ / 8) (8 * M₁ / l) (by positivity) hη hF.differentiableOn
      (fun z hz => ?_) (hFne _ (hUm x (by linarith)))
    · rw [cF, hseg _ (hUm x (by linarith)) _ (hUm _ (by linarith))] at this
      refine this.trans (le_of_eq ?_); field_simp; ring
    · set y := (z - c.u l 0) / c.e l 0 with hy
      have hz' : c.ch l 0 y = z := cp z
      have h1 : ‖y‖ ≤ 4 := by
        rw [mem_ball, dist_eq_norm, ← hz', Comp.ch, Comp.ch] at hz
        have e : c.u l 0 + c.e l 0 * y - (c.u l 0 + c.e l 0 * x) = c.e l 0 * (y - x) := by ring
        rw [e, norm_mul] at hz
        have h2 : ‖y - x‖ < 1 / 8 := by
          by_contra h; push Not at h; nlinarith
        have := norm_le_norm_add_norm_sub' y x; linarith
      have h2 : c.F 0 z - z = c.e l 0 * c.D l 0 y := by rw [← hz', cF, Comp.ch, Comp.ch]; ring
      rw [h2, norm_mul]
      calc _ ≤ ‖c.e l 0‖ * (M₁ / l) := mul_le_mul_of_nonneg_left (hDb y h1) hen.le
        _ = _ := by field_simp
  have total : ∀ m ≤ M, ‖Φ (c.ch l 0 ((fun x => x + c.D l 0 x)^[m] x)) - Φ (c.ch l 0 x) - m‖
      ≤ m * (64 * C * M₁ ^ 2 / l ^ 2) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := step _ (hx m (by omega)) (by have := hx (m + 1) hm; rwa [Function.iterate_succ_apply'] at this)
      rw [Function.iterate_succ_apply']
      set y := (fun x => x + c.D l 0 x)^[m] x
      have e : Φ (c.ch l 0 (y + c.D l 0 y)) - Φ (c.ch l 0 x) - ((m + 1 : ℕ) : ℂ)
          = (Φ (c.ch l 0 (y + c.D l 0 y)) - Φ (c.ch l 0 y) - 1) + (Φ (c.ch l 0 y) - Φ (c.ch l 0 x) - m) := by
        push_cast; ring
      rw [e]; refine (norm_add_le _ _).trans ?_
      push_cast; linarith
  rw [hA _ (by linarith [hx M le_rfl]), hA x (by have := hx 0 (Nat.zero_le _); simp at this; linarith)]
  have h1 := total M le_rfl
  have e : ∀ a b d : ℂ, a - d - (b - d) - M = a - b - M := fun a b d => by ring
  rw [e]
  refine h1.trans ?_
  have h2 : (M : ℝ) ≤ 2 * l := by exact_mod_cast hM
  calc (M : ℝ) * (64 * C * M₁ ^ 2 / l ^ 2) ≤ 2 * l * (64 * C * M₁ ^ 2 / l ^ 2) := by gcongr
    _ = 128 * C * M₁ ^ 2 / l := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

/-! ### The flow in the coordinate `ϖ = exp(-2πix)` -/

/-- The bound on the lift. -/
lemma path_norm {w : ℂ} (h1 : 1 / 12000 ≤ |w.im|) (h2 : ‖w‖ ≤ 4) : ‖I * Complex.log w / (2 * π)‖ ≤ 5 / 2 := by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have h3 : 1 / 12000 ≤ ‖w‖ := h1.trans (abs_im_le_norm w)
  have h4 : |Real.log ‖w‖| ≤ 12 := by
    rw [abs_le]
    have he : (12000 : ℝ) ≤ Real.exp 12 := by
      have a1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have a2 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [a2]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a1 12)
    constructor
    · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ he
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    · rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  have h5 : ‖Complex.log w‖ ≤ 12 + π := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    exact add_le_add h4 (Complex.abs_arg_le_pi w)
  have e : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [norm_div, norm_mul, norm_I, one_mul, e, div_le_iff₀ (by positivity)]
  linarith

/-- The lift of the segment `ϖ₀ + [0,2]` that passes above 0, and its ends. -/
lemma path_low {x₀ : ℂ} (hx : ‖x₀ - (-1 / 2)‖ < 1 / 200) (him : 1 / 12000 ≤ (exp (-(2 * π * I * x₀))).im)
    (hn : ‖exp (-(2 * π * I * x₀)) + 1‖ ≤ 1 / 1000) :
    ∃ X : ℝ → ℂ, X 0 = x₀ ∧ ‖X 1‖ ≤ 1 / 1000 ∧ (∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ 3) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (2 * g 0 (X s)) (Icc 0 1) s := by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set ϖ := exp (-(2 * π * I * x₀)) with hϖ
  have him' : ∀ s : ℝ, (ϖ + 2 * s).im = ϖ.im := fun s => by simp
  have hsl : ∀ s : ℝ, ϖ + 2 * s ∈ slitPlane := fun s => Or.inr (by rw [him']; linarith)
  refine ⟨fun s => I * Complex.log (ϖ + 2 * s) / (2 * π), ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · -- the start
    have hre : -1 / 2 - 1 / 200 < x₀.re ∧ x₀.re < -1 / 2 + 1 / 200 := by
      have h1 := (abs_lt.1 ((abs_re_le_norm _).trans_lt hx))
      have e : (x₀ - (-1 / 2)).re = x₀.re + 1 / 2 := by simp; norm_num
      rw [e] at h1; constructor <;> linarith [h1.1, h1.2]
    have him2 : (-(2 * π * I * x₀)).im = -(2 * π * x₀.re) := by simp
    have h3 : (-(2 * π * I * x₀)).im ≤ π := by
      rw [him2]
      by_contra h; push Not at h
      have h4 : ϖ.im = Real.exp (-(2 * π * I * x₀)).re * Real.sin (-(2 * π * x₀.re)) := by
        rw [hϖ, Complex.exp_im, him2]
      have h5 : Real.sin (-(2 * π * x₀.re)) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by linarith)
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(2 * π * I * x₀)).re).le h5
      rw [← h4] at this; linarith
    have h6 : Complex.log ϖ = -(2 * π * I * x₀) := Complex.log_exp (by rw [him2]; nlinarith) h3
    simp only [ofReal_zero, mul_zero, add_zero]
    rw [h6]; field_simp
    linear_combination (-x₀) * I_sq
  · have h1 := Complex.norm_log_one_add_half_le_self (z := ϖ + 1) (by linarith)
    have e : ϖ + 2 * (1 : ℝ) = 1 + (ϖ + 1) := by push_cast; ring
    have e2 : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    dsimp only
    rw [e, norm_div, norm_mul, norm_I, one_mul, e2, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : ‖ϖ + 2 * s‖ ≤ 4 := by
      have e : ϖ + 2 * s = (ϖ + 1) + ((2 * s - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e]; refine (norm_add_le _ _).trans ?_
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    exact (path_norm (by rw [him', abs_of_pos (by linarith)]; exact him) h1).trans (by norm_num)
  · have h1 : HasDerivAt (fun s : ℝ => ϖ + 2 * (s : ℂ)) (2 * 1) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)).const_add ϖ
    have h2 := ((h1.clog_real (hsl s)).const_mul I).div_const (2 * π : ℂ)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    have hne := slitPlane_ne_zero (hsl s)
    have h3 : exp (2 * π * I * (I * Complex.log (ϖ + 2 * s) / (2 * π))) = (ϖ + 2 * s)⁻¹ := by
      have e : 2 * π * I * (I * Complex.log (ϖ + 2 * s) / (2 * π)) = -Complex.log (ϖ + 2 * s) := by
        field_simp; linear_combination Complex.log (ϖ + 2 * s) * I_sq
      rw [e, Complex.exp_neg, Complex.exp_log hne]
    rw [g_zero, h3]
    have := I_ne_zero
    field_simp
    linear_combination I_sq

/-- The lift of the segment `ϖ₀ + [0,2]` that passes below 0, and its ends. -/
lemma path_up {x₀ : ℂ} (hx : ‖x₀ - (-1 / 2)‖ < 1 / 200) (him : (exp (-(2 * π * I * x₀))).im ≤ -(1 / 12000))
    (hn : ‖exp (-(2 * π * I * x₀)) + 1‖ ≤ 1 / 1000) :
    ∃ X : ℝ → ℂ, X 0 = x₀ ∧ ‖X 1 + 1‖ ≤ 1 / 1000 ∧ (∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ 3) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (2 * g 0 (X s)) (Icc 0 1) s := by
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set ϖ := exp (-(2 * π * I * x₀)) with hϖ
  have him' : ∀ s : ℝ, (-(ϖ + 2 * s)).im = -ϖ.im := fun s => by simp
  have hsl : ∀ s : ℝ, -(ϖ + 2 * s) ∈ slitPlane := fun s => Or.inr (by rw [him']; linarith)
  refine ⟨fun s => I * Complex.log (-(ϖ + 2 * s)) / (2 * π) - 1 / 2, ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hre : -1 / 2 - 1 / 200 < x₀.re ∧ x₀.re < -1 / 2 + 1 / 200 := by
      have h1 := (abs_lt.1 ((abs_re_le_norm _).trans_lt hx))
      have e : (x₀ - (-1 / 2)).re = x₀.re + 1 / 2 := by simp; norm_num
      rw [e] at h1; constructor <;> linarith [h1.1, h1.2]
    have him2 : (-(2 * π * I * (x₀ + 1 / 2))).im = -(2 * π * (x₀.re + 1 / 2)) := by simp
    have h5 : -ϖ = exp (-(2 * π * I * (x₀ + 1 / 2))) := by
      have : -(2 * π * I * (x₀ + 1 / 2)) = -(2 * π * I * x₀) - π * I := by ring
      rw [this, Complex.exp_sub, Complex.exp_pi_mul_I, hϖ]; ring
    have h6 : Complex.log (-ϖ) = -(2 * π * I * (x₀ + 1 / 2)) := by
      rw [h5]; exact Complex.log_exp (by rw [him2]; nlinarith) (by rw [him2]; nlinarith)
    simp only [ofReal_zero, mul_zero, add_zero]
    rw [h6]; field_simp
    linear_combination (-(2 * x₀ + 1)) * I_sq
  · have h1 := Complex.norm_log_one_add_half_le_self (z := ϖ + 1) (by linarith)
    have e : -(ϖ + 2 * (1 : ℝ)) = -(1 + (ϖ + 1)) := by push_cast; ring
    have e2 : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    set w := 1 + (ϖ + 1) with hw
    have hwim : w.im < 0 := by simp [hw]; linarith
    have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    have h7 : Complex.log (-w) = Complex.log w + π * I := by
      have h8 : -w = exp (Complex.log w + π * I) := by
        rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_pi_mul_I]; ring
      have h9 : (Complex.log w + π * I).im = arg w + π := by simp [Complex.log_im]
      have h10 := Complex.arg_neg_iff.2 hwim
      have h11 := Complex.neg_pi_lt_arg w
      conv_lhs => rw [h8]
      exact Complex.log_exp (by rw [h9]; linarith) (by rw [h9]; linarith)
    have e3 : I * Complex.log (-w) / (2 * π) - 1 / 2 + 1 = I * Complex.log w / (2 * π) := by
      rw [h7]; field_simp; linear_combination π * I_sq
    dsimp only
    rw [e, e3, norm_div, norm_mul, norm_I, one_mul, e2, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : ‖-(ϖ + 2 * s)‖ ≤ 4 := by
      have e : ϖ + 2 * s = (ϖ + 1) + ((2 * s - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_neg, e]; refine (norm_add_le _ _).trans ?_
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    refine (norm_sub_le _ _).trans ?_
    have := path_norm (by rw [him', abs_of_pos (by linarith)]; linarith) h1
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e]; linarith
  · have h1 : HasDerivAt (fun s : ℝ => -(ϖ + 2 * (s : ℂ))) (-(2 * 1)) s :=
      (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)).const_add ϖ).fun_neg
    have h2 := (((h1.clog_real (hsl s)).const_mul I).div_const (2 * π : ℂ)).sub_const (1 / 2)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    have hne := slitPlane_ne_zero (hsl s)
    have h3 : exp (2 * π * I * (I * Complex.log (-(ϖ + 2 * s)) / (2 * π) - 1 / 2)) = -(-(ϖ + 2 * s))⁻¹ := by
      have e : 2 * π * I * (I * Complex.log (-(ϖ + 2 * s)) / (2 * π) - 1 / 2)
          = -Complex.log (-(ϖ + 2 * s)) - π * I := by
        field_simp; linear_combination Complex.log (-(ϖ + 2 * s)) * I_sq
      rw [e, Complex.exp_sub, Complex.exp_neg, Complex.exp_log hne, Complex.exp_pi_mul_I]; ring
    rw [g_zero, h3]
    have := I_ne_zero
    generalize -(ϖ + 2 * (s : ℂ)) = q at hne ⊢
    field_simp
    linear_combination (-1 : ℂ) * I_sq

/-- The error in the estimates of Section 16 that the proof of Proposition 18.7 needs; it is absolute. -/
noncomputable def δ7 : ℝ := min (1 / 100000) (min (Real.exp (-(8 * π)) / (4 * π)) (Real.exp (-Cg7) / 4000))

lemma δ7_pos : 0 < δ7 := by unfold δ7; have := Real.pi_pos; positivity

/-- **Proposition 18.7**, with `E` and `G` written out: `y ∈ E` if `F_*^j(Ψ(y)) ∈ D₀` for some `j`, and
`G(y) = y + ϕ(F_*^j(Ψ(y))) - j`. The constants `Y` and `C₇` do not depend on the component. -/
theorem prop_18_7 (C : ℝ) (j₀ J : ℕ) : ∃ Y C₇ : ℝ, 1 ≤ Y ∧ 0 < C₇ ∧ C₇ ≤ Y ∧ ∀ (R : Root) (c : Comp), Loc R c C j₀ →
    Fine c δ7 J →
    (∀ y : ℂ, Y < y.im → ∀ j : ℕ, R.F^[j] (c.psi y) ∉ R.D 0) ∧
    ∀ y : ℂ, y.im < -Y → (∃ j : ℕ, R.F^[j] (c.psi y) ∈ R.D 0) ∧
      ∀ j : ℕ, R.F^[j] (c.psi y) ∈ R.D 0 → ‖y + c.phi (R.F^[j] (c.psi y)) - j‖ ≤ C₇ / |y.im| ∧
        ‖y + c.phi (R.F^[j] (c.psi y)) - j‖ ≤ 1 := by
  obtain ⟨K, hK, hsum⟩ := sum_steps
  have hCg := Cg7_ge
  set l₁ : ℝ := 1000 * Real.exp Cg7 * Cg7 ^ 2 with hl₁
  obtain ⟨N, hN⟩ := exists_nat_gt (max l₁ K)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, (max N J) ≤ L₀ ∧ Big C j₀ L₀ := exists_big C j₀ _
  have hδ1 : δ7 ≤ 1 / 100000 := min_le_left _ _
  have hδ2 : δ7 ≤ Real.exp (-(8 * π)) / (4 * π) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ7 ≤ Real.exp (-Cg7) / 4000 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 := δ7_pos
  set C₇ := K + 6 * |C| with hC₇
  have hC₇0 : 0 < C₇ := by positivity
  refine ⟨max (max 1 L₀) C₇, C₇, (le_max_left _ _).trans (le_max_left _ _), hC₇0, le_max_right _ _, fun R c L hf => ?_⟩
  have hC := L.base.C_pos
  -- the main estimate at the turn `l`
  have main : ∀ y : ℂ, max (max 1 (L₀ : ℝ)) C₇ < |y.im| → 0 ≤ y.re → y.re < 1 → ∃ l : ℕ, |y.im| ≤ l ∧
      (0 < y.im → ∃ x, c.psi (y - l) = c.ch l 0 x ∧ ‖x + 1‖ < 1 / 200 ∧ j₀ ≤ l) ∧
      (y.im < 0 → c.psi (y - l) ∈ R.D 0 ∧ ‖(y - l) + c.phi (c.psi (y - l))‖ ≤ C₇ / l) := by
    intro y hy hre hre1
    set h := |y.im| with hh
    have hh1 : 1 < h := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hy)
    have hhL : (L₀ : ℝ) < h := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hy)
    set l := ⌈4000 * h⌉₊ with hl
    have l1 : 4000 * h ≤ l := Nat.le_ceil _
    have l2 : (l : ℝ) ≤ 8000 * h := by have := Nat.ceil_lt_add_one (a := 4000 * h) (by linarith); linarith
    have hL₀l : L₀ ≤ l := by exact_mod_cast (by linarith : (L₀ : ℝ) ≤ l)
    have hbig := hL₀.2.mono hL₀l
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.big_num hbig
    have hl0 : (0 : ℝ) < l := by linarith
    have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
    have hNl : (N : ℝ) ≤ l := by exact_mod_cast ((le_max_left N J).trans hL₀.1).trans hL₀l
    have hJl : J ≤ l := ((le_max_right N J).trans hL₀.1).trans hL₀l
    have hKl : K ≤ l := ((le_max_right l₁ K).trans hN.le).trans hNl
    have hl1l : l₁ ≤ l := ((le_max_left l₁ K).trans hN.le).trans hNl
    obtain ⟨hE, hD⟩ := hf l hJl
    have hyn : ‖y‖ ≤ l / 2000 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im y
      rw [abs_of_nonneg hre] at h1; linarith
    obtain ⟨-, ⟨x₀, p1, p2, p3⟩, p4, -⟩ := L.prop_18_4a hbig (y := y) (by linarith)
    set β := c.Bi l y with hβ
    have hx0N : x₀ ∈ Nn := mem_half (by linarith)
    set ϖ := exp (-(2 * π * I * x₀)) with hϖ
    have q1 : ‖1 + β / l + ϖ‖ ≤ δ7 := by
      have h1 := hE.Ax_est hx0N
      rw [mul_zero, norm_zero, mul_zero, zero_add] at h1
      have h2 : c.Ax l 0 x₀ = -β - 2 * l := by rw [← p3, Comp.bx, Comp.b, Comp.Ax]; ring
      have e : -c.Ax l 0 x₀ / l - E x₀ = 1 + β / l + ϖ := by rw [h2, E, hϖ]; field_simp; ring
      rwa [e] at h1
    have hCl : 4 * C / l = 4 * (C / l) := by ring
    have q2 : ‖β / l‖ ≤ 1 / 2000 + 1 / 100000 := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hl0]
      have := norm_le_norm_add_norm_sub' β y
      linarith
    have q3 : ‖ϖ + 1‖ ≤ 1 / 1000 := by
      have e : ϖ + 1 = (1 + β / l + ϖ) - β / l := by ring
      rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
    have q4 : |ϖ.im + y.im / l| ≤ 1 / 50000 := by
      have e : ϖ.im + y.im / l = (1 + β / l + ϖ).im - ((β - y) / l).im := by
        rw [Complex.div_natCast_im]; simp only [add_im, one_im, Complex.div_natCast_im, sub_im]; ring
      rw [e]
      have a1 := (abs_im_le_norm (1 + β / l + ϖ)).trans q1
      have a2 := abs_im_le_norm ((β - y) / l)
      have a3 : ‖(β - y) / l‖ ≤ 1 / 200000 := by
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ hl0]; linarith
      have := abs_sub (1 + β / l + ϖ).im ((β - y) / l).im
      linarith
    have q5 : 1 / 8000 ≤ h / l := by rw [div_le_div_iff₀ (by norm_num) hl0]; linarith
    have hsm : Real.exp Cg7 * (2 * δ7 + Cg7 ^ 2 / (2 * l)) ≤ 1 / 1000 := by
      have a0 := Real.exp_pos Cg7
      have a1 : Real.exp Cg7 * δ7 ≤ 1 / 4000 := by
        calc _ ≤ Real.exp Cg7 * (Real.exp (-Cg7) / 4000) := mul_le_mul_of_nonneg_left hδ3 a0.le
          _ = _ := by rw [Real.exp_neg]; field_simp
      have a2 : Real.exp Cg7 * (Cg7 ^ 2 / (2 * l)) ≤ 1 / 2000 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        rw [hl₁] at hl1l; linarith
      rw [mul_add]; linarith
    have hl1n : 1 ≤ l := by exact_mod_cast (by linarith : (1 : ℝ) ≤ l)
    -- the end of the `2l` steps
    have cF : ∀ m : ℕ, ∀ x, R.F^[m] (c.ch l 0 x) = c.ch l 0 ((fun x => x + c.D l 0 x)^[m] x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, ← L.F_eq, hE.F_ch]
    have hend : c.psi (y - l) = c.ch l 0 ((fun x => x + c.D l 0 x)^[2 * l] x₀) := by
      rw [← cF, ← p1, ← L.psi_iter (2 * l) (y - l)]
      congr 2; push_cast; ring
    refine ⟨l, by linarith, fun hpos => ?_, fun hneg => ?_⟩
    · have him : ϖ.im ≤ -(1 / 12000) := by
        have e : h = y.im := abs_of_pos hpos
        rw [e] at q5; have := (abs_le.1 q4).2; linarith
      obtain ⟨X, X1, X2, X3, X4⟩ := path_up p2 him q3
      have h1 := follow hl1n hδ0.le hD hsm X4 X3 (2 * l) le_rfl
      have e : ((2 * l : ℕ) : ℝ) / (2 * l) = 1 := by push_cast; field_simp
      rw [e, X1] at h1
      refine ⟨_, hend, ?_, n1⟩
      set x₁ := (fun x => x + c.D l 0 x)^[2 * l] x₀
      have e2 : x₁ + 1 = (x₁ - X 1) + (X 1 + 1) := by ring
      rw [e2]; refine (norm_add_le _ _).trans_lt ?_; linarith
    · have him : 1 / 12000 ≤ ϖ.im := by
        have e : h = -y.im := abs_of_neg hneg
        rw [e] at q5; have := (abs_le.1 q4).1
        have e2 : -y.im / l = -(y.im / l) := by ring
        rw [e2] at q5; linarith
      obtain ⟨X, X1, X2, X3, X4⟩ := path_low p2 him q3
      have h1 := follow hl1n hδ0.le hD hsm X4 X3
      have h2 := hsum c l δ7 hE.diff hE.he hKl hδ2 hD x₀ (2 * l) le_rfl (fun m hm => by
        have a1 := h1 m hm
        rw [X1] at a1
        have a2 := X3 (m / (2 * l)) ⟨by positivity, by
          rw [div_le_one (by positivity)]; exact_mod_cast hm⟩
        have a3 := norm_le_norm_add_norm_sub' ((fun x => x + c.D l 0 x)^[m] x₀) (X (m / (2 * l)))
        linarith)
      have h1 := h1 (2 * l) le_rfl
      have e : ((2 * l : ℕ) : ℝ) / (2 * l) = 1 := by push_cast; field_simp
      rw [e, X1] at h1
      rw [hend]
      set x₁ := (fun x => x + c.D l 0 x)^[2 * l] x₀
      have hx1 : ‖x₁‖ < 1 / 200 := by
        have := norm_le_norm_add_norm_sub' x₁ (X 1); linarith
      refine ⟨L.disk l n1 x₁ (by linarith), ?_⟩
      have h3 := L.prop_18_2b n1 hx1
      have h4 : c.A l 0 (c.ch l 0 x₀) = -β - 2 * l := by rw [← p3, Comp.bx, Comp.b]; ring
      have e3 : (y - l) + c.phi (c.ch l 0 x₁) = (c.phi (c.ch l 0 x₁) - l - c.A l 0 (c.ch l 0 x₁))
          + (c.A l 0 (c.ch l 0 x₁) - c.A l 0 (c.ch l 0 x₀) - ((2 * l : ℕ) : ℂ)) - (β - y) := by
        rw [h4]; push_cast; ring
      rw [e3]
      refine (norm_sub_le _ _).trans ?_
      have h5 := norm_add_le (c.phi (c.ch l 0 x₁) - l - c.A l 0 (c.ch l 0 x₁))
        (c.A l 0 (c.ch l 0 x₁) - c.A l 0 (c.ch l 0 x₀) - ((2 * l : ℕ) : ℂ))
      have e4 : C₇ / l = 2 * C / l + K / l + 4 * C / l := by rw [hC₇, abs_of_pos hC]; ring
      rw [e4]; linarith
  -- `F^j(Ψ(y)) = Ψ(y - j)`
  have back : ∀ (y : ℂ) (j : ℕ), R.F^[j] (c.psi y) = c.psi (y - j) := fun y j => by
    rw [← L.psi_iter j (y - j), sub_add_cancel]
  -- the reduced point
  have red : ∀ y : ℂ, 0 ≤ (y - (⌊y.re⌋ : ℂ)).re ∧ (y - (⌊y.re⌋ : ℂ)).re < 1 ∧ (y - (⌊y.re⌋ : ℂ)).im = y.im := fun y => by
    have e : (y - (⌊y.re⌋ : ℂ)).re = y.re - (⌊y.re⌋ : ℝ) := by rw [sub_re, Complex.intCast_re]
    refine ⟨?_, ?_, by simp⟩
    · rw [e]; linarith [Int.floor_le y.re]
    · rw [e]; linarith [Int.lt_floor_add_one y.re]
  constructor
  · intro y hy j hj
    have hy0 : 0 < y.im := lt_of_le_of_lt (by positivity) hy
    obtain ⟨r1, r2, r3⟩ := red y
    set y' := y - (⌊y.re⌋ : ℂ) with hy'
    obtain ⟨l, -, h1, -⟩ := main y' (by rw [r3, abs_of_pos hy0]; exact hy) r1 r2
    obtain ⟨x, h2, h3, h4⟩ := h1 (by rw [r3]; exact hy0)
    obtain ⟨D', hD', hD1, hD2⟩ := L.other
    have h5 : c.psi (y' - l) ∈ D' := by rw [h2]; exact hD2 l h4 x h3
    rw [back] at hj
    -- a common image
    obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (y - j) - a = (y' - l) - b := by
      set d : ℤ := (l : ℤ) + ⌊y.re⌋ - j with hd
      refine ⟨d.toNat, (-d).toNat, ?_⟩
      have h6 : ((d.toNat : ℤ) : ℂ) - (((-d).toNat : ℤ) : ℂ) = (d : ℂ) := by
        rw [← Int.cast_sub]; congr 1; omega
      push_cast at h6
      rw [hd] at h6 ⊢
      push_cast at h6
      rw [hy']; linear_combination -h6
    have h7 := L.mapsD.iterate a hj
    have h8 := hD1.iterate b h5
    rw [back] at h7 h8
    rw [hab] at h7
    exact disjoint_left.1 hD' h7 h8
  · intro y hy
    have hy0 : y.im < 0 := hy.trans (by
      have : (0 : ℝ) < max (max 1 (L₀ : ℝ)) C₇ := lt_of_lt_of_le hC₇0 (le_max_right _ _)
      linarith)
    obtain ⟨r1, r2, r3⟩ := red y
    set y' := y - (⌊y.re⌋ : ℂ) with hy'
    have habs : max (max 1 (L₀ : ℝ)) C₇ < |y.im| := by rw [abs_of_neg hy0]; linarith
    obtain ⟨l, h0, -, h1⟩ := main y' (by rw [r3]; exact habs) r1 r2
    obtain ⟨h2, h3⟩ := h1 (by rw [r3]; exact hy0)
    rw [r3] at h0
    have hyp : 0 < |y.im| := abs_pos.2 hy0.ne
    -- the function `w + ϕ(Ψ(w))` is invariant
    have inv : ∀ (w : ℂ) (a : ℕ), c.psi w ∈ R.D 0 → c.psi (w - a) ∈ R.D 0 ∧ (w - a) + c.phi (c.psi (w - a))
        = w + c.phi (c.psi w) := fun w a hw => by
      have := L.mapsD.iterate a hw
      rw [back] at this
      refine ⟨this, ?_⟩
      rw [← back, L.phi_iter hw]; ring
    set d : ℤ := (l : ℤ) + ⌊y.re⌋ with hd
    constructor
    · refine ⟨d.toNat, ?_⟩
      rw [back]
      have h9 := (inv (y' - l) ((d.toNat : ℤ) - d).toNat h2).1
      have e : y' - l - (((d.toNat : ℤ) - d).toNat : ℂ) = y - (d.toNat : ℂ) := by
        have h6 : (((((d.toNat : ℤ) - d).toNat : ℤ)) : ℂ) = ((d.toNat : ℤ) : ℂ) - (d : ℂ) := by
          rw [← Int.cast_sub]; congr 1; omega
        push_cast at h6
        rw [h6, hd, hy']; push_cast; ring
      rwa [e] at h9
    · intro j hj
      rw [back] at hj ⊢
      obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (y - j) - a = (y' - l) - b := by
        refine ⟨(d - j).toNat, (-(d - j)).toNat, ?_⟩
        have h6 : (((d - j).toNat : ℤ) : ℂ) - (((-(d - j)).toNat : ℤ) : ℂ) = ((d - j : ℤ) : ℂ) := by
          rw [← Int.cast_sub]; congr 1; omega
        push_cast at h6
        rw [hd] at h6 ⊢
        push_cast at h6
        rw [hy']; linear_combination -h6
      have h4 := (inv _ a hj).2
      have h5 := (inv _ b h2).2
      rw [hab, h5] at h4
      have e : y + c.phi (c.psi (y - j)) - j = (y - j) + c.phi (c.psi (y - j)) := by ring
      rw [e, ← h4]
      have h6 : C₇ / l ≤ C₇ / |y.im| := by gcongr
      refine ⟨h3.trans h6, (h3.trans h6).trans ?_⟩
      rw [div_le_one hyp]; exact ((le_max_right _ _).trans_lt habs).le

end GeneralMultibrot.SatelliteTwoCoords
