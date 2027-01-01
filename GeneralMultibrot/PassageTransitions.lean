/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 1917-2703.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.PassageCoordinates

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage
/-! ## The points given by Lemma 16.7(c) -/

namespace Comp
variable (c : Comp)

/-- The point of the chart at the turn `j` near the position 0 with `A_j = β` (Lemma 16.7(c)). -/
noncomputable def xin (j : ℕ) (β v : ℂ) : ℂ := Function.invFunOn (c.Ax j v) (ball 0 (1 / 200)) β
/-- The point of the chart at the turn `j` near the position `-1/2` with `b_j = b` (Lemma 16.7(c)). -/
noncomputable def xout (j : ℕ) (b v : ℂ) : ℂ :=
  Function.invFunOn (c.bx j v) (ball (-1 / 2) (1 / 200)) b
/-- `χ_j^+(β, v) = A_{j+1}(F(P)) - β`. -/
noncomputable def chiP (j : ℕ) (β v : ℂ) : ℂ :=
  c.A (j + 1) v (c.F v (c.ch j v (c.xin j β v))) - β
/-- `χ_j^-(b, v) = b_{j-1}(F(P)) - b`. -/
noncomputable def chiM (j : ℕ) (b v : ℂ) : ℂ :=
  c.b (j - 1) v (c.F v (c.ch j v (c.xout j b v))) - b

end Comp

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} (h : Est c j v (1 / 400))
include h

lemma xin_spec (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    c.xin j β v ∈ ball (0 : ℂ) (1 / 200) ∧ c.Ax j v (c.xin j β v) = β := by
  have := h.exists_in hj hv hβ
  exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩

lemma xout_spec (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    c.xout j β v ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧ c.bx j v (c.xout j β v) = β := by
  have := h.exists_out hj hv hβ
  exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩

lemma eq_xin (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 50))
    (hβ : ‖c.Ax j v x‖ < j / 100) : x = c.xin j (c.Ax j v x) v := by
  obtain ⟨h1, h2⟩ := h.xin_spec hj hv hβ
  exact h.Ax_inj hj hv hx (ball_subset_ball (by norm_num) h1) h2.symm

lemma eq_xout (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x : ℂ}
    (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 50)) (hβ : ‖c.bx j v x‖ < j / 100) :
    x = c.xout j (c.bx j v x) v := by
  obtain ⟨h1, h2⟩ := h.xout_spec hj hv hβ
  exact h.bx_inj hj hv hx (ball_subset_ball (by norm_num) h1) h2.symm

end Est

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

lemma ch_joint (i : ι) (j : ℕ) {v x : ℂ} (hv : ‖v‖ < r) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).ch j p.1 p.2) (v, x) := by
  have hv' : v ∈ ball (0 : ℂ) r := by simpa using hv
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).u j p.1) (v, x) :=
    DifferentiableAt.comp (g := (S i).u j) (v, x) (u_an H i j v hv').differentiableAt
      differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).e j p.1) (v, x) :=
    DifferentiableAt.comp (g := (S i).e j) (v, x) (e_an H i j v hv').differentiableAt
      differentiableAt_fst
  exact h1.add (h2.mul differentiableAt_snd)

lemma Ax_joint (i : ι) {j : ℕ} {v x : ℂ} {δ : ℝ} (hv : ‖v‖ < r) (h : Est (S i) j v δ)
    (hx : x ∈ Nn) : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).Ax j p.1 p.2) (v, x) := by
  have h1 := A_joint H i hv h (mem_image_of_mem _ hx)
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1, (S i).ch j p.1 p.2)) (v, x) :=
    differentiableAt_fst.prodMk (ch_joint H i j hv)
  exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).A j p.1 p.2)
    (f := fun p : ℂ × ℂ => (p.1, (S i).ch j p.1 p.2)) (v, x) h1 h2

omit H in
/-- The parameters and the coordinates near a given one stay in the range. -/
lemma ev_range {j : ℕ} {β v : ℂ} (hv : ‖j * v‖ < 2 * cw) (hβ : ‖β‖ < j / 100) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (β, v), ‖j * p.2‖ < 2 * cw ∧ ‖p.1‖ < j / 100 := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖j * p.2‖) (β, v) := by fun_prop
  have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖) (β, v) := by fun_prop
  exact (h1.eventually_lt continuousAt_const hv).and (h2.eventually_lt continuousAt_const hβ)

lemma xin_diff (i : ι) {j : ℕ} (hj : (0 : ℝ) < j)
    (hE : ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v (1 / 400)) {β v : ℂ}
    (hv : ‖j * v‖ < 2 * cw) (hβ : ‖β‖ < j / 100) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).xin j p.1 p.2) (β, v) := by
  obtain ⟨hvr, h⟩ := hE v hv.le
  obtain ⟨h1, h2⟩ := h.xin_spec hj hv.le hβ
  have hs : ball (0 : ℂ) (1 / 200) ⊆ ball 0 (1 / 50) := ball_subset_ball (by norm_num)
  have hN : (S i).xin j β v ∈ Nn := ball_zero_sub (ball_subset_ball (by norm_num) h1)
  have hev := ev_range hv hβ
  refine implicit (m := π * j) (G := fun q : (ℂ × ℂ) × ℂ => (S i).Ax j q.1.2 q.2 - q.1.1)
    (by positivity) ?_ ?_ ?_ ?_
  · have h3 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xin j β v) := by
      fun_prop
    have h4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).Ax j p.1 p.2)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xin j β v) (Ax_joint H i hvr h hN) h3
    exact h4.sub (by fun_prop)
  · filter_upwards [hev] with p hp
    rw [((hE p.2 hp.1.le).2.xin_spec hj hp.1.le hp.2).2, h2]; simp
  · filter_upwards [hev] with p hp
    have h3 := (hE p.2 hp.1.le).2
    have := (h3.Ax_lips hj hp.1.le (hs (h3.xin_spec hj hp.1.le hp.2).1) (hs h1)).1
    simpa using this
  · filter_upwards [isOpen_ball.mem_nhds (hs h1)] with y hy
    simpa using (h.Ax_lips hj hv.le hy (hs h1)).1

lemma xout_diff (i : ι) {j : ℕ} (hj : (0 : ℝ) < j)
    (hE : ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v (1 / 400)) {β v : ℂ}
    (hv : ‖j * v‖ < 2 * cw) (hβ : ‖β‖ < j / 100) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).xout j p.1 p.2) (β, v) := by
  obtain ⟨hvr, h⟩ := hE v hv.le
  obtain ⟨h1, h2⟩ := h.xout_spec hj hv.le hβ
  have hs : ball (-1 / 2 : ℂ) (1 / 200) ⊆ ball (-1 / 2) (1 / 50) := ball_subset_ball (by norm_num)
  have hN : (S i).xout j β v ∈ Nn := ball_half_sub (ball_subset_ball (by norm_num) h1)
  have hev := ev_range hv hβ
  refine implicit (m := π * j) (G := fun q : (ℂ × ℂ) × ℂ => (S i).bx j q.1.2 q.2 - q.1.1)
    (by positivity) ?_ ?_ ?_ ?_
  · have h3 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xout j β v) := by
      fun_prop
    have h4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).Ax j p.1 p.2)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.2, q.2)) ((β, v), (S i).xout j β v) (Ax_joint H i hvr h hN) h3
    exact (h4.neg.sub (differentiableAt_const (2 * (j : ℂ)))).sub (by fun_prop)
  · filter_upwards [hev] with p hp
    rw [((hE p.2 hp.1.le).2.xout_spec hj hp.1.le hp.2).2, h2]; simp
  · filter_upwards [hev] with p hp
    have h3 := (hE p.2 hp.1.le).2
    have := (h3.bx_lips hj hp.1.le (hs (h3.xout_spec hj hp.1.le hp.2).1) (hs h1)).1
    simpa using this
  · filter_upwards [isOpen_ball.mem_nhds (hs h1)] with y hy
    simpa using (h.bx_lips hj hv.le hy (hs h1)).1

omit H in
/-- `v' ` within `c_ω/(2j)` of `v` with `|jv| ≤ c_ω` satisfies `|jv'| ≤ 3c_ω/2`. -/
lemma near_v {j : ℕ} (hj : (0 : ℝ) < j) {v w : ℂ} (hv : ‖j * v‖ ≤ cw)
    (hw : w ∈ closedBall v (cw / (2 * j))) : ‖j * w‖ ≤ 3 / 2 * cw := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 : ‖j * (w - v)‖ ≤ cw / 2 := by
    rw [norm_mul, Complex.norm_natCast]
    calc _ ≤ (j : ℝ) * (cw / (2 * j)) := mul_le_mul_of_nonneg_left hw hj.le
      _ = _ := by field_simp
  calc ‖j * w‖ = ‖j * (w - v) + j * v‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- **Lemma 16.7(d)** of [Jas26b]. -/
theorem lemma_16_7d : ∃ C : ℝ, 0 < C ∧ ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j →
    ∀ v : ℂ, ‖j * v‖ ≤ cw →
      (∀ x ∈ Nn, DifferentiableAt ℂ (fun v => (S i).Ax j v x) v ∧
        ‖deriv (fun v => (S i).Ax j v x) v‖ ≤ C * j ^ 2 ∧
        DifferentiableAt ℂ (fun v => (S i).bx j v x) v ∧
        ‖deriv (fun v => (S i).bx j v x) v‖ ≤ C * j ^ 2) ∧
      ∀ β : ℂ, ‖β‖ < 1 / 100 * j →
        DifferentiableAt ℂ (fun v => (S i).xin j β v) v ∧
        ‖deriv (fun v => (S i).xin j β v) v‖ ≤ C * j ∧
        DifferentiableAt ℂ (fun v => (S i).xout j β v) v ∧
        ‖deriv (fun v => (S i).xout j β v) v‖ ≤ C * j := by
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  have hc := cw_pos
  set B := Real.exp (2 * π) + 2 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2 * B / cw, by positivity, k₀, j₀, fun i hi j hj v hv => ?_⟩
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj₀.trans hj
  have hE := h1 i hi j hj
  have hR : 0 < cw / (2 * j) := by positivity
  set U : Set ℂ := {w | ‖j * w‖ < 2 * cw} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUs : closedBall v (cw / (2 * j)) ⊆ U := fun w hw => by
    have h2 := near_v hjpos hv hw
    have h3 : ‖j * w‖ < 2 * cw := by linarith
    exact h3
  have hvU : v ∈ U := hUs (mem_closedBall_self hR.le)
  have hEb : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖E x‖ ≤ Real.exp (2 * π) + 1 := by
    intro x hx
    have h2 := norm_exp_le (x := -x) (by rwa [norm_neg])
    have e : (2 * π * I * -x : ℂ) = -(2 * π * I * x) := by ring
    rw [e] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  constructor
  · intro x hx
    have hd : DifferentiableOn ℂ (fun v => (S i).Ax j v x) U := fun w hw => by
      obtain ⟨h2, h3⟩ := hE w (le_of_lt hw)
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w, x)) w := by fun_prop
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).Ax j p.1 p.2) (f := fun w => (w, x)) w
        (Ax_joint H i h2 h3 hx) h4).differentiableWithinAt
    have hb : ∀ w ∈ closedBall v (cw / (2 * j)), ‖(S i).Ax j w x‖ ≤ B * j := by
      intro w hw
      have h2 := hE w (le_of_lt (hUs hw))
      have h3 := (h2.2.Ax_est hx).trans (Est.small (le_of_lt (hUs hw)))
      have h4 := norm_le_norm_add_norm_sub' (-(S i).Ax j w x / j) (E x)
      have h5 := hEb x (Nn_norm hx)
      rw [norm_div, norm_neg, Complex.norm_natCast] at h4
      rw [← div_le_iff₀ hjpos]
      linarith
    have h2 := cauchy hUo hd hR hUs hb
    have h3 : B * j / (cw / (2 * j)) = 2 * B / cw * j ^ 2 := by field_simp
    have h4 := hd.differentiableAt (hUo.mem_nhds hvU)
    have h5 : HasDerivAt (fun v => (S i).bx j v x) (-deriv (fun v => (S i).Ax j v x) v) v :=
      h4.hasDerivAt.neg.sub_const _
    refine ⟨h4, h2.trans h3.le, h5.differentiableAt, ?_⟩
    rw [h5.deriv, norm_neg]; exact h2.trans h3.le
  · intro β hβ
    have hβ' : ‖β‖ < j / 100 := by linarith
    have hpair : ∀ w : ℂ, DifferentiableAt ℂ (fun w : ℂ => (β, w)) w := fun w => by fun_prop
    have hd1 : DifferentiableOn ℂ (fun v => (S i).xin j β v) U := fun w hw =>
      (DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).xin j p.1 p.2) (f := fun w => (β, w)) w
        (xin_diff H i hjpos hE hw hβ') (hpair w)).differentiableWithinAt
    have hd2 : DifferentiableOn ℂ (fun v => (S i).xout j β v) U := fun w hw =>
      (DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).xout j p.1 p.2) (f := fun w => (β, w)) w
        (xout_diff H i hjpos hE hw hβ') (hpair w)).differentiableWithinAt
    have hb1 : ∀ w ∈ closedBall v (cw / (2 * j)), ‖(S i).xin j β w‖ ≤ B := by
      intro w hw
      have := ((hE w (le_of_lt (hUs hw))).2.xin_spec hjpos (le_of_lt (hUs hw)) hβ').1
      rw [mem_ball_zero_iff] at this
      linarith [Real.exp_pos (2 * π)]
    have hb2 : ∀ w ∈ closedBall v (cw / (2 * j)), ‖(S i).xout j β w‖ ≤ B := by
      intro w hw
      have := ((hE w (le_of_lt (hUs hw))).2.xout_spec hjpos (le_of_lt (hUs hw)) hβ').1
      have := (Nn'_sub (Nn_sub (ball_half_sub (ball_subset_ball (by norm_num) this)))).1
      linarith [Real.exp_pos (2 * π)]
    have h3 : B / (cw / (2 * j)) = 2 * B / cw * j := by field_simp
    exact ⟨hd1.differentiableAt (hUo.mem_nhds hvU), (cauchy hUo hd1 hR hUs hb1).trans h3.le,
      hd2.differentiableAt (hUo.mem_nhds hvU), (cauchy hUo hd2 hR hUs hb2).trans h3.le⟩

end

/-! ## Lemma 16.8 -/

/-- The bounds of Lemma 16.8 for a transition `χ` at the turn `j` and the parameter `v`, for the
coordinates `|β| < R`: `|χ| ≤ C/j²`, `|∂_β χ| ≤ C/j³`, `|∂_v χ| ≤ C/j`. -/
def ChiBds (χ : ℂ → ℂ → ℂ) (j : ℕ) (v : ℂ) (C R : ℝ) : Prop :=
  ∀ β : ℂ, ‖β‖ < R → ‖χ β v‖ ≤ C / j ^ 2 ∧
    DifferentiableAt ℂ (fun β => χ β v) β ∧ ‖deriv (fun β => χ β v) β‖ ≤ C / j ^ 3 ∧
    DifferentiableAt ℂ (fun v => χ β v) v ∧ ‖deriv (fun v => χ β v) v‖ ≤ C / j

/-- `χ̃`, defined by: `β + χ̃(β, v)` is the solution `β'` of `β' + χ(β', v) = β` in `|β'| < c'_ω j/2`. -/
noncomputable def chit (χ : ℂ → ℂ → ℂ) (j : ℕ) (β v : ℂ) : ℂ :=
  Function.invFunOn (fun β' => β' + χ β' v) (ball 0 (j / 200)) β - β

/-- Cauchy's estimates for a function of `(β, v)`. -/
lemma cauchy_two {χ : ℂ → ℂ → ℂ} {j : ℕ} {C R ϱ : ℝ} (hj : (0 : ℝ) < j) (hC : 0 < C) (hϱ : 0 < ϱ)
    (h1 : ∀ β v : ℂ, ‖β‖ < R → ‖j * v‖ < 7 / 4 * cw →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => χ p.1 p.2) (β, v))
    (h2 : ∀ β v : ℂ, ‖β‖ < R → ‖j * v‖ < 7 / 4 * cw → ‖χ β v‖ ≤ C / j ^ 2) {β v : ℂ}
    (hβ : ‖β‖ + ϱ < R) :
    (‖j * v‖ < 7 / 4 * cw → DifferentiableAt ℂ (fun β => χ β v) β ∧
      ‖deriv (fun β => χ β v) β‖ ≤ C / j ^ 2 / ϱ) ∧
    (‖j * v‖ ≤ cw → DifferentiableAt ℂ (fun v => χ β v) v ∧
      ‖deriv (fun v => χ β v) v‖ ≤ 2 * C / cw / j) := by
  have hc := cw_pos
  constructor
  · intro hv
    have hd : DifferentiableOn ℂ (fun β => χ β v) (ball 0 R) := fun w hw => by
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w, v)) w := by fun_prop
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => χ p.1 p.2) (f := fun w => (w, v)) w
        (h1 w v (by simpa using hw) hv) h4).differentiableWithinAt
    have hs : closedBall β ϱ ⊆ ball 0 R := closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
    exact ⟨hd.differentiableAt (isOpen_ball.mem_nhds (hs (mem_closedBall_self hϱ.le))),
      cauchy isOpen_ball hd hϱ hs fun w hw => h2 w v (by simpa using hs hw) hv⟩
  · intro hv
    have hβR : ‖β‖ < R := by linarith
    set U : Set ℂ := {w | ‖j * w‖ < 7 / 4 * cw} with hU
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hR : 0 < cw / (2 * j) := by positivity
    have hUs : closedBall v (cw / (2 * j)) ⊆ U := fun w hw => by
      have h3 := near_v hj hv hw
      have h4 : ‖j * w‖ < 7 / 4 * cw := by linarith
      exact h4
    have hd : DifferentiableOn ℂ (fun v => χ β v) U := fun w hw => by
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (β, w)) w := by fun_prop
      exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => χ p.1 p.2) (f := fun w => (β, w)) w
        (h1 β w hβR hw) h4).differentiableWithinAt
    refine ⟨hd.differentiableAt (hUo.mem_nhds (hUs (mem_closedBall_self hR.le))), ?_⟩
    refine (cauchy hUo hd hR hUs fun w hw => h2 β w hβR (hUs hw)).trans (le_of_eq ?_)
    field_simp

set_option maxHeartbeats 1000000 in
/-- The part of Lemma 16.8 that follows from the bound of `χ` by Cauchy's estimates, including (c). -/
lemma chi_bounds {χ : ℂ → ℂ → ℂ} {j : ℕ} {C : ℝ} (hC : 0 < C) (hj1 : 1 ≤ j) (hjC : 1600 * C ≤ j)
    (h1 : ∀ β v : ℂ, ‖β‖ < j / 100 → ‖j * v‖ < 7 / 4 * cw →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => χ p.1 p.2) (β, v))
    (h2 : ∀ β v : ℂ, ‖β‖ < j / 100 → ‖j * v‖ < 7 / 4 * cw → ‖χ β v‖ ≤ C / j ^ 2) {v : ℂ}
    (hv : ‖j * v‖ ≤ cw) :
    ChiBds χ j v (C * (1600 + 2 / cw)) (j / 200) ∧
    InjOn (fun β => β + χ β v) (ball 0 (j / 200)) ∧
    ball 0 (j / 400) ⊆ (fun β => β + χ β v) '' ball 0 (j / 200) ∧
    (∀ β : ℂ, ‖β‖ < j / 400 → β + chit χ j β v ∈ ball (0 : ℂ) (j / 200) ∧
      (β + chit χ j β v) + χ (β + chit χ j β v) v = β) ∧
    ChiBds (chit χ j) j v (C * (1600 + 2 / cw)) (j / 400) := by
  have hc := cw_pos
  have hj : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2 : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ hj1'
  have hsm : C / j ^ 2 ≤ j / 1600 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsm2 : C / j ^ 2 ≤ 1 / (1600 * j) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hv' : ‖j * v‖ < 7 / 4 * cw := by linarith
  -- constants
  have k0 : C / j ^ 2 ≤ C * (1600 + 2 / cw) / j ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hC.le (by
      have : 0 < 2 / cw := by positivity
      linarith)) (by positivity)
  have k1 : ∀ K : ℝ, 0 < K → K ≤ 1600 → C / j ^ 2 / (j / K) ≤ C * (1600 + 2 / cw) / j ^ 3 := by
    intro K hK hK'
    have : C / j ^ 2 / (j / K) = C * K / j ^ 3 := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
    have : 0 < 2 / cw := by positivity
    linarith
  have k2 : 2 * C / cw / j ≤ C * (1600 + 2 / cw) / j := by
    refine div_le_div_of_nonneg_right ?_ hj.le
    have : 2 * C / cw = C * (2 / cw) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hinc : ∀ w : ℂ, ‖j * w‖ < 7 / 4 * cw → ∀ a ∈ ball (0 : ℂ) (j / 200),
      ∀ b ∈ ball (0 : ℂ) (j / 200),
        ‖(a + χ a w) - (b + χ b w) - 1 * (a - b)‖ ≤ ‖(1 : ℂ)‖ / 2 * ‖a - b‖ := by
    intro w hw a ha b hb
    have h3 : ∀ β ∈ ball (0 : ℂ) (j / 200), DifferentiableAt ℂ (fun β => χ β w) β ∧
        ‖deriv (fun β => χ β w) β‖ ≤ 1 / 2 := by
      intro β hβ
      rw [mem_ball_zero_iff] at hβ
      have h4 := (cauchy_two (ϱ := j / 200) hj hC (by positivity) h1 h2 (β := β) (v := w)
        (by linarith)).1 hw
      refine ⟨h4.1, h4.2.trans ?_⟩
      rw [div_le_iff₀ (by positivity)]
      refine hsm2.trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have := incr (f := fun β => β + χ β w) (f' := fun β => 1 + deriv (fun β => χ β w) β) (m := 1)
      (κ := 1 / 2) (convex_ball (0 : ℂ) (j / 200))
      (fun β hβ => (hasDerivAt_id β).add (h3 β hβ).1.hasDerivAt)
      (fun β hβ => by simpa using (h3 β hβ).2) ha hb
    simpa using this
  have hinj : ∀ w : ℂ, ‖j * w‖ < 7 / 4 * cw → InjOn (fun β => β + χ β w) (ball 0 (j / 200)) := by
    intro w hw a ha b hb hab
    have h3 := (lips (hinc w hw a ha b hb)).1
    simp only at hab
    rw [hab, sub_self, norm_zero, norm_one] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hsol : ∀ β w : ℂ, ‖β‖ < 3 * j / 800 → ‖j * w‖ < 7 / 4 * cw →
      β + chit χ j β w ∈ ball (0 : ℂ) (j / 200) ∧
      (β + chit χ j β w) + χ (β + chit χ j β w) w = β := by
    intro β w hβ hw
    have hsub : closedBall β (2 * (C / j ^ 2)) ⊆ ball 0 (j / 200) :=
      closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
    obtain ⟨y, hy, hy'⟩ := solve (f := fun β => β + χ β w) (c := β) (m := 1) (β := β)
      (r := 2 * (C / j ^ 2)) (by positivity) one_ne_zero
      (fun a ha b hb => hinc w hw a (hsub ha) b (hsub hb)) (by
        have := h2 β w (by linarith) hw
        simpa using this)
    have hex : ∃ a ∈ ball (0 : ℂ) (j / 200), (fun β => β + χ β w) a = β := ⟨y, hsub hy, hy'⟩
    have e : β + chit χ j β w = Function.invFunOn (fun β' => β' + χ β' w) (ball 0 (j / 200)) β := by
      rw [chit]; ring
    rw [e]
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hb2 : ∀ β w : ℂ, ‖β‖ < 3 * j / 800 → ‖j * w‖ < 7 / 4 * cw → ‖chit χ j β w‖ ≤ C / j ^ 2 := by
    intro β w hβ hw
    obtain ⟨h3, h4⟩ := hsol β w hβ hw
    rw [mem_ball_zero_iff] at h3
    have h5 := h2 _ w (by linarith : ‖β + chit χ j β w‖ < j / 100) hw
    have e : chit χ j β w = -χ (β + chit χ j β w) w := by linear_combination h4
    rw [e, norm_neg]; exact h5
  have hd2 : ∀ β w : ℂ, ‖β‖ < 3 * j / 800 → ‖j * w‖ < 7 / 4 * cw →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => chit χ j p.1 p.2) (β, w) := by
    intro β w hβ hw
    obtain ⟨h3, h4⟩ := hsol β w hβ hw
    have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (β, w), ‖j * p.2‖ < 7 / 4 * cw ∧ ‖p.1‖ < 3 * j / 800 := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖j * p.2‖) (β, w) := by fun_prop
      have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖) (β, w) := by fun_prop
      exact (h1.eventually_lt continuousAt_const hw).and (h2.eventually_lt continuousAt_const hβ)
    have key : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1 + chit χ j p.1 p.2) (β, w) := by
      refine implicit (m := 1 / 2) (G := fun q : (ℂ × ℂ) × ℂ => q.2 + χ q.2 q.1.2 - q.1.1)
        (by norm_num) ?_ ?_ ?_ ?_
      · rw [mem_ball_zero_iff] at h3
        have h5 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))
            ((β, w), β + chit χ j β w) := by fun_prop
        have h6 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => χ p.1 p.2)
          (f := fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) ((β, w), β + chit χ j β w)
          (h1 _ w (by linarith) hw) h5
        exact (differentiableAt_snd.add h6).sub (by fun_prop)
      · filter_upwards [hev] with p hp
        have h5 := (hsol p.1 p.2 hp.2 hp.1).2
        linear_combination h5 - h4
      · filter_upwards [hev] with p hp
        have := (lips (hinc p.2 hp.1 _ (hsol p.1 p.2 hp.2 hp.1).1 _ h3)).1
        rw [norm_one] at this
        simpa using this
      · filter_upwards [isOpen_ball.mem_nhds h3] with y hy
        have := (lips (hinc w hw y hy _ h3)).1
        rw [norm_one] at this
        simpa using this
    have h5 := key.sub (differentiableAt_fst (𝕜 := ℂ))
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    simp
  refine ⟨fun β hβ => ?_, hinj v hv', fun β hβ => ?_, fun β hβ => hsol β v (by linarith) hv',
    fun β hβ => ?_⟩
  · have h3 := cauchy_two (ϱ := j / 200) hj hC (by positivity) h1 h2 (β := β) (v := v) (by linarith)
    exact ⟨(h2 β v (by linarith) hv').trans k0, (h3.1 hv').1,
      (h3.1 hv').2.trans (k1 200 (by norm_num) (by norm_num)), (h3.2 hv).1, (h3.2 hv).2.trans k2⟩
  · rw [mem_ball_zero_iff] at hβ
    obtain ⟨h3, h4⟩ := hsol β v (by linarith) hv'
    exact ⟨_, h3, h4⟩
  · have h3 := cauchy_two (ϱ := j / 1600) hj hC (by positivity) hd2 hb2 (β := β) (v := v)
      (by linarith)
    exact ⟨(hb2 β v (by linarith) hv').trans k0, (h3.1 hv').1,
      (h3.1 hv').2.trans (k1 1600 (by norm_num) le_rfl), (h3.2 hv).1, (h3.2 hv).2.trans k2⟩

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} {δ : ℝ} (h : Est c j v δ)
include h

lemma F_ch (x : ℂ) : c.F v (c.ch j v x) = c.ch j v (x + c.D j v x) := by
  have : c.e j v * c.D j v x = c.F v (c.ch j v x) - c.ch j v x := by
    rw [Comp.D, mul_div_cancel₀ _ h.he]
  have e : c.ch j v (x + c.D j v x) = c.ch j v x + c.e j v * c.D j v x := by
    simp only [Comp.ch]; ring
  rw [e, this]; ring

lemma u_succ : c.u (j + 1) v = c.ch j v (c.D j v 0) := by
  have := h.F_ch 0
  rw [ch_zero, zero_add] at this
  rw [← this, Comp.u, Function.iterate_succ_apply']; rfl

lemma e_succ : c.e (j + 1) v = c.e j v * (1 + c.D j v 1 - c.D j v 0) := by
  have h1 := h.F_ch 1
  have h2 : c.ch j v 1 = c.uh j v := by simp [Comp.ch, Comp.e]
  have h3 : c.uh (j + 1) v = c.F v (c.uh j v) := by
    rw [Comp.uh, Function.iterate_succ_apply']; rfl
  rw [Comp.e, h3, ← h2, h1, h.u_succ]
  simp only [Comp.ch]; ring

/-- The chart at the turn `j + 1` differs from the chart at the turn `j` by the translation `D(0)` and
the factor `1 + D(1) - D(0)` (Proposition 16.5(c)). -/
lemma ch_succ (y : ℂ) : c.ch (j + 1) v y
    = c.ch j v (c.D j v 0 + (1 + c.D j v 1 - c.D j v 0) * y) := by
  rw [Comp.ch, h.u_succ, h.e_succ]; simp only [Comp.ch]; ring

/-- One step of `F` contributes `1 + O(j⁻²)` to the integral of `ω`. -/
lemma step_int {C : ℝ} (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2) (hj : (0 : ℝ) < j) (hjC : 64 * C0 ≤ j) {x : ℂ}
    (hx : x ∈ Nn) :
    ‖segInt (om (c.F v)) (c.ch j v x) (c.F v (c.ch j v x)) - 1‖ ≤ 64 * C * C0 ^ 2 / j ^ 2 := by
  have he : 0 < ‖c.e j v‖ := norm_pos_iff.2 h.he
  have := h6 (c.F v) (c.ch j v x) (‖c.e j v‖ / 8) (8 * C0 / j) (by positivity)
    (by rw [div_le_iff₀ hj]; linarith) h.diff.differentiableOn (fun z hz => ?_) (h.ch_ne (Nn_sub hx))
  · refine this.trans (le_of_eq ?_); field_simp; ring
  · set y := (z - c.u j v) / c.e j v with hy
    have hz' : c.ch j v y = z := h.ch_pos z
    have h1 : y ∈ closedBall x (1 / 8) := by
      rw [mem_ball, dist_eq_norm, ← hz'] at hz
      have e : c.ch j v y - c.ch j v x = c.e j v * (y - x) := by simp only [Comp.ch]; ring
      rw [e, norm_mul] at hz
      rw [mem_closedBall, dist_eq_norm]
      by_contra h2
      push Not at h2
      nlinarith
    have h2 := h.hD y (by linarith [(Nn'_sub (Nn_ball hx h1)).1])
    have h3 : c.F v z - z = c.e j v * c.D j v y := by
      rw [Comp.D, hz', mul_div_cancel₀ _ h.he]
    rw [h3, norm_mul]
    calc _ ≤ ‖c.e j v‖ * (C0 / j) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by field_simp

/-- The four points of the incoming transition. -/
lemma small_D (hj : (0 : ℝ) < j) (hjC : 2000 * C0 ≤ j) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖c.D j v x‖ ≤ 1 / 2000 := by
  refine (h.hD x hx).trans ?_
  rw [div_le_iff₀ hj]; linarith

end Est

lemma mem_zero {x : ℂ} (hx : ‖x‖ < 1 / 8) : x ∈ Nn := ball_zero_sub (by simpa using hx)
lemma mem_half {x : ℂ} (hx : ‖x - (-1 / 2)‖ < 1 / 8) : x ∈ Nn :=
  ball_half_sub (by simpa [dist_eq_norm] using hx)

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} {δ δ' : ℝ}

/-- The incoming transition at one parameter: `F(P)` is in the chart at the turn `j + 1`, within `1/50` of
the position 0, and `A_{j+1}(F(P)) = A_j(P) + O(j⁻²)`. -/
lemma step_in (h : Est c j v δ) (h' : Est c (j + 1) v δ') {C : ℝ}
    (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2) (hj : (0 : ℝ) < j) (hjC : 2000 * C0 ≤ j) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) (1 / 200)) :
    (∃ y ∈ ball (0 : ℂ) (1 / 50), c.F v (c.ch j v x) = c.ch (j + 1) v y) ∧
    ‖c.A (j + 1) v (c.F v (c.ch j v x)) - c.Ax j v x‖ ≤ 128 * C * C0 ^ 2 / j ^ 2 := by
  have hx' : ‖x‖ < 1 / 200 := by simpa using hx
  have d0 := h.small_D hj hjC (x := 0) (by simp)
  have d1 := h.small_D hj hjC (x := 1) (by simp)
  have dx := h.small_D hj hjC (x := x) (by linarith)
  have hC64 : 64 * C0 ≤ j := by linarith [C0_pos]
  constructor
  · set y := (c.F v (c.ch j v x) - c.u (j + 1) v) / c.e (j + 1) v with hy
    have hy1 : c.ch (j + 1) v y = c.F v (c.ch j v x) := h'.ch_pos _
    refine ⟨y, ?_, hy1.symm⟩
    rw [h.ch_succ, h.F_ch] at hy1
    have h1 : c.D j v 0 + (1 + c.D j v 1 - c.D j v 0) * y = x + c.D j v x := by
      have := congrArg (fun z => (z - c.u j v) / c.e j v) hy1
      simpa only [h.pos_ch] using this
    have h2 : y = x + c.D j v x - c.D j v 0 - (c.D j v 1 - c.D j v 0) * y := by
      linear_combination h1
    have h3 : ‖y‖ ≤ 1 / 200 + 1 / 2000 + 1 / 2000 + (1 / 2000 + 1 / 2000) * ‖y‖ := by
      calc ‖y‖ = _ := congrArg norm h2
        _ ≤ ‖x + c.D j v x - c.D j v 0‖ + ‖(c.D j v 1 - c.D j v 0) * y‖ := norm_sub_le _ _
        _ ≤ _ := by
          refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add hx'.le dx)) d0)) ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add d1 d0)) (norm_nonneg _)
    rw [mem_ball_zero_iff]; linarith
  · obtain ⟨Φ, -, hΦ⟩ := h.exists_prim
    have m1 : c.ch j v x ∈ c.ch j v '' Nn := mem_image_of_mem _ (mem_zero (by linarith))
    have m2 : c.F v (c.ch j v x) ∈ c.ch j v '' Nn := by
      rw [h.F_ch]; exact mem_image_of_mem _ (mem_zero ((norm_add_le _ _).trans_lt (by linarith)))
    have m3 : c.u (j + 1) v ∈ c.ch j v '' Nn := by
      rw [h.u_succ]; exact mem_image_of_mem _ (mem_zero (by linarith))
    have i1 := h.step_int h6 hj hC64 (x := x) (mem_zero (by linarith))
    have i2 := h.step_int h6 hj hC64 zero_mem_Nn
    have hFu : c.F v (c.ch j v 0) = c.u (j + 1) v := by
      rw [ch_zero, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hFu, ch_zero, hΦ _ u_mem _ m3] at i2
    rw [hΦ _ m1 _ m2] at i1
    rw [Comp.A, Comp.Ax, Comp.A, hΦ _ m3 _ m2, hΦ _ u_mem _ m1]
    have e : Φ (c.F v (c.ch j v x)) - Φ (c.u (j + 1) v) - (Φ (c.ch j v x) - Φ (c.u j v))
        = (Φ (c.F v (c.ch j v x)) - Φ (c.ch j v x) - 1) - (Φ (c.u (j + 1) v) - Φ (c.u j v) - 1) := by
      ring
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add i1 i2
      _ = _ := by ring

/-- The outgoing transition at one parameter, from the turn `j + 1` to the turn `j`. -/
lemma step_out (h : Est c j v δ) {C : ℝ}
    (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
    DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
    ‖segInt (om F) x₀ (F x₀) - 1‖ ≤ C * η ^ 2) (hj : (0 : ℝ) < j) (hjC : 2000 * C0 ≤ j) {x : ℂ}
    (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 200)) :
    (∃ y ∈ ball (-1 / 2 : ℂ) (1 / 50), c.F v (c.ch (j + 1) v x) = c.ch j v y) ∧
    ‖c.b j v (c.F v (c.ch (j + 1) v x)) - c.bx (j + 1) v x‖ ≤ 128 * C * C0 ^ 2 / j ^ 2 := by
  have hx' : ‖x - (-1 / 2)‖ < 1 / 200 := by simpa [dist_eq_norm] using hx
  have hx1 : ‖x‖ ≤ 1 := by
    have h1 := norm_le_norm_add_norm_sub' x (-1 / 2)
    have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith
  have d0 := h.small_D hj hjC (x := 0) (by simp)
  have d1 := h.small_D hj hjC (x := 1) (by simp)
  have hC64 : 64 * C0 ≤ j := by linarith [C0_pos]
  set x' := c.D j v 0 + (1 + c.D j v 1 - c.D j v 0) * x with hx'def
  have hP : c.ch (j + 1) v x = c.ch j v x' := h.ch_succ x
  have hxx : ‖x' - (-1 / 2)‖ < 1 / 200 + 3 / 2000 := by
    have e : x' - (-1 / 2) = (x - (-1 / 2)) + (c.D j v 0 + (c.D j v 1 - c.D j v 0) * x) := by
      rw [hx'def]; ring
    rw [e]
    have h1 : ‖(c.D j v 1 - c.D j v 0) * x‖ ≤ (1 / 2000 + 1 / 2000) * 1 := by
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add d1 d0)) hx1 (norm_nonneg _) (by norm_num)
    have h2 := norm_add_le (c.D j v 0) ((c.D j v 1 - c.D j v 0) * x)
    refine (norm_add_le _ _).trans_lt ?_
    linarith
  have hx'1 : ‖x'‖ ≤ 1 := by
    have h1 := norm_le_norm_add_norm_sub' x' (-1 / 2)
    have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith
  have dx := h.small_D hj hjC hx'1
  have hy : ‖x' + c.D j v x' - (-1 / 2)‖ < 1 / 50 := by
    have e : x' + c.D j v x' - (-1 / 2) = (x' - (-1 / 2)) + c.D j v x' := by ring
    rw [e]; refine (norm_add_le _ _).trans_lt ?_; linarith
  constructor
  · refine ⟨x' + c.D j v x', by simpa [dist_eq_norm] using hy, ?_⟩
    rw [hP, h.F_ch]
  · obtain ⟨Φ, -, hΦ⟩ := h.exists_prim
    have m1 : c.ch j v x' ∈ c.ch j v '' Nn := mem_image_of_mem _ (mem_half (by linarith))
    have m2 : c.F v (c.ch j v x') ∈ c.ch j v '' Nn := by
      rw [h.F_ch]; exact mem_image_of_mem _ (mem_half (by linarith))
    have m3 : c.u (j + 1) v ∈ c.ch j v '' Nn := by
      rw [h.u_succ]; exact mem_image_of_mem _ (mem_zero (by linarith))
    have i1 := h.step_int h6 hj hC64 (x := x') (mem_half (by linarith))
    have i2 := h.step_int h6 hj hC64 zero_mem_Nn
    have hFu : c.F v (c.ch j v 0) = c.u (j + 1) v := by
      rw [ch_zero, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hFu, ch_zero, hΦ _ u_mem _ m3] at i2
    rw [hΦ _ m1 _ m2] at i1
    rw [Comp.b, Comp.bx, Comp.b, Comp.A, Comp.A, hP, hΦ _ u_mem _ m2, hΦ _ m3 _ m1]
    have e : -(Φ (c.F v (c.ch j v x')) - Φ (c.u j v)) - 2 * (j : ℂ)
        - (-(Φ (c.ch j v x') - Φ (c.u (j + 1) v)) - 2 * ((j + 1 : ℕ) : ℂ))
        = -(Φ (c.F v (c.ch j v x')) - Φ (c.ch j v x') - 1)
          - (Φ (c.u (j + 1) v) - Φ (c.u j v) - 1) := by
      push_cast; ring
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ = ‖Φ (c.F v (c.ch j v x')) - Φ (c.ch j v x') - 1‖ + ‖Φ (c.u (j + 1) v) - Φ (c.u j v) - 1‖ := by
          rw [norm_neg]
      _ ≤ _ := add_le_add i1 i2
      _ = _ := by ring

end Est

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- The two transitions: absolute constant, cutoffs, holomorphic dependence and the `O(j⁻²)` bound on
the larger range `|β| < c'_ω j`, `|jv| < 7c_ω/4`. -/
lemma transitions : ∃ C : ℝ, 0 < C ∧ ∃ k₀ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j →
    (∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v (1 / 400)) ∧
    ∀ β v : ℂ, ‖β‖ < j / 100 → ‖j * v‖ < 7 / 4 * cw →
      (‖((j + 1 : ℕ) : ℂ) * v‖ < 2 * cw ∧ ‖((j - 1 : ℕ) : ℂ) * v‖ < 2 * cw) ∧
      ((∃ y ∈ ball (0 : ℂ) (1 / 50),
          (S i).F v ((S i).ch j v ((S i).xin j β v)) = (S i).ch (j + 1) v y) ∧
        ‖(S i).chiP j β v‖ ≤ C / j ^ 2 ∧
        DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).chiP j p.1 p.2) (β, v)) ∧
      ((∃ y ∈ ball (-1 / 2 : ℂ) (1 / 50),
          (S i).F v ((S i).ch j v ((S i).xout j β v)) = (S i).ch (j - 1) v y) ∧
        ‖(S i).chiM j β v‖ ≤ C / j ^ 2 ∧
        DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).chiM j p.1 p.2) (β, v)) := by
  obtain ⟨C, hC, h6⟩ := lemma_16_6
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt (2000 * C0)
  have hC0 := C0_pos
  have hc := cw_pos
  refine ⟨512 * C * C0 ^ 2, by positivity, k₀, max (j₀ + 1) (max (j₁ + 1) 8), by simp,
    fun i hi j hj => ?_⟩
  simp only [max_le_iff] at hj
  obtain ⟨hj2, hj3, hj4⟩ := hj
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have hl0 : j₀ ≤ l := by omega
  have hl1 : j₁ ≤ l := by omega
  have hl7 : (7 : ℝ) ≤ l := by exact_mod_cast (by omega : 7 ≤ l)
  have hlpos : (0 : ℝ) < l := by linarith
  have hlC : 2000 * C0 ≤ l := hj₁.le.trans (by exact_mod_cast hl1)
  have hjcast : ((l + 1 : ℕ) : ℝ) = l + 1 := by push_cast; ring
  have hjpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  refine ⟨h1 i hi (l + 1) (by omega), fun β v hβ hv => ?_⟩
  have hvn : ∀ m : ℕ, ‖(m : ℂ) * v‖ = m * ‖v‖ := fun m => by rw [norm_mul, Complex.norm_natCast]
  have hn := norm_nonneg v
  have hr : ‖((l + 1 + 1 : ℕ) : ℂ) * v‖ < 2 * cw ∧ ‖((l + 1 - 1 : ℕ) : ℂ) * v‖ < 2 * cw := by
    rw [hvn] at hv ⊢
    rw [hvn]
    have e1 : ((l + 1 + 1 : ℕ) : ℝ) = l + 2 := by push_cast; ring
    have e2 : ((l + 1 - 1 : ℕ) : ℝ) = l := by simp
    rw [hjcast] at hv
    rw [e1, e2]
    constructor <;> nlinarith
  refine ⟨hr, ?_⟩
  have hv2 : ‖((l + 1 : ℕ) : ℂ) * v‖ < 2 * cw := by linarith
  have hE := h1 i hi (l + 1) (by omega)
  obtain ⟨hvr, E1⟩ := hE v hv2.le
  obtain ⟨-, E2⟩ := h1 i hi (l + 1 + 1) (by omega) v hr.1.le
  obtain ⟨-, E0⟩ := h1 i hi l hl0 v (by simpa using hr.2.le)
  have hFj : ∀ z : ℂ, DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).F p.1 p.2) (v, z) := fun z =>
    (H.analytic i (v, z) ⟨by simpa using hvr, mem_univ _⟩).differentiableAt
  have hsnd : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) (β, v) := differentiableAt_snd
  have hbound : 128 * C * C0 ^ 2 / (l : ℝ) ^ 2 ≤ 512 * C * C0 ^ 2 / ((l + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hjcast]
    have : ((l : ℝ) + 1) ^ 2 ≤ 4 * l ^ 2 := by nlinarith
    have hp : 0 < C * C0 ^ 2 := by positivity
    nlinarith
  constructor
  · obtain ⟨hx, hxβ⟩ := E1.xin_spec hjpos hv2.le hβ
    obtain ⟨⟨y, hy, hFy⟩, h2⟩ := E1.step_in E2 h6 hjpos (hlC.trans (by rw [hjcast]; linarith)) hx
    refine ⟨⟨y, hy, hFy⟩, ?_, ?_⟩
    · rw [hxβ] at h2
      refine h2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have hp : 0 < C * C0 ^ 2 := by positivity
      nlinarith
    · have d1 := xin_diff H i hjpos hE hv2 hβ
      have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).ch (l + 1) p.2 ((S i).xin (l + 1) p.1 p.2))
          (β, v) := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).ch (l + 1) p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).xin (l + 1) p.1 p.2)) (β, v) (ch_joint H i _ hvr)
        (hsnd.prodMk d1)
      have d3 : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
          (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xin (l + 1) p.1 p.2))) (β, v) :=
        DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).F p.1 p.2)
          (f := fun p : ℂ × ℂ => (p.2, (S i).ch (l + 1) p.2 ((S i).xin (l + 1) p.1 p.2))) (β, v)
          (hFj _) (hsnd.prodMk d2)
      have hmem : (S i).F v ((S i).ch (l + 1) v ((S i).xin (l + 1) β v)) ∈
          (S i).ch (l + 1 + 1) v '' Nn := by
        rw [hFy]; exact mem_image_of_mem _ (ball_zero_sub (ball_subset_ball (by norm_num) hy))
      have d4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).A (l + 1 + 1) p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xin (l + 1) p.1 p.2))))
        (β, v) (A_joint H i hvr E2 hmem) (hsnd.prodMk d3)
      exact d4.sub differentiableAt_fst
  · obtain ⟨hx, hxβ⟩ := E1.xout_spec hjpos hv2.le hβ
    obtain ⟨⟨y, hy, hFy⟩, h2⟩ := E0.step_out h6 hlpos hlC hx
    refine ⟨⟨y, hy, hFy⟩, ?_, ?_⟩
    · rw [hxβ] at h2
      exact h2.trans hbound
    · have d1 := xout_diff H i hjpos hE hv2 hβ
      have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).ch (l + 1) p.2 ((S i).xout (l + 1) p.1 p.2))
          (β, v) := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).ch (l + 1) p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).xout (l + 1) p.1 p.2)) (β, v) (ch_joint H i _ hvr)
        (hsnd.prodMk d1)
      have d3 : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
          (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xout (l + 1) p.1 p.2))) (β, v) :=
        DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).F p.1 p.2)
          (f := fun p : ℂ × ℂ => (p.2, (S i).ch (l + 1) p.2 ((S i).xout (l + 1) p.1 p.2))) (β, v)
          (hFj _) (hsnd.prodMk d2)
      have hmem : (S i).F v ((S i).ch (l + 1) v ((S i).xout (l + 1) β v)) ∈ (S i).ch l v '' Nn := by
        rw [hFy]; exact mem_image_of_mem _ (ball_half_sub (ball_subset_ball (by norm_num) hy))
      have d4 := DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).A l p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.2, (S i).F p.2 ((S i).ch (l + 1) p.2 ((S i).xout (l + 1) p.1 p.2))))
        (β, v) (A_joint H i hvr E0 hmem) (hsnd.prodMk d3)
      exact (d4.neg.sub (differentiableAt_const (2 * (l : ℂ)))).sub differentiableAt_fst

/-- **Lemma 16.8** of [Jas26b], with `c'_ω = 1/100`. In (a) and (b) the last two lines say that `F(P)` is
the point given by Lemma 16.7(c) in the next chart, for the value `β + χ`. In (c) the inverse is
`β ↦ β + χ̃` with `χ̃ = chit χ j`. -/
theorem lemma_16_8 : ∃ C : ℝ, 0 < C ∧ ∃ k₀ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j →
    ∀ v : ℂ, ‖j * v‖ ≤ cw →
      -- (a)
      (ChiBds ((S i).chiP j) j v C (1 / 100 * j / 2) ∧ ∀ β : ℂ, ‖β‖ < 1 / 100 * j / 2 →
        (S i).A (j + 1) v ((S i).F v ((S i).ch j v ((S i).xin j β v))) = β + (S i).chiP j β v ∧
        ‖β + (S i).chiP j β v‖ < 1 / 100 * (j + 1 : ℕ) ∧
        (S i).F v ((S i).ch j v ((S i).xin j β v))
          = (S i).ch (j + 1) v ((S i).xin (j + 1) (β + (S i).chiP j β v) v)) ∧
      -- (b)
      (ChiBds ((S i).chiM j) j v C (1 / 100 * j / 2) ∧ ∀ b : ℂ, ‖b‖ < 1 / 100 * j / 2 →
        (S i).b (j - 1) v ((S i).F v ((S i).ch j v ((S i).xout j b v))) = b + (S i).chiM j b v ∧
        ‖b + (S i).chiM j b v‖ < 1 / 100 * (j - 1 : ℕ) ∧
        (S i).F v ((S i).ch j v ((S i).xout j b v))
          = (S i).ch (j - 1) v ((S i).xout (j - 1) (b + (S i).chiM j b v) v)) ∧
      -- (c)
      (∀ χ : ℂ → ℂ → ℂ, χ = (S i).chiP j ∨ χ = (S i).chiM j →
        InjOn (fun β => β + χ β v) (ball 0 (1 / 100 * j / 2)) ∧
        ball 0 (1 / 100 * j / 4) ⊆ (fun β => β + χ β v) '' ball 0 (1 / 100 * j / 2) ∧
        (∀ β : ℂ, ‖β‖ < 1 / 100 * j / 4 → β + chit χ j β v ∈ ball (0 : ℂ) (1 / 100 * j / 2) ∧
          (β + chit χ j β v) + χ (β + chit χ j β v) v = β) ∧
        ChiBds (chit χ j) j v C (1 / 100 * j / 4)) := by
  obtain ⟨C, hC, k₀, j₀, hj₀, h1⟩ := transitions H
  obtain ⟨k₁, j₁, hj₁, h2⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨j₂, hj₂⟩ := exists_nat_gt (1600 * C)
  have hc := cw_pos
  refine ⟨C * (1600 + 2 / cw), by positivity, max k₀ k₁, max j₀ (max (j₁ + 1) (max j₂ 8)),
    hj₀.trans (le_max_left _ _), fun i hi j hj v hv => ?_⟩
  simp only [max_le_iff] at hi hj
  obtain ⟨hi0, hi1⟩ := hi
  obtain ⟨hj0, hj1, hj2, hj8⟩ := hj
  have hjC : 1600 * C ≤ j := hj₂.le.trans (by exact_mod_cast hj2)
  have h8 : (8 : ℝ) ≤ j := by exact_mod_cast hj8
  have hj : (0 : ℝ) < j := by linarith
  have hj1' : 1 ≤ j := by omega
  have e2 : (1 / 100 * j / 2 : ℝ) = j / 200 := by ring
  have e4 : (1 / 100 * j / 4 : ℝ) = j / 400 := by ring
  have hv' : ‖j * v‖ < 7 / 4 * cw := by linarith
  obtain ⟨hE, hT⟩ := h1 i hi0 j hj0
  have bP := chi_bounds hC hj1' hjC (fun β v hβ hv => (hT β v hβ hv).2.1.2.2)
    (fun β v hβ hv => (hT β v hβ hv).2.1.2.1) hv
  have bM := chi_bounds hC hj1' hjC (fun β v hβ hv => (hT β v hβ hv).2.2.2.2)
    (fun β v hβ hv => (hT β v hβ hv).2.2.2.1) hv
  have hsm : C / j ^ 2 ≤ j / 1600 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have cM : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj1']; simp
  have hjm : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by rw [cM]; linarith
  have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rw [e2, e4]
  refine ⟨⟨bP.1, fun β hβ => ?_⟩, ⟨bM.1, fun β hβ => ?_⟩, ?_⟩
  · obtain ⟨⟨hr, -⟩, ⟨⟨y, hy, hFy⟩, hb, -⟩, -⟩ := hT β v (by linarith) hv'
    have e : (S i).A (j + 1) v ((S i).F v ((S i).ch j v ((S i).xin j β v)))
        = β + (S i).chiP j β v := by rw [Comp.chiP]; ring
    have hn : ‖β + (S i).chiP j β v‖ < ((j + 1 : ℕ) : ℝ) / 100 := by
      refine (norm_add_le _ _).trans_lt ?_
      push_cast; linarith
    refine ⟨e, by linarith, ?_⟩
    have E := (h2 i hi1 (j + 1) (by omega) v hr.le).2
    have e' : (S i).Ax (j + 1) v y = β + (S i).chiP j β v := by rw [← e, hFy]; rfl
    rw [hFy]; congr 1
    rw [← e']
    exact E.eq_xin hjp hr.le hy (by rw [e']; exact hn)
  · obtain ⟨⟨-, hr⟩, -, ⟨⟨y, hy, hFy⟩, hb, -⟩⟩ := hT β v (by linarith) hv'
    have e : (S i).b (j - 1) v ((S i).F v ((S i).ch j v ((S i).xout j β v)))
        = β + (S i).chiM j β v := by rw [Comp.chiM]; ring
    have hn : ‖β + (S i).chiM j β v‖ < ((j - 1 : ℕ) : ℝ) / 100 := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [cM]; linarith
    refine ⟨e, by linarith, ?_⟩
    have E := (h2 i hi1 (j - 1) (by omega) v hr.le).2
    have e' : (S i).bx (j - 1) v y = β + (S i).chiM j β v := by rw [← e, hFy]; rfl
    rw [hFy]; congr 1
    rw [← e']
    exact E.eq_xout hjm hr.le hy (by rw [e']; exact hn)
  · rintro χ (rfl | rfl)
    · exact bP.2
    · exact bM.2

end

end GeneralMultibrot.Passage
