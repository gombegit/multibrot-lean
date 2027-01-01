/- Degree-d adaptation from Kaarel Kurik, mandelbrot-mlc (Apache-2.0),
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean
§17.13: actual parameter ray displacement through steady passage. -/
module
public import GeneralMultibrot.ParamRayCharacteristicOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]
open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)
open GeneralMultibrot.ActualParamRayExterior
set_option maxHeartbeats 3500000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Full
variable {C Λ : ℝ}

/-- `T = 2πi/v` at `c^±(d)` is `±d(1 + o(1))` -/
lemma T_near (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ, K₀ * X.U ≤ d → ∀ b,
      X.vp b d ≠ 0 ∧ ‖2 * π * I / X.vp b d - (if b then (d : ℂ) else -d)‖ ≤ δ * d := by
  have hpi := Real.pi_gt_three
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_11_ab hReal hC hS hE (δ := min 1 δ) (by positivity)
  refine ⟨k₀, max K₀ (4 + 4 / δ), hK₀.trans (le_max_left _ _), fun X hX hk d hd b => ?_⟩
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have hd1 : K₀ * X.U ≤ d := (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0.le).trans hd
  have hd2 : 4 + 4 / δ ≤ d := by
    have h1 := le_max_right K₀ (4 + 4 / δ)
    have h2 : 0 < 4 + 4 / δ := by positivity
    nlinarith
  have hd3 : 4 / δ ≤ d := by linarith
  rw [div_le_iff₀ hδ] at hd3
  have hd4 : 4 ≤ d := by have : 0 < 4 / δ := by positivity
                         linarith
  obtain ⟨-, h2, -⟩ := H X hX hk d hd1 b _ rfl
  set J := ⌊d / 2⌋₊
  set v := X.vp b d
  have j1 : (J : ℝ) ≤ d / 2 := Nat.floor_le (by linarith)
  have j2 : d / 2 < J + 1 := Nat.lt_floor_add_one _
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have e1 : ‖(J : ℂ) * v - pm b‖ < 1 := h2.trans_le (min_le_left _ _)
  have e2 : ‖(J : ℂ) * v - pm b‖ < δ := h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have e3 : 2 ≤ ‖(J : ℂ) * v‖ := by
    have := norm_sub_norm_le (pm b) (pm b - J * v)
    rw [sub_sub_cancel, norm_pm, norm_sub_rev] at this; linarith
  have hJv : (J : ℂ) * v ≠ 0 := norm_pos_iff.1 (by linarith)
  have hv : v ≠ 0 := right_ne_zero_of_mul hJv
  refine ⟨hv, ?_⟩
  have e4 : 2 * π * I / v - (if b then (2 * J : ℂ) else -(2 * J)) = (if b then -(2 * J : ℂ) else 2 * J) * ((J * v - pm b) / (J * v)) := by
    cases b <;> simp only [pm, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  have e5 : ‖2 * π * I / v - (if b then (2 * J : ℂ) else -(2 * J))‖ ≤ J * δ := by
    rw [e4, norm_mul, norm_div]
    have e6 : ‖(if b then -(2 * J : ℂ) else 2 * J)‖ = 2 * J := by cases b <;> simp
    rw [e6]
    have e7 : ‖(J : ℂ) * v - pm b‖ / ‖(J : ℂ) * v‖ ≤ δ / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc _ ≤ 2 * J * (δ / 2) := by gcongr
      _ = _ := by ring
  have e8 : ‖(if b then (2 * J : ℂ) else -(2 * J)) - (if b then (d : ℂ) else -d)‖ ≤ 2 := by
    have e9 : ‖(2 * J - d : ℂ)‖ ≤ 2 := by
      rw [show (2 * J - d : ℂ) = ((2 * J - d : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [← norm_neg]; convert e9 using 2; ring
    · simpa using e9
  have := norm_add_le (2 * π * I / v - (if b then (2 * J : ℂ) else -(2 * J))) ((if b then (2 * J : ℂ) else -(2 * J)) - (if b then (d : ℂ) else -d))
  rw [sub_add_sub_cancel] at this
  nlinarith

/-- (17.2) at the scale `r`, with `r v` small: `w⁺(r + s)` is near the position `-1/2` in the chart at `r` -/
lemma near_half (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ r : ℕ, K₀ * X.U ≤ r → ∀ s ∈ Icc (r : ℝ) (r + 1),
      ∀ v : ℂ, ‖r * v‖ ≤ 1 / 200 → X.e r v ≠ 0 ∧ X.lhs true r s v ∈ ball (-1 / 2 : ℂ) (1 / 200) := by
  have hpi := Real.pi_gt_three
  set K : Set (ℝ × ℂ) := Icc 1 (5 / 4) ×ˢ closedBall 0 (1 / 200) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKn : ∀ t ∈ K, ‖t.2‖ ≤ 1 / 200 := fun t ht => by simpa using ht.2
  have hKD : K ⊆ Dm := fun t ht => by
    refine ⟨by linarith [ht.1.1], ?_⟩
    have h2 : max 1 t.1 ≤ 5 / 4 := max_le (by norm_num) ht.1.2
    calc ‖t.2‖ * max 1 t.1 ≤ 1 / 200 * (5 / 4) := mul_le_mul (hKn t ht) h2 (by positivity) (by positivity)
      _ < 2 * π := by linarith
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_10 hReal hC hS hE hKc hKD (δ := 1 / 1000) (by norm_num)
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous ((rhs_cont true).mono hKD)) (1 / 1000) (by norm_num)
  refine ⟨k₀, max K₀ (4 + 2 / η), hK₀.trans (le_max_left _ _), fun X hX hk r hr s hs v hv => ?_⟩
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have j1 : K₀ * X.U ≤ r := (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0.le).trans hr
  have j2 : 4 + 2 / η ≤ r := by
    have h1 := le_max_right K₀ (4 + 2 / η)
    have h2 : 0 < 4 + 2 / η := by positivity
    nlinarith
  have hη' : 0 < 2 / η := by positivity
  have j3 : 2 / η ≤ r := by linarith
  rw [div_le_iff₀ hη] at j3
  have hr0 : (0 : ℝ) < r := by linarith
  have hmem : (s / r, (r : ℂ) * v) ∈ K := ⟨⟨by rw [le_div_iff₀ hr0]; linarith [hs.1], by rw [div_le_iff₀ hr0]; linarith [hs.2]⟩, by simpa using hv⟩
  obtain ⟨-, -, g3, g4, -⟩ := H X hX hk r j1 true s v hmem
  have g5 := h2 _ hmem (1, (r : ℂ) * v) ⟨⟨le_rfl, by norm_num⟩, hmem.2⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    show |s / r - 1| < η
    rw [abs_of_nonneg (by linarith [hmem.1.1]), sub_lt_iff_lt_add, div_lt_iff₀ hr0]; nlinarith [hs.2])
  rw [dist_eq_norm] at g5
  simp only at g5
  have g6 : ‖rhs true 1 ((r : ℂ) * v) - (-1 / 2)‖ ≤ 1 / 1000 := by
    have e : rhs true 1 ((r : ℂ) * v) - (-1 / 2) = 1 / (2 * π * I) * (r * v) := by
      rw [rhs_one true (hv.trans_lt (by linarith)), pm, ite_eq_left rfl]
      have := I_ne_zero
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp; ring
    rw [e, norm_mul, norm_tpi, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨g3, ?_⟩
  rw [mem_ball_iff_norm]
  have := norm_add₃_le (a := X.lhs true r s v - rhs true (s / r) (r * v)) (b := rhs true (s / r) (r * v) - rhs true 1 (r * v))
    (c := rhs true 1 ((r : ℂ) * v) - (-1 / 2))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at this
  linarith

/-- `u_j = w⁺(d - j)` for all later visits -/
lemma u_later {X : Full C Λ} {b : Bool} {v : ℂ} {d : ℝ} (hv : ‖v‖ < rad Λ) (hG : X.G v 0 = (Deg.d : ℝ) ^ (-(X.n * d))) {J : ℕ} (hJ : 1 ≤ J)
    (h : X.u J v = X.w b v (d - J)) {j : ℕ} (hj : J ≤ j) : X.u j v = X.w b v (d - j) := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have hn : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hJ.trans hj
    rw [u_step, ih, X.w_step b hv]
    · congr 1; push_cast; ring
    · rw [hG]; exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)) (by nlinarith)

lemma norm_three {a b t : ℂ} {x y z : ℝ} (h1 : ‖a - t‖ ≤ x) (h2 : ‖a - b‖ ≤ y) (h3 : ‖b‖ ≤ z) : ‖t‖ ≤ x + y + z := by
  have h4 := norm_sub_le ((a - b) + b) (a - t)
  have h5 := norm_add_le (a - b) b
  rw [show (a - b) + b - (a - t) = t by ring] at h4
  linarith

lemma norm_shift {T : ℂ} {Q d : ℝ} (h : |Q - d| ≤ 1) : ‖T - d‖ ≤ ‖T - Q‖ + 1 := by
  have h2 := norm_add_le (T - Q) ((Q - d : ℝ) : ℂ)
  rw [show T - Q + ((Q - d : ℝ) : ℂ) = T - d by push_cast; ring, norm_real, Real.norm_eq_abs] at h2
  linarith

/-- the outgoing coordinate changes by `O(1)` along the descent (the end of the proof of 17.13) -/
lemma descent {c : Passage.Comp} {v : ℂ} {P : ℕ → ℂ} {r₀ l : ℕ} {C₆ : ℝ} (hC₆ : 0 < C₆)
    (h6 : ∀ (F : ℂ → ℂ) (x₀ : ℂ) (ϱ η : ℝ), 0 < ϱ → η ≤ 1 / 8 →
      DifferentiableOn ℂ F (ball x₀ ϱ) → (∀ x ∈ ball x₀ ϱ, ‖F x - x‖ ≤ η * ϱ) → F x₀ ≠ x₀ →
      ‖Passage.segInt (Passage.om F) x₀ (F x₀) - 1‖ ≤ C₆ * η ^ 2)
    (hr₀ : 2 ≤ r₀) (hr₀' : 2000 * Passage.C0 ≤ r₀) (hE : ∀ r, r₀ ≤ r → r ≤ l → Passage.Est c r v (1 / 400))
    (hP : ∀ r, r₀ ≤ r → r ≤ l → ∃ x ∈ ball (-1 / 2 : ℂ) (1 / 200), P r = c.ch r v x)
    (hF : ∀ r, r₀ ≤ r → r + 1 ≤ l → c.F v (P (r + 1)) = P r) {r : ℕ} (hr : r₀ ≤ r) (hrl : r ≤ l) :
    ‖c.b r v (P r) - c.b r₀ v (P r₀)‖ ≤ 128 * C₆ * Passage.C0 ^ 2 * (1 / (r₀ - 1) - 1 / (r - 1)) := by
  have hC0 := Passage.C0_pos
  have hr₀2 : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have ih := ih (by omega)
    have hr2 : (r₀ : ℝ) ≤ r := by exact_mod_cast hr
    obtain ⟨x, hx, hPx⟩ := hP (r + 1) (by omega) hrl
    have h1 := ((hE r hr (by omega)).step_out h6 (by linarith) (by linarith) hx).2
    rw [Passage.Comp.bx, ← hPx, hF r hr hrl] at h1
    have h2 := Passage.tele (C := 128 * C₆ * Passage.C0 ^ 2) (by positivity) (show (1 : ℝ) < r by linarith)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (c.b (r + 1) v (P (r + 1))) (c.b r v (P r)) (c.b r₀ v (P r₀))
    rw [norm_sub_rev (c.b (r + 1) v (P (r + 1))) (c.b r v (P r))] at h3
    push_cast
    rw [add_sub_cancel_right]
    have h4 := h3.trans (add_le_add (h1.trans h2) ih)
    refine h4.trans (le_of_eq ?_)
    generalize 128 * C₆ * Passage.C0 ^ 2 = C'
    ring

/-- the outgoing coordinate is `O(r)` in the chart at `r` -/
lemma b_le {c : Passage.Comp} {v : ℂ} {r : ℕ} (hr : 0 < r) (h : Passage.Est c r v (1 / 400)) (hv : ‖r * v‖ ≤ 2 * Passage.cw) {x : ℂ}
    (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 200)) :
    ‖c.b r v (c.ch r v x)‖ ≤ (Passage.C2 * (2 * Passage.cw) + Real.exp (2 * π) + 4) * r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  rw [mem_ball_iff_norm] at hx
  have h1 := h.Ax_est (Passage.mem_half (x := x) (by linarith))
  have h2 : ‖Passage.E x‖ ≤ 1 + Real.exp (2 * π) := by
    rw [Passage.E]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))
    have h3 := norm_le_norm_add_norm_sub' x (-1 / 2)
    have h4 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by simp
    have h5 : ‖x‖ ≤ 1 := by linarith
    have h6 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [norm_neg, norm_mul, h6]
    exact mul_le_of_le_one_right (by positivity) h5
  have h3 : ‖-c.Ax r v x / r‖ ≤ Passage.C2 * (2 * Passage.cw) + Real.exp (2 * π) + 2 := by
    have h4 := norm_le_norm_add_norm_sub' (-c.Ax r v x / r) (Passage.E x)
    have h5 := mul_le_mul_of_nonneg_left hv Passage.C2_pos.le
    linarith
  rw [norm_div, norm_natCast, div_le_iff₀ hr0] at h3
  have h4 : c.b r v (c.ch r v x) = -c.Ax r v x - 2 * r := rfl
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have : ‖(2 * r : ℂ)‖ = 2 * r := by simp
  rw [this]; linarith

set_option maxHeartbeats 3500000 in
/-- **Proposition 17.13**, the arc `c⁺`. The constant is chosen before the component. -/
theorem displacement (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (Cθ : ℝ), 1 ≤ Cθ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ, Cθ * X.U ≤ d →
      ‖2 * π * I / X.vp true d - d‖ ≤ Cθ * X.U := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have H := phyp (C := C) (Λ := Λ) hReal hC hS
  obtain ⟨c₂, C₉, l₀, k₁, hc₂, hc₂', hC₉, h9⟩ := Passage.prop_16_9 H
  obtain ⟨C₆, hC₆, h6⟩ := Passage.lemma_16_6
  obtain ⟨k₂, J₁, hJ₁, hest⟩ := Passage.exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨k₃, K₃, hK₃, h10⟩ := near_half hReal hC hS hE
  obtain ⟨k₅, K₅, hK₅, h11⟩ := prop_17_11_ab hReal hC hS hE (δ := 1) one_pos
  have hcw := Passage.cw_pos
  have hC0 := Passage.C0_pos
  have hC2 := Passage.C2_pos
  set ε := min (c₂ / 4) (min (Passage.cw / 10) (1 / 2600)) with hε
  have hε0 : 0 < ε := by positivity
  have ε1 : ε ≤ c₂ / 4 := min_le_left _ _
  have ε2 : ε ≤ Passage.cw / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ 1 / 2600 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k₄, K₄, hK₄, h12⟩ := T_near hReal hC hS hE (δ := c₂ * ε / 8) (by positivity)
  set K := K₃ + (2000 * Passage.C0 + J₁ + 2) with hK
  have hJ₁0 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hl₀0 : (0 : ℝ) ≤ l₀ := Nat.cast_nonneg _
  have hK0 : 1 ≤ K := by simp only [hK]; linarith
  set M := Passage.C2 * (2 * Passage.cw) + Real.exp (2 * π) + 4 with hM
  have hM0 : 0 < M := by positivity
  set C' := 128 * C₆ * Passage.C0 ^ 2 with hC'
  have hC'0 : 0 < C' := by positivity
  set A := (2 * K + 1) / ε + (l₀ + 1) / ε + 4 / (c₂ * ε) with hA
  have a1 : 0 < (2 * K + 1) / ε := by positivity
  have a2 : 0 < (l₀ + 1) / ε := by positivity
  have a3 : 0 < 4 / (c₂ * ε) := by positivity
  have hA0 : 0 < A := by positivity
  clear_value C' M K A ε
  refine ⟨max (max k₁ k₂) (max k₃ (max k₄ k₅)), K₄ + K₅ + A + 4 + (C₉ + C' + M * (2 * K) + 1), by
    have : 0 < M * (2 * K) := by positivity
    linarith,
    fun X hX hk d hd => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have hMK : 0 < M * (2 * K) := by positivity
  have dm : ∀ t : ℝ, 0 ≤ t → t ≤ K₄ + K₅ + A + 4 + (C₉ + C' + M * (2 * K) + 1) → t * X.U ≤ d ∧ t ≤ d := fun t ht0 ht => by
    have := (mul_le_mul_of_nonneg_right ht hU0.le).trans hd
    exact ⟨this, by nlinarith⟩
  have d4 : 4 ≤ d := (dm 4 (by norm_num) (by linarith)).2
  have hd0 : 0 < d := by linarith
  obtain ⟨hv0, hT⟩ := h12 X hX hk.2.2.1 d (dm K₄ (by linarith) (by linarith)).1 true
  obtain ⟨-, -, hvr, -, huJ, -, hG⟩ := h11 X hX hk.2.2.2 d (dm K₅ (by linarith) (by linarith)).1 true _ rfl
  set v := X.vp true d
  simp only [ite_true] at hT
  set T := 2 * π * I / v with hTd
  -- `|v| ≤ 13/d`
  have hvd : ‖v‖ * d ≤ 13 := by
    have h1 : ‖T‖ * ‖v‖ = 2 * π := by
      rw [← norm_mul, hTd, div_mul_cancel₀ _ hv0]; simp [abs_of_pos Real.pi_pos]
    have h2 := norm_sub_norm_le (d : ℂ) (d - T)
    rw [sub_sub_cancel, norm_real, Real.norm_of_nonneg hd0.le, norm_sub_rev] at h2
    have h3 : c₂ * ε / 8 * d ≤ d / 100 := by
      have h31 : c₂ * ε ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hε0.le one_pos.le
      have h32 : c₂ * ε / 8 ≤ 1 / 100 := by
        have : c₂ * ε ≤ 1 / 400 * 1 := mul_le_mul (by linarith) (by linarith) hε0.le (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_right h32 hd0.le
      linarith
    have h4 : 99 / 100 * d ≤ ‖T‖ := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg v)
    rw [h1] at h5
    linarith [mul_comm ‖v‖ d]
  -- the integers
  set Q := ⌊d⌋₊
  have q1 : (Q : ℝ) ≤ d := Nat.floor_le hd0.le
  have q2 : d < Q + 1 := Nat.lt_floor_add_one _
  set l := ⌊ε * d⌋₊
  have l1 : (l : ℝ) ≤ ε * d := Nat.floor_le (by positivity)
  have l2 : ε * d < l + 1 := Nat.lt_floor_add_one _
  set r₀ := ⌈K * X.U⌉₊
  have r1 : K * X.U ≤ r₀ := Nat.le_ceil _
  have r2 : (r₀ : ℝ) < K * X.U + 1 := Nat.ceil_lt_add_one (by positivity)
  have r3 : (r₀ : ℝ) ≤ 2 * K * X.U := by nlinarith
  have b1 : (2 * K + 1) * X.U ≤ ε * d := by
    have := (dm ((2 * K + 1) / ε) a1.le (by linarith)).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hε0] at this; linarith
  have b2 : l₀ + 1 ≤ ε * d := by
    have := (dm ((l₀ + 1) / ε) a2.le (by linarith)).2
    rw [div_le_iff₀ hε0] at this; linarith
  have b3 : 4 ≤ c₂ * (ε * d) := by
    have := (dm (4 / (c₂ * ε)) a3.le (by linarith)).2
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hr₀l : r₀ ≤ l := by
    have : (r₀ : ℝ) < l + 1 := by nlinarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hl₀l : l₀ ≤ l := by
    have : (l₀ : ℝ) < l + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hKU : K ≤ r₀ := by nlinarith
  have hr₀J : J₁ ≤ r₀ := by
    have : (J₁ : ℝ) ≤ r₀ := by simp only [hK] at hKU; linarith
    exact_mod_cast this
  have hr₀2 : 2 ≤ r₀ := by
    have : (2 : ℝ) ≤ r₀ := by simp only [hK] at hKU; linarith
    exact_mod_cast this
  have hr₀C : 2000 * Passage.C0 ≤ r₀ := by simp only [hK] at hKU; linarith
  have hld : (l : ℝ) ≤ d / 2600 := by nlinarith
  have hlQ : 2 * l ≤ Q := by
    have : (2 * l : ℝ) < Q + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  -- small `r v`
  have hrv : ∀ r : ℕ, r ≤ l → ‖(r : ℂ) * v‖ ≤ 2 * Passage.cw ∧ ‖(r : ℂ) * v‖ ≤ 1 / 200 := fun r hr => by
    have h1 : (r : ℝ) ≤ l := by exact_mod_cast hr
    have h2 : ‖(r : ℂ) * v‖ ≤ 13 * ε := by
      rw [norm_mul, norm_natCast]
      calc (r : ℝ) * ‖v‖ ≤ ε * d * ‖v‖ := mul_le_mul_of_nonneg_right (h1.trans l1) (norm_nonneg _)
        _ = ε * (‖v‖ * d) := by ring
        _ ≤ ε * 13 := mul_le_mul_of_nonneg_left hvd hε0.le
        _ = _ := by ring
    constructor <;> linarith
  -- the visits
  have hJ1 : 1 ≤ ⌊d / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hP : ∀ r : ℕ, r ≤ l → X.u (Q - r) v = X.w true v (r + (d - Q)) := fun r hr => by
    have h1 : r ≤ Q := by omega
    have h2 : (r : ℝ) ≤ l := by exact_mod_cast hr
    have h3 : ⌊d / 2⌋₊ ≤ Q - r := by
      have h4 : (⌊d / 2⌋₊ : ℝ) ≤ d / 2 := Nat.floor_le (by linarith)
      have h5 : ((⌊d / 2⌋₊ + r : ℕ) : ℝ) < Q + 1 := by push_cast; linarith
      have h6 : ⌊d / 2⌋₊ + r ≤ Q := Nat.lt_succ_iff.1 (by exact_mod_cast h5)
      omega
    rw [u_later hvr hG hJ1 huJ h3]; congr 1; push_cast [Nat.cast_sub h1]; ring
  have hEr : ∀ r, r₀ ≤ r → r ≤ l → Passage.Est (cp X.Y) r v (1 / 400) := fun r h1 h2 =>
    (hest X.Y hk.1.2 r (hr₀J.trans h1) v (hrv r h2).1).2
  have hPr : ∀ r, r₀ ≤ r → r ≤ l → ∃ x ∈ ball (-1 / 2 : ℂ) (1 / 200), X.u (Q - r) v = (cp X.Y).ch r v x := fun r h1 h2 => by
    have h3 : K₃ * X.U ≤ r := by
      have h4 : (r₀ : ℝ) ≤ r := by exact_mod_cast h1
      have h5 : K₃ * X.U ≤ K * X.U := mul_le_mul_of_nonneg_right (by simp only [hK]; linarith) hU0.le
      linarith
    obtain ⟨g1, g2⟩ := h10 X hX hk.2.1 r h3 (r + (d - Q)) ⟨by linarith, by linarith⟩ v (hrv r h2).2
    refine ⟨_, g2, ?_⟩
    rw [hP r h2, lhs, Passage.Comp.ch]
    change _ = X.u r v + X.e r v * _
    rw [mul_div_cancel₀ _ g1]; ring
  have hFr : ∀ r, r₀ ≤ r → r + 1 ≤ l → (cp X.Y).F v (X.u (Q - (r + 1)) v) = X.u (Q - r) v := fun r h1 h2 => by
    rw [show Q - r = (Q - (r + 1)) + 1 by omega, u_step]; rfl
  have hdes := descent hC₆ h6 hr₀2 hr₀C hEr hPr hFr hr₀l le_rfl
  rw [← hC'] at hdes
  obtain ⟨x₀, hx₀, hx₀'⟩ := hPr r₀ le_rfl hr₀l
  have hbr := b_le (by omega) (hEr r₀ le_rfl hr₀l) (hrv r₀ hr₀l).1 hx₀
  rw [← hx₀', ← hM] at hbr
  -- the passage
  have hl0 : (0 : ℝ) < l := by have : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀2
                               have : (r₀ : ℝ) ≤ l := by exact_mod_cast hr₀l
                               linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  have hτ : ‖T - Q‖ ≤ c₂ * l := by
    have h1 : ‖((d - Q : ℝ) : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have h2 := norm_add_le (T - d) ((d - Q : ℝ) : ℂ)
    rw [show T - d + ((d - Q : ℝ) : ℂ) = T - Q by push_cast; ring] at h2
    have h3 := mul_le_mul_of_nonneg_left l2.le hc₂.le
    linarith
  have hlQ' : (l : ℝ) ≤ c₂ * Q := by
    have h3 := mul_le_mul_of_nonneg_right ε1 hd0.le
    have h4 : c₂ * d ≤ c₂ * (2 * Q) := mul_le_mul_of_nonneg_left (by linarith) hc₂.le
    have h5 : 0 ≤ c₂ * (Q : ℝ) := by positivity
    linarith
  obtain ⟨ha, -⟩ := h9 X.Y hk.1.1 Q l l hl₀l le_rfl hlQ' v (T - Q) (by rw [add_sub_cancel]) hτ
  obtain ⟨x, ⟨⟨hx1, hx2⟩, -, hx3⟩, -⟩ := ha 0 (by rw [norm_zero]; positivity) (by rwa [sub_zero])
  have hx0 : x = 0 := by
    refine (hEr l hr₀l le_rfl).Ax_inj hl0 (hrv l le_rfl).1 (ball_subset_ball (by norm_num) hx1) (mem_ball_self (by norm_num)) ?_
    rw [Passage.Est.Ax_zero]; exact hx2
  have hit : ((cp X.Y).F v)^[Q - l - l] ((cp X.Y).ch l v x) = X.u (Q - l) v := by
    rw [hx0, Passage.Est.ch_zero, Passage.Comp.u, ← Function.iterate_add_apply]
    have : Q - l - l + l = Q - l := by omega
    rw [this]; rfl
  rw [hit, sub_zero] at hx3
  -- together
  have t1 : C₉ / l ≤ C₉ := div_le_self hC₉.le hl1
  have t2 : C' * (1 / ((r₀ : ℝ) - 1) - 1 / (l - 1)) ≤ C' := by
    have h1 : (2 : ℝ) ≤ r₀ := by exact_mod_cast hr₀2
    have h2 : (r₀ : ℝ) ≤ l := by exact_mod_cast hr₀l
    have h3 : 1 / ((r₀ : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h4 : 0 ≤ 1 / ((l : ℝ) - 1) := by have : (0 : ℝ) ≤ l - 1 := by linarith
                                          positivity
    exact mul_le_of_le_one_right hC'0.le (by linarith)
  have t3 : M * r₀ ≤ M * (2 * K) * X.U := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left r3 hM0.le
  have t4 : ‖T - Q‖ ≤ C₉ + C' + M * (2 * K) * X.U := by
    have h1 := norm_three hx3 hdes hbr
    linarith
  have t5 : ‖T - d‖ ≤ ‖T - Q‖ + 1 := by
    exact norm_shift (by rw [abs_le]; constructor <;> linarith)
  have t6 : C₉ + C' + M * (2 * K) * X.U + 1 ≤ (C₉ + C' + M * (2 * K) + 1) * X.U := by
    have h1 : C₉ + C' + 1 ≤ (C₉ + C' + 1) * X.U := le_mul_of_one_le_right (by positivity) hU
    linarith
  have t7 : (C₉ + C' + M * (2 * K) + 1) * X.U ≤ (K₄ + K₅ + A + 4 + (C₉ + C' + M * (2 * K) + 1)) * X.U :=
    mul_le_mul_of_nonneg_right (by linarith) hU0.le
  linarith

/-- **Proposition 17.13.** For `k ≥ k_ϑ`, `d ≥ C_ϑ U`, the point `c⁺(d)`, which is the point of depth `nd` on the ray of angle `ϑ₀`, has
`|T - d| ≤ C_ϑ U`, `T = 2πi/log μ`. On the ray of angle `ϑ₁` the point `c⁻(d)` has `T = -d(1 + o(1))`: for every `δ > 0`,
`|T + d| ≤ δ d` from cutoffs on. -/
theorem prop_17_13 (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    (∃ (k₀ : ℕ) (Cθ : ℝ), 1 ≤ Cθ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ →
      Wk X Φ ϑ₀ ϑ₁ a → ∀ d : ℝ, Cθ * X.U ≤ d →
        X.cpt true d = rayPt Φ X.n ϑ₀ d ∧ ‖2 * π * I / X.vp true d - d‖ ≤ Cθ * X.U) ∧
    ∀ δ > 0, ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ →
      Wk X Φ ϑ₀ ϑ₁ a → ∀ d : ℝ, K₀ * X.U ≤ d →
        X.cpt false d = rayPt Φ X.n ϑ₁ d ∧ ‖2 * π * I / X.vp false d + d‖ ≤ δ * d := by
  obtain ⟨k₁, K₁, hK₁, h1⟩ := prop_17_12 hReal hC hS hE
  constructor
  · obtain ⟨k₂, K₂, hK₂, h2⟩ := displacement hReal hC hS hE
    refine ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _), fun X hX hk Φ ϑ₀ ϑ₁ a P Wa d hd => ?_⟩
    have hU : 0 ≤ X.U := by linarith [X.one_le]
    have m1 := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU
    have m2 := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU
    exact ⟨((h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa).1 d (m1.trans hd)).1,
      (h2 X hX ((le_max_right _ _).trans hk) d (m2.trans hd)).trans m2⟩
  · intro δ hδ
    obtain ⟨k₂, K₂, hK₂, h2⟩ := T_near hReal hC hS hE hδ
    refine ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _), fun X hX hk Φ ϑ₀ ϑ₁ a P Wa d hd => ?_⟩
    have hU : 0 ≤ X.U := by linarith [X.one_le]
    have m1 := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU
    have m2 := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU
    refine ⟨((h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa).1 d (m1.trans hd)).2, ?_⟩
    have := (h2 X hX ((le_max_right _ _).trans hk) d (m2.trans hd) false).2
    simpa using this

end Full
end GeneralMultibrot.ParamRays
