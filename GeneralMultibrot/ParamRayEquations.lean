/- Degree-d adaptation of Kaarel Kurik, Apache-2.0; pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Actual critical hit depth equation and unique roots near ±πi. -/
module
public import GeneralMultibrot.ParamRayDepthLimits

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]

open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)

/-- `±iπ` -/
noncomputable def pm (b : Bool) : ℂ := if b then π * I else -(π * I)

lemma norm_pm (b : Bool) : ‖pm b‖ = π := by cases b <;> simp [pm, abs_of_pos Real.pi_pos]

lemma norm_tpi : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
  rw [norm_div, norm_one]; simp [abs_of_pos Real.pi_pos]

/-- at the time ratio `1` the right side of (17.2) is `∓1/2 + a/(2πi)` -/
lemma rhs_one (b : Bool) {a : ℂ} (ha : ‖a‖ < 2 * π) : rhs b 1 a = 1 / (2 * π * I) * (a - pm b) := by
  have h : ell (-((1 : ℝ) : ℂ) * a) - ell a = -a := by
    rw [ell_neg ha, ofReal_one, neg_one_mul]; ring
  have h2 : rhs b 1 a = sg b - 1 / (2 * π * I) * (ell (-((1 : ℝ) : ℂ) * a) - ell a) := by
    rw [rhs, Real.log_one]; push_cast; ring
  rw [h2, h]
  have h3 := I_ne_zero
  have h4 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  cases b <;> simp only [sg, pm, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring

namespace Full
variable {C Λ : ℝ}

lemma near_aff₀ (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ, K₀ * X.U ≤ J → ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b,
      ∀ a ∈ closedBall (pm b) (9 / 8), ‖a / J‖ < rad Λ ∧ X.G (a / J) 0 < (Deg.d:ℝ)^ (-(X.n * s)) ∧ X.e J (a / J) ≠ 0 ∧
        ‖X.lhs b J s (a / J) - 1 / (2 * π * I) * (a - pm b)‖ ≤ κ := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  set K : Set (ℝ × ℂ) := Icc 1 (5 / 4) ×ˢ (closedBall (pm true) (9 / 8) ∪ closedBall (pm false) (9 / 8)) with hK
  have hKc : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
  have hnorm : ∀ b, ∀ a ∈ closedBall (pm b) (9 / 8), ‖a‖ ≤ π + 9 / 8 := fun b a ha => by
    rw [mem_closedBall_iff_norm] at ha
    have := norm_le_norm_add_norm_sub' a (pm b)
    rw [norm_pm] at this; linarith
  have hKn : ∀ t ∈ K, ‖t.2‖ ≤ π + 9 / 8 := fun t ht => ht.2.elim (hnorm true t.2) (hnorm false t.2)
  have hKD : K ⊆ Dm := fun t ht => by
    refine ⟨by linarith [ht.1.1], ?_⟩
    have h1 := hKn t ht
    have h2 : max 1 t.1 ≤ 5 / 4 := max_le (by norm_num) ht.1.2
    calc ‖t.2‖ * max 1 t.1 ≤ (π + 9 / 8) * (5 / 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ < 2 * π := by linarith
  obtain ⟨k₀, K₀, hK₀, H⟩ := prop_17_10 (hReal := hReal) hC hS hE hKc hKD (half_pos hκ)
  -- `σ → 1`
  have huc : ∀ b, ∃ η > 0, ∀ σ a, (σ, a) ∈ K → |σ - 1| < η → ‖rhs b σ a - rhs b 1 a‖ < κ / 2 := fun b => by
    have h1 := hKc.uniformContinuousOn_of_continuous ((rhs_cont b).mono hKD)
    obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 (κ / 2) (half_pos hκ)
    refine ⟨η, hη, fun σ a h h3 => ?_⟩
    have := h2 (σ, a) h (1, a) ⟨⟨le_rfl, by norm_num⟩, h.2⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h3)
    rwa [dist_eq_norm] at this
  obtain ⟨η₁, hη₁, u1⟩ := huc true
  obtain ⟨η₂, hη₂, u2⟩ := huc false
  refine ⟨k₀, max K₀ (max 8 (4 / min η₁ η₂)), hK₀.trans (le_max_left _ _), fun X hX hk J hJ s hs b a ha => ?_⟩
  have hU := X.one_le
  have hm : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have j1 : K₀ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hJ
  have j2 : max 8 (4 / min η₁ η₂) ≤ J := by
    refine le_trans ?_ hJ
    have h1 := le_max_right K₀ (max 8 (4 / min η₁ η₂))
    have h2 : (8 : ℝ) ≤ max 8 (4 / min η₁ η₂) := le_max_left _ _
    nlinarith
  have j3 : (8 : ℝ) ≤ J := (le_max_left _ _).trans j2
  have j4 := (le_max_right _ _).trans j2
  rw [div_le_iff₀ hm] at j4
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hσ1 : 1 ≤ s / J := by rw [le_div_iff₀ hJ0]; linarith [hs.1]
  have hσ2 : s / J ≤ 5 / 4 := by rw [div_le_iff₀ hJ0]; linarith [hs.2]
  have hσ3 : |s / J - 1| < min η₁ η₂ := by
    rw [abs_of_nonneg (by linarith), sub_lt_iff_lt_add, div_lt_iff₀ hJ0]; nlinarith [hs.2]
  have hmem : (s / J, (J : ℂ) * (a / J)) ∈ K := by
    rw [mul_div_cancel₀ _ hJc]
    exact ⟨⟨hσ1, hσ2⟩, by cases b; exacts [Or.inr ha, Or.inl ha]⟩
  obtain ⟨g1, g2, g3, g4, -, -⟩ := H X hX hk J j1 b s (a / J) hmem
  rw [mul_div_cancel₀ _ hJc] at g4 hmem
  have g5 : ‖rhs b (s / J) a - rhs b 1 a‖ < κ / 2 := by
    cases b
    exacts [u2 _ _ hmem (hσ3.trans_le (min_le_right _ _)), u1 _ _ hmem (hσ3.trans_le (min_le_left _ _))]
  rw [rhs_one b ((hKn _ hmem).trans_lt (by linarith))] at g5
  refine ⟨g1, g2, g3, ?_⟩
  have := norm_add_le (X.lhs b J s (a / J) - rhs b (s / J) a) (rhs b (s / J) a - 1 / (2 * π * I) * (a - pm b))
  rw [sub_add_sub_cancel] at this
  linarith

/-- (17.2) at time ratios in `[1, 1 + 2/J]`, near `a = ±iπ`: the left side is close to `(a ∓ iπ)/(2πi)`, with the derivative -/
lemma near_aff (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ, K₀ * X.U ≤ J → ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b,
      ∀ a ∈ closedBall (pm b) 1, ‖a / J‖ < rad Λ ∧ X.G (a / J) 0 < (Deg.d:ℝ)^ (-(X.n * s)) ∧ X.e J (a / J) ≠ 0 ∧
        ‖X.lhs b J s (a / J) - 1 / (2 * π * I) * (a - pm b)‖ ≤ κ ∧
        DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) a ∧
        ‖deriv (fun a : ℂ => X.lhs b J s (a / J)) a - 1 / (2 * π * I)‖ ≤ κ := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := near_aff₀ (hReal := hReal) hC hS hE (κ := κ / 8) (by positivity)
  refine ⟨k₀, K₀, hK₀, fun X hX hk J hJ s hs b a ha => ?_⟩
  have hsub : closedBall a (1 / 8) ⊆ closedBall (pm b) (9 / 8) := closedBall_subset_closedBall' (by
    rw [mem_closedBall] at ha; linarith)
  have hd : ∀ a ∈ closedBall (pm b) (9 / 8), DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) a := fun a ha => by
    obtain ⟨g1, g2, g3, -⟩ := H X hX hk J hJ s hs b a ha
    exact DifferentiableAt.comp (g := X.lhs b J s) (f := fun a : ℂ => a / J) a (X.lhs_an (hReal := hReal) hC hS b g1 g2 g3).differentiableAt (by fun_prop)
  have hself := hsub (mem_closedBall_self (by norm_num))
  obtain ⟨g1, g2, g3, g4⟩ := H X hX hk J hJ s hs b a hself
  refine ⟨g1, g2, g3, by linarith, hd _ hself, ?_⟩
  have h1 : HasDerivAt (fun a : ℂ => 1 / (2 * π * I) * (a - pm b)) (1 / (2 * π * I)) a := by
    simpa using ((hasDerivAt_id a).sub_const (pm b)).const_mul (1 / (2 * π * I) : ℂ)
  have h2 := ((hd _ hself).hasDerivAt.fun_sub h1).deriv
  rw [← h2]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := κ / 8) (by norm_num : (0 : ℝ) < 1 / 8)
    (DifferentiableOn.diffContOnCl ?_) fun a ha => ?_).trans (by linarith)
  · rw [closure_ball _ (by norm_num)]
    exact fun a ha => ((hd a (hsub ha)).fun_sub (by fun_prop)).differentiableWithinAt
  · exact (H X hX hk J hJ s hs b a (hsub (sphere_subset_closedBall ha))).2.2.2

/-- `a` solves the equation of 17.11 with the index `J` and `d = J + s` -/
def IsZ (X : Full C Λ) (b : Bool) (J : ℕ) (s : ℝ) (a : ℂ) : Prop := ‖a - pm b‖ < 1 ∧ X.u J (a / J) = X.w b (a / J) s

/-- what is used of the equation at one index `J` -/
structure Eqn (X : Full C Λ) (J : ℕ) : Prop where
  pos : 8 ≤ J
  dom : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a ∈ closedBall (pm b) 1, ‖a / J‖ < rad Λ ∧ X.G (a / J) 0 < (Deg.d:ℝ)^ (-(X.n * s)) ∧
    X.e J (a / J) ≠ 0 ∧ DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) a ∧ deriv (fun a : ℂ => X.lhs b J s (a / J)) a ≠ 0
  low : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a ∈ closedBall (pm b) 1, ∀ a' ∈ closedBall (pm b) 1,
    1 / (4 * π) * ‖a - a'‖ ≤ ‖X.lhs b J s (a / J) - X.lhs b J s (a' / J)‖
  ex : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∃ a, X.IsZ b J s a

lemma lhs_zero {X : Full C Λ} {b : Bool} {J : ℕ} {s : ℝ} {v : ℂ} (he : X.e J v ≠ 0) : X.lhs b J s v = 0 ↔ X.u J v = X.w b v s := by
  rw [lhs, div_eq_zero_iff, or_iff_left he, sub_eq_zero, eq_comm]

/-- the contraction principle replaces Rouché's theorem -/
lemma exists_eqn (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ, K₀ * X.U ≤ J → X.Eqn J ∧
      ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a, X.IsZ b J s a → ‖a - pm b‖ < δ := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hn := norm_tpi
  have hm0 : (0 : ℝ) < 1 / (4 * π) := by positivity
  have hmm : 1 / (2 * π) = 2 * (1 / (4 * π)) := by field_simp; ring
  set κ := min (1 / (4 * π) / 2) (δ * (1 / (4 * π))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / (4 * π) / 2 := min_le_left _ _
  have hκ2 : κ ≤ δ * (1 / (4 * π)) := min_le_right _ _
  have hmne : (1 / (2 * π * I) : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
  obtain ⟨k₀, K₀, hK₀, H⟩ := near_aff (hReal := hReal) hC hS hE hκ0
  refine ⟨k₀, max K₀ 8, hK₀.trans (le_max_left _ _), fun X hX hk J hJ => ?_⟩
  have hU := X.one_le
  have j1 : K₀ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hJ
  have j2 : (8 : ℝ) ≤ J := by nlinarith [le_max_right K₀ 8]
  have H := H X hX hk J j1
  have hinc : ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a ∈ closedBall (pm b) 1, ∀ a' ∈ closedBall (pm b) 1,
      ‖X.lhs b J s (a / J) - X.lhs b J s (a' / J) - 1 / (2 * π * I) * (a - a')‖ ≤ ‖(1 / (2 * π * I) : ℂ)‖ / 2 * ‖a - a'‖ :=
    fun s hs b a ha a' ha' => by
      refine (Passage.incr (convex_closedBall _ _) (fun a ha => (H s hs b a ha).2.2.2.2.1.hasDerivAt)
        (fun a ha => (H s hs b a ha).2.2.2.2.2) ha ha').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hn, hmm]; linarith
  refine ⟨⟨by exact_mod_cast j2, fun s hs b a ha => ?_, fun s hs b a ha a' ha' => ?_, fun s hs b => ?_⟩, fun s hs b a ha => ?_⟩
  · obtain ⟨g1, g2, g3, -, g5, g6⟩ := H s hs b a ha
    refine ⟨g1, g2, g3, g5, fun h => ?_⟩
    rw [h, zero_sub, norm_neg, hn] at g6; linarith
  · have := (Passage.lips (hinc s hs b a ha a' ha')).1
    rw [hn, hmm] at this; linarith
  · obtain ⟨a, ha, h0⟩ := Passage.solve (f := fun a => X.lhs b J s (a / J)) (c := pm b) (m := 1 / (2 * π * I)) (β := 0) (r := 1 / 2)
      (by norm_num) hmne (fun x hx y hy => hinc s hs b x (closedBall_subset_closedBall (by norm_num) hx) y
        (closedBall_subset_closedBall (by norm_num) hy)) (by
        have := (H s hs b (pm b) (mem_closedBall_self zero_le_one)).2.2.2.1
        rw [sub_self, mul_zero] at this
        rw [hn, hmm]; linarith)
    have ha1 : a ∈ closedBall (pm b) 1 := closedBall_subset_closedBall (by norm_num) ha
    rw [mem_closedBall_iff_norm] at ha
    exact ⟨a, by linarith, (lhs_zero (H s hs b a ha1).2.2.1).1 h0⟩
  · obtain ⟨-, -, g3, g4, -⟩ := H s hs b a (by rw [mem_closedBall_iff_norm]; exact ha.1.le)
    rw [(lhs_zero g3).2 ha.2, zero_sub, norm_neg, norm_mul, hn, hmm] at g4
    by_contra! h
    nlinarith

namespace Eqn
variable {X : Full C Λ} {J : ℕ} (Q : X.Eqn J)
include Q

lemma uniq {b : Bool} {s : ℝ} (hs : s ∈ Icc (J : ℝ) (J + 2)) {a a' : ℂ} (h : X.IsZ b J s a) (h' : X.IsZ b J s a') : a = a' := by
  have m1 : a ∈ closedBall (pm b) 1 := by rw [mem_closedBall_iff_norm]; exact h.1.le
  have m2 : a' ∈ closedBall (pm b) 1 := by rw [mem_closedBall_iff_norm]; exact h'.1.le
  have h1 := Q.low s hs b a m1 a' m2
  rw [(lhs_zero (Q.dom s hs b a m1).2.2.1).2 h.2, (lhs_zero (Q.dom s hs b a' m2).2.2.1).2 h'.2, sub_zero, norm_zero] at h1
  have h2 : (0 : ℝ) < 1 / (4 * π) := by have := Real.pi_pos; positivity
  have h3 : ‖a - a'‖ ≤ 0 := by nlinarith [norm_nonneg (a - a')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

lemma J_pos : (0 : ℝ) < J := by have := Q.pos; exact_mod_cast (by omega : 0 < J)

end Eqn

open Classical in
/-- the parameter `v = log μ` of the point `c^±(d)`: `v = a / J` with `J = ⌊d/2⌋` and the solution `a` in `|a ∓ iπ| < 1` of
`u_J = w^±(d - J)` -/
noncomputable def vp (X : Full C Λ) (b : Bool) (d : ℝ) : ℂ :=
  if h : ∃ a, X.IsZ b ⌊d / 2⌋₊ (d - ⌊d / 2⌋₊) a then h.choose / ⌊d / 2⌋₊ else 0

/-- the parameter `c^±(d)` -/
noncomputable def cpt (X : Full C Λ) (b : Bool) (d : ℝ) : ℂ := X.Y.ψ (exp (X.vp b d))

lemma floor_half {d : ℝ} (hd : 0 ≤ d) : d - ⌊d / 2⌋₊ ∈ Icc (⌊d / 2⌋₊ : ℝ) (⌊d / 2⌋₊ + 2) := by
  have h1 := Nat.floor_le (by positivity : 0 ≤ d / 2)
  have h2 := Nat.lt_floor_add_one (d / 2)
  constructor <;> linarith

lemma floor_eq {J : ℕ} {d : ℝ} (h1 : 2 * (J : ℝ) ≤ d) (h2 : d < 2 * J + 2) : ⌊d / 2⌋₊ = J := by
  rw [Nat.floor_eq_iff (by have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
                           linarith)]
  constructor <;> linarith

lemma vp_spec {X : Full C Λ} {b : Bool} {d : ℝ} (hd : 0 ≤ d) (Q : X.Eqn ⌊d / 2⌋₊) :
    X.IsZ b ⌊d / 2⌋₊ (d - ⌊d / 2⌋₊) (⌊d / 2⌋₊ * X.vp b d) := by
  have h := Q.ex _ (floor_half hd) b
  have h1 : X.vp b d = h.choose / ⌊d / 2⌋₊ := by unfold vp; exact dite_eq_left h
  have h2 : (⌊d / 2⌋₊ : ℂ) ≠ 0 := by exact_mod_cast Q.J_pos.ne'
  rw [h1, mul_div_cancel₀ _ h2]
  exact h.choose_spec

/-- depth of the critical point at a solution -/
lemma depth {X : Full C Λ} {b : Bool} {J : ℕ} {s : ℝ} {v : ℂ} (hv : ‖v‖ < rad Λ) (hG : X.G v 0 < (Deg.d:ℝ)^ (-(X.n * s)))
    (h : X.u J v = X.w b v s) : X.G v 0 = (Deg.d:ℝ)^ (-(X.n * (J + s))) := by
  have T := X.bot v hv
  have h1 := T.G_iter 0 (J * X.n)
  rw [← u_eq, h, w, T.green _ (by rwa [dp_re]), dp_re] at h1
  have h2 : (Deg.d:ℝ)^ (-(X.n * s)) = (Deg.d:ℝ)^(J * X.n) * (Deg.d:ℝ)^ (-(X.n * (J + s))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega))]; congr 1; push_cast; ring
  rw [h2] at h1
  exact (mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (show Deg.d≠0 by have:=Deg.hd;omega))) h1).symm

/-- **Proposition 17.11(a), (b)**. (b) is the case `δ = 1/4`; as `δ > 0` is arbitrary, `a = ±iπ + o(1)`. `k₀` and `K₀` depend on the
class and on `δ` only. The solution is `v = vp b d`, with `a = Jv`, `J = ⌊d/2⌋`. "Simple" is said for the equation itself. -/
theorem prop_17_11_ab (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ d : ℝ, K₀ * X.U ≤ d → ∀ b, ∀ J : ℕ, J = ⌊d / 2⌋₊ →
      (∀ v : ℂ, ‖J * v - pm b‖ < 1 → (X.G v 0 < (Deg.d:ℝ)^ (-(X.n * (d - J))) ∧ (X.u J v = X.w b v (d - J) ↔ v = X.vp b d))) ∧
      ‖J * X.vp b d - pm b‖ < min 1 δ ∧ ‖X.vp b d‖ < rad Λ ∧ ‖X.vp b d‖ ≤ (π + δ) / J ∧
      X.u J (X.vp b d) = X.w b (X.vp b d) (d - J) ∧
      deriv (fun a : ℂ => X.w b (a / J) (d - J) - X.u J (a / J)) (J * X.vp b d) ≠ 0 ∧
      X.G (X.vp b d) 0 = (Deg.d:ℝ)^ (-(X.n * d)) := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_eqn (hReal := hReal) hC hS hE hδ
  refine ⟨k₀, 2 * K₀ + 2, by linarith, fun X hX hk d hd b J hJd => ?_⟩
  have hU := X.one_le
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hJ : K₀ * X.U ≤ J := by
    have := Nat.lt_floor_add_one (d / 2)
    rw [← hJd] at this; nlinarith
  obtain ⟨Q, hQ⟩ := H X hX hk J hJ
  have hJ0 := Q.J_pos
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hs : d - J ∈ Icc (J : ℝ) (J + 2) := by rw [hJd]; exact floor_half hd0
  have hz : X.IsZ b J (d - J) (J * X.vp b d) := by subst hJd; exact vp_spec hd0 Q
  have hzm : (J : ℂ) * X.vp b d ∈ closedBall (pm b) 1 := by rw [mem_closedBall_iff_norm]; exact hz.1.le
  have hz2 := hz.2
  obtain ⟨g1, g2, g3, g4, g5⟩ := Q.dom _ hs b _ hzm
  have hw := hQ _ hs b _ hz
  have e1 : (J : ℂ) * X.vp b d / J = X.vp b d := mul_div_cancel_left₀ _ hJc
  have g3' := g3
  rw [e1] at g1 g2 g3 hz2
  refine ⟨fun v hv => ⟨?_, fun h => ?_, fun h => h ▸ hz2⟩, lt_min hz.1 hw, g1, ?_, hz2, ?_, ?_⟩
  · have := (Q.dom _ hs b (J * v) (by rw [mem_closedBall_iff_norm]; exact hv.le)).2.1
    rwa [mul_div_cancel_left₀ _ hJc] at this
  · exact mul_left_cancel₀ hJc (Q.uniq hs ⟨hv, by rwa [mul_div_cancel_left₀ _ hJc]⟩ hz)
  · have := norm_le_norm_add_norm_sub' ((J : ℂ) * X.vp b d) (pm b)
    rw [norm_pm, norm_mul, norm_natCast] at this
    rw [le_div_iff₀ hJ0]; linarith
  · set A := (J : ℂ) * X.vp b d with hA
    have he : DifferentiableAt ℂ (fun a : ℂ => X.e J (a / J)) A :=
      DifferentiableAt.comp (g := X.e J) (f := fun a : ℂ => a / J) A (X.e_an hReal hC hS J (by rwa [e1])).differentiableAt (by fun_prop)
    have h1 := (g4.hasDerivAt.mul he.hasDerivAt).congr_of_eventuallyEq (f₁ := fun a : ℂ => X.w b (a / J) (d - J) - X.u J (a / J)) (by
      filter_upwards [he.continuousAt.eventually_ne g3'] with a ha
      simp only [Pi.mul_apply, lhs]; rw [div_mul_cancel₀ _ ha])
    rw [h1.deriv, (lhs_zero g3').2 hz.2, zero_mul, add_zero]
    exact mul_ne_zero g5 g3'
  · rw [depth g1 g2 hz2]; congr 3; ring

end Full
end GeneralMultibrot.ParamRays
