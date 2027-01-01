/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Adapted degree-independent Section 2.8 / 8 from pinned MLC/Delay.lean
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The Schottky input below is a verified theorem, not an added axiom.
-/
module
public import GeneralMultibrot.ElementarySchottkyConsequences
public import GeneralMultibrot.UnboundedChartDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
namespace GeneralMultibrot.UnboundedDelaySchottky
set_option maxHeartbeats 2000000
lemma exists_log_ball {q:ℂ→ℂ} {a:ℂ} {R:ℝ} (hR:0<R)
    (hq:DifferentiableOn ℂ q (ball a R))
    (h0:∀ z∈ball a R,q z≠0):
    ∃ l:ℂ→ℂ,DifferentiableOn ℂ l (ball a R)∧∀ z∈ball a R,exp (l z)=q z:=by
  let V:=ball a R
  let _ : ContractibleSpace V := (convex_ball a R).contractibleSpace ⟨a,mem_ball_self hR⟩
  have hSC:IsSimplyConnected V := inferInstanceAs (SimplyConnectedSpace V)
  obtain ⟨L,hL,hEq⟩:=Complex.exists_continuousOn_eqOn_exp_comp hSC isOpen_ball hq.continuousOn
    (by rintro ⟨w,hw,hzero⟩;exact h0 w hw hzero)
  have hLd:DifferentiableOn ℂ L V:=by
    intro w hw
    have hh:(fun t=>Complex.exp (L t))=ᶠ[𝓝 w] q:=
      (isOpen_ball.eventually_mem hw).mono hEq
    exact (HasDerivAt.of_comp_left (hL.continuousAt (isOpen_ball.mem_nhds hw))
      (Complex.hasDerivAt_exp (L w)) ((hq.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
      (Complex.exp_ne_zero _) hh).differentiableAt.differentiableWithinAt
  exact ⟨L,hLd,hEq⟩

/-- `1 + |log |g||`, the quantity transported by (2.8). -/
noncomputable def U (z : ℂ) : ℝ := 1 + |Real.log ‖z‖|

lemma one_le_U (z : ℂ) : 1 ≤ U z := by unfold U; linarith [abs_nonneg (Real.log ‖z‖)]

/-- the one-sided quantity `1 + log⁺ |g|` -/
noncomputable def P (z : ℂ) : ℝ := 1 + max 0 (Real.log ‖z‖)

lemma one_le_P (z : ℂ) : 1 ≤ P z := by unfold P; linarith [le_max_left 0 (Real.log ‖z‖)]

lemma log_le_P (z : ℂ) : Real.log ‖z‖ ≤ P z := by unfold P; linarith [le_max_right 0 (Real.log ‖z‖)]

lemma U_eq (z : ℂ) : U z = max (P z) (P z⁻¹) := by
  unfold U P
  rw [norm_inv, Real.log_inv]
  rcases le_total 0 (Real.log ‖z‖) with h | h
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith : -Real.log ‖z‖ ≤ 0), max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith : 0 ≤ -Real.log ‖z‖), max_eq_right (by linarith)]

/-- **(2.8)** for one disk, one-sided: `1 + log⁺ |g|` grows at most by an absolute factor on the disk of half the radius. This
linear form follows from the qualitative Schottky theorem, applied to a root of `g`. -/
lemma stepP (hS : Schottky) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (g : ℂ → ℂ) (a : ℂ) (ρ : ℝ), 0 < ρ →
    DifferentiableOn ℂ g (ball a ρ) → (∀ z ∈ ball a ρ, g z ≠ 0 ∧ g z ≠ 1) →
    ∀ z ∈ ball a (ρ / 2), P (g z) ≤ Λ * P (g a) := by
  obtain ⟨S, h⟩ := GeneralMultibrot.ElementarySchottkyConsequences.Schottky.disk hS (Real.exp 1)
  have hS1 : 1 ≤ max S 1 := le_max_right _ _
  have hlS := Real.log_nonneg hS1
  refine ⟨1 + 2 * Real.log (max S 1), by linarith, fun g a ρ hρ hg h01 z hz => ?_⟩
  obtain ⟨l, hl, hle⟩ := exists_log_ball hρ hg fun z hz => (h01 z hz).1
  have hP := one_le_P (g a)
  set m : ℕ := ⌈max 0 (Real.log ‖g a‖)⌉₊ + 1 with hm
  have hm1 : Real.log ‖g a‖ ≤ m := (le_max_right 0 _).trans ((Nat.le_ceil _).trans (by rw [hm]; push_cast; linarith))
  have hm2 : (m : ℝ) ≤ 2 * P (g a) := by
    have := (Nat.ceil_lt_add_one (le_max_left 0 (Real.log ‖g a‖))).le
    rw [hm]; push_cast; unfold P; linarith [le_max_left 0 (Real.log ‖g a‖)]
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  -- the `m`-th root of `g` omits `0` and `1`
  have hpow : ∀ z ∈ ball a ρ, exp (l z / m) ^ m = g z := fun z hz => by
    rw [← exp_nat_mul, mul_div_cancel₀ _ hmc, hle z hz]
  have hnorm : ∀ z ∈ ball a ρ, Real.log ‖g z‖ = m * Real.log ‖exp (l z / m)‖ := fun z hz => by
    rw [← hpow z hz, norm_pow, Real.log_pow]
  have ha := mem_ball_self (x := a) hρ
  have hz' : z ∈ ball a ρ := ball_subset_ball (by linarith) hz
  have h1 := h (fun z => exp (l z / m)) a ρ hρ (hl.div_const _).cexp (fun z hz => ⟨exp_ne_zero _, fun h1 => by
    have := hpow z hz; rw [h1, one_pow] at this; exact (h01 z hz).2 this.symm⟩) (by
      rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 (exp_ne_zero _))]
      rw [hnorm a ha] at hm1
      exact le_of_mul_le_mul_left (by linarith) hm0) z hz
  have h2 : Real.log ‖exp (l z / m)‖ ≤ Real.log (max S 1) :=
    Real.log_le_log (norm_pos_iff.2 (exp_ne_zero _)) (h1.trans (le_max_left _ _))
  have h3 : Real.log ‖g z‖ ≤ 2 * Real.log (max S 1) * P (g a) := by rw [hnorm z hz']; nlinarith
  have h4 : max 0 (Real.log ‖g z‖) ≤ 2 * Real.log (max S 1) * P (g a) := max_le (by positivity) h3
  rw [show P (g z) = 1 + max 0 (Real.log ‖g z‖) from rfl, add_mul, one_mul]; linarith

/-- **(2.8)** for one disk: `1 + |log |g||` changes at most by an absolute factor on the disk of half the radius. -/
lemma step (hS : Schottky) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (g : ℂ → ℂ) (a : ℂ) (ρ : ℝ), 0 < ρ →
    DifferentiableOn ℂ g (ball a ρ) → (∀ z ∈ ball a ρ, g z ≠ 0 ∧ g z ≠ 1) →
    ∀ z ∈ ball a (ρ / 2), U (g z) ≤ Λ * U (g a) := by
  obtain ⟨Λ, hΛ, h⟩ := stepP hS
  refine ⟨Λ, hΛ, fun g a ρ hρ hg h01 z hz => ?_⟩
  have h1 := h g a ρ hρ hg h01 z hz
  have h2 := h (fun z => (g z)⁻¹) a ρ hρ (hg.inv fun z hz => (h01 z hz).1)
    (fun z hz => ⟨inv_ne_zero (h01 z hz).1, by simpa using (h01 z hz).2⟩) z hz
  rw [U_eq, U_eq]
  exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)))

/-- (2.8) along a segment of bounded length, at a fixed distance from the boundary; one-sided. -/
lemma along (hS : Schottky) (ρ ℓ : ℝ) (hρ : 0 < ρ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (g : ℂ → ℂ) (a b : ℂ), ‖b - a‖ ≤ ℓ →
    (∀ x ∈ segment ℝ a b, DifferentiableOn ℂ g (ball x ρ) ∧ ∀ z ∈ ball x ρ, g z ≠ 0 ∧ g z ≠ 1) →
    P (g b) ≤ Λ * P (g a) := by
  obtain ⟨Λ, hΛ, h⟩ := stepP hS
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ℓ / ρ)
  refine ⟨Λ ^ (N + 1), one_le_pow₀ hΛ, fun g a b hab hg => ?_⟩
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let x : ℕ → ℂ := fun j => a + ((j : ℝ) / (N + 1) : ℝ) • (b - a)
  have hx : ∀ j ≤ N + 1, x j ∈ segment ℝ a b := fun j hj => by
    rw [segment_eq_image']
    refine ⟨(j : ℝ) / (N + 1), ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one hN0]; exact_mod_cast hj
  have hstep : ∀ j, ‖x (j + 1) - x j‖ < ρ / 2 := fun j => by
    have e : x (j + 1) - x j = ((1 : ℝ) / (N + 1) : ℝ) • (b - a) := by
      simp only [x]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hN0 (by norm_num)]
    have h2 : 2 * ℓ < N * ρ := by rwa [div_lt_iff₀ hρ] at hN
    nlinarith
  have key : ∀ j ≤ N + 1, P (g (x j)) ≤ Λ ^ j * P (g a) := fun j => by
    induction j with
    | zero => intro _; simp [x]
    | succ j ih =>
      intro hj
      have h1 := h g (x j) ρ hρ (hg _ (hx j (by omega))).1 (hg _ (hx j (by omega))).2 (x (j + 1))
        (by rw [mem_ball_iff_norm]; exact hstep j)
      calc _ ≤ Λ * (Λ ^ j * P (g a)) := h1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
        _ = _ := by ring
  have h1 := key (N + 1) le_rfl
  have : x (N + 1) = b := by
    simp only [x]; push_cast; rw [div_self hN0.ne', one_smul]; ring
  rwa [this] at h1

/-- (2.8) on a punctured disk, along the radius from `ζ/2` to the unit point `ζ`, in both directions. The factor is a power of
`1/δ`: the segment has hyperbolic length `O(1 + log (1/δ))`. -/
lemma radial (hS : Schottky) : ∃ (C : ℝ) (E : ℕ), 1 ≤ C ∧ ∀ (δ : ℝ) (g : ℂ → ℂ) (ζ : ℂ), 0 < δ → δ ≤ 1 / 8 → ‖ζ‖ = 1 →
    (∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 + δ → DifferentiableAt ℂ g z ∧ g z ≠ 0 ∧ g z ≠ 1) →
    U (g ζ) ≤ C * (1 / δ) ^ E * U (g (ζ / 2)) ∧ U (g (ζ / 2)) ≤ C * (1 / δ) ^ E * U (g ζ) := by
  obtain ⟨Λ, hΛ, h⟩ := step hS
  have hΛ0 : 0 < Λ := by linarith
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  obtain ⟨E, hE⟩ := exists_nat_ge (Real.log Λ / Real.log (4 / 3))
  refine ⟨Λ, E, hΛ, fun δ g ζ hδ hδ8 hζ hg => ?_⟩
  -- one step between `t` and `t'`
  have hst : ∀ t t' : ℝ, 1 / 2 ≤ t → t ≤ 1 → |t' - t| ≤ (1 + δ - t) / 3 →
      U (g (t' * ζ)) ≤ Λ * U (g (t * ζ)) := by
    intro t t' ht ht1 htt
    have hsub : ∀ z ∈ ball ((t : ℂ) * ζ) (0.7 * (1 + δ - t)), z ≠ 0 ∧ ‖z‖ < 1 + δ := fun z hz => by
      rw [mem_ball_iff_norm] at hz
      have hn : ‖(t : ℂ) * ζ‖ = t := by rw [norm_mul, hζ, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
      constructor
      · rintro rfl
        rw [zero_sub, norm_neg, hn] at hz; linarith
      · have := norm_add_le (z - t * ζ) (t * ζ)
        rw [sub_add_cancel, hn] at this; linarith
    refine h g (t * ζ) (0.7 * (1 + δ - t)) (by linarith)
      (fun z hz => (hg z (hsub z hz).1 (hsub z hz).2).1.differentiableWithinAt)
      (fun z hz => (hg z (hsub z hz).1 (hsub z hz).2).2) _ ?_
    rw [mem_ball_iff_norm, ← sub_mul, norm_mul, hζ, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    linarith
  have key : ∀ (i : ℕ) (t : ℝ), 1 / 2 ≤ t → t ≤ 1 → (1 / 2 + δ) * (3 / 4) ^ i ≤ 1 + δ - t →
      U (g (t * ζ)) ≤ Λ ^ i * U (g ((1 / 2 : ℝ) * ζ)) ∧ U (g ((1 / 2 : ℝ) * ζ)) ≤ Λ ^ i * U (g (t * ζ)) := by
    intro i
    induction i with
    | zero =>
      intro t ht _ h1
      have : t = 1 / 2 := by rw [pow_zero, mul_one] at h1; linarith
      subst this; simp
    | succ i ih =>
      intro t ht ht1 h1
      set t' := max (1 / 2) (t - (1 + δ - t) / 3) with ht'
      have h2 : 1 / 2 ≤ t' := le_max_left _ _
      have h3 : t - (1 + δ - t) / 3 ≤ t' := le_max_right _ _
      have h4 : t' ≤ t := max_le ht (by linarith)
      have h5 : (1 / 2 + δ) * (3 / 4) ^ i ≤ 1 + δ - t' := by
        rcases max_cases (1 / 2) (t - (1 + δ - t) / 3) with ⟨h6, -⟩ | ⟨h6, -⟩
        · rw [ht', h6]
          have : (3 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        · rw [ht', h6]; rw [pow_succ] at h1; linarith
      obtain ⟨a1, a2⟩ := ih t' h2 (h4.trans ht1) h5
      have b1 := hst t' t h2 (h4.trans ht1) (by rw [abs_le]; constructor <;> linarith)
      have b2 := hst t t' ht ht1 (by rw [abs_le]; constructor <;> linarith)
      constructor
      · calc _ ≤ Λ * (Λ ^ i * U (g ((1 / 2 : ℝ) * ζ))) := b1.trans (mul_le_mul_of_nonneg_left a1 hΛ0.le)
          _ = _ := by ring
      · calc _ ≤ Λ ^ i * (Λ * U (g (t * ζ))) := a2.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
          _ = _ := by ring
  -- the number of steps
  set N := ⌈Real.log (1 / δ) / Real.log (4 / 3)⌉₊
  have hlδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hN1 : Real.log (1 / δ) ≤ N * Real.log (4 / 3) := by
    have := Nat.le_ceil (Real.log (1 / δ) / Real.log (4 / 3)); rwa [div_le_iff₀ hl43] at this
  have hN2 : (N : ℝ) ≤ Real.log (1 / δ) / Real.log (4 / 3) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : 1 / δ ≤ (4 / 3) ^ N := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]; exact hN1
  have h2 : (1 / 2 + δ) * (3 / 4) ^ N ≤ 1 + δ - 1 := by
    have h3 : (3 / 4 : ℝ) ^ N = ((4 / 3) ^ N)⁻¹ := by rw [← inv_pow]; norm_num
    have h4 : (3 / 4 : ℝ) ^ N ≤ δ := by
      rw [h3]; refine inv_le_of_inv_le₀ hδ ?_; rwa [← one_div]
    have : (0 : ℝ) ≤ (3 / 4) ^ N := by positivity
    nlinarith
  have h3 : Λ ^ N ≤ Λ * (1 / δ) ^ E := by
    have hlΛ := Real.log_nonneg hΛ
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hΛ0.ne' (by positivity), Real.log_pow, Real.log_pow]
    have h5 : Real.log Λ / Real.log (4 / 3) * Real.log (1 / δ) ≤ E * Real.log (1 / δ) := mul_le_mul_of_nonneg_right hE hlδ
    calc (N : ℝ) * Real.log Λ ≤ (Real.log (1 / δ) / Real.log (4 / 3) + 1) * Real.log Λ := mul_le_mul_of_nonneg_right hN2 hlΛ
      _ = Real.log Λ + Real.log Λ / Real.log (4 / 3) * Real.log (1 / δ) := by ring
      _ ≤ _ := by linarith
  obtain ⟨a1, a2⟩ := key N 1 (by norm_num) le_rfl h2
  have e1 : ((1 : ℝ) : ℂ) * ζ = ζ := by simp
  have e2 : ((1 / 2 : ℝ) : ℂ) * ζ = ζ / 2 := by push_cast; ring
  rw [e1, e2] at a1 a2
  exact ⟨a1.trans (mul_le_mul_of_nonneg_right h3 (by linarith [one_le_U (g (ζ / 2))])),
    a2.trans (mul_le_mul_of_nonneg_right h3 (by linarith [one_le_U (g ζ)]))⟩

/-- A function `q` with `q(0) = 0` that has no other zero and omits `1` is bounded on smaller disks: the branch of `log (1 - q)`
that vanishes at `0` omits `±2πi`. The bound does not depend on `q`. -/
lemma omit_bound (hS : Schottky) {R' R : ℝ} (hR' : 0 < R') (hR : R' < R) : ∃ C : ℝ, 0 < C ∧ ∀ q : ℂ → ℂ,
    DifferentiableOn ℂ q (ball 0 R) → q 0 = 0 → (∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → q z ≠ 0) → (∀ z ∈ ball (0 : ℂ) R, q z ≠ 1) →
    ∀ z ∈ ball (0 : ℂ) R', ‖q z‖ ≤ C * ‖z‖ := by
  obtain ⟨S, h⟩ := GeneralMultibrot.ElementarySchottkyConsequences.Schottky.along hS 1 (R - R') R' (by linarith)
  set K := Real.exp (2 * π * (2 * |S| + 1)) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K / R', by positivity, fun q hq h0 hne h1 => ?_⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
  obtain ⟨l, hl, hle⟩ := exists_log_ball (by linarith : 0 < R) (q := fun z => 1 - q z) (hq.const_sub 1)
    fun z hz => sub_ne_zero.2 (h1 z hz).symm
  -- normalize the branch
  have hle0 : exp (l 0) = 1 := by rw [hle 0 h00, h0, sub_zero]
  set L : ℂ → ℂ := fun z => l z - l 0 with hL
  have hLe : ∀ z ∈ ball (0 : ℂ) R, exp (L z) = 1 - q z := fun z hz => by
    rw [hL]; simp only; rw [exp_sub, hle0, div_one, hle z hz]
  have hL0 : L 0 = 0 := sub_self _
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have homit : ∀ z ∈ ball (0 : ℂ) R, ∀ m : ℤ, m ≠ 0 → L z ≠ m * (2 * π * I) := by
    intro z hz m hm he
    have h3 : exp (L z) = 1 := by rw [he]; exact exp_int_mul_two_pi_mul_I m
    have h4 : q z = 0 := by have := hLe z hz; rw [h3] at this; linear_combination this
    have h5 : z = 0 := by by_contra h5; exact hne z hz h5 h4
    rw [h5, hL0] at he
    exact mul_ne_zero (by exact_mod_cast hm) h2pi he.symm
  -- `(L/(2πi) + 1)/2` omits `0` and `1`
  set g : ℂ → ℂ := fun z => (L z / (2 * π * I) + 1) / 2 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R) := ((((hl.sub_const _).div_const _).add_const _).div_const _)
  have hg01 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 ∧ g z ≠ 1 := fun z hz => by
    constructor
    · intro he
      refine homit z hz (-1) (by norm_num) ?_
      have h3 : L z / (2 * π * I) = -1 := by simp only [hg] at he; linear_combination 2 * he
      rw [div_eq_iff h2pi] at h3; rw [h3]; push_cast; ring
    · intro he
      refine homit z hz 1 (by norm_num) ?_
      have h3 : L z / (2 * π * I) = 1 := by simp only [hg] at he; linear_combination 2 * he
      rw [div_eq_iff h2pi] at h3; rw [h3]; push_cast; ring
  have hqb : ∀ z ∈ ball (0 : ℂ) R', ‖q z‖ ≤ K := by
    intro z hz
    have hz1 : ‖z‖ < R' := by simpa using hz
    have h3 := h g 0 z (by simpa using hz1.le) (fun x hx => ?_) (by simp only [hg, hL0]; norm_num)
    · have h4 : L z = (2 * g z - 1) * (2 * π * I) := by simp only [hg]; field_simp; ring
      have h5 : ‖L z‖ ≤ 2 * π * (2 * |S| + 1) := by
        rw [h4, norm_mul]
        have h6 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp
        have h7 : ‖2 * g z - 1‖ ≤ 2 * |S| + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_one, Complex.norm_ofNat]; linarith [le_abs_self S]
        rw [h6, mul_comm]; have := Real.pi_pos; gcongr
      have h8 : q z = 1 - exp (L z) := by rw [hLe z (ball_subset_ball hR.le hz)]; ring
      rw [h8, hK, add_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_exp]
      gcongr
      exact (re_le_norm _).trans h5
    · have hx1 : ‖x‖ ≤ ‖z‖ := by
        have := (convex_closedBall (0 : ℂ) ‖z‖).segment_subset (by simp) (by simp) hx
        simpa using this
      have hsub : ball x (R - R') ⊆ ball 0 R := fun w hw => by
        rw [mem_ball_iff_norm] at hw
        have := norm_add_le (w - x) x
        rw [sub_add_cancel] at this
        rw [mem_ball_zero_iff]; linarith
      exact ⟨hgd.mono hsub, fun w hw => hg01 w (hsub hw)⟩
  intro z hz
  have h3 := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) (hq.mono (ball_subset_ball hR.le))
    (fun w hw => by rw [mem_closedBall, h0, dist_zero_right]; exact hqb w hw) hz
  rwa [h0, dist_zero_right, dist_zero_right] at h3


/-- Harnack for the actual logarithm of a nonvanishing function bounded
above on the larger disk. Both directions are included. -/
lemma harnack_log {R ρ:ℝ} (hR:0<R) (hρ:ρ<R):
    ∃ T:ℝ,0<T∧∀ (W:ℂ→ℂ) (M:ℝ),0<M→
      DifferentiableOn ℂ W (ball 0 R)→(∀ z∈ball (0:ℂ) R,W z≠0∧‖W z‖<M)→
      ∀ u v:ℂ,‖u‖≤ρ→‖v‖≤ρ→u=0∨v=0→Real.log (M/‖W u‖)≤T*Real.log (M/‖W v‖):=by
  let T:=(R+max ρ 0)/(R-ρ)
  have hT:0<T:=div_pos (by positivity) (sub_pos.2 hρ)
  refine ⟨T,hT,?_⟩
  intro W M hM hW hW0 u v hu hv huv
  have hρ0:0≤ρ:=(norm_nonneg _).trans hu
  have hM0:(M:ℂ)≠0:=by exact_mod_cast hM.ne'
  obtain ⟨L,hL,hEq⟩:=exists_log_ball hR (q:=fun z=>(M:ℂ)/W z)
    ((differentiableOn_const _).div hW (fun z hz=>(hW0 z hz).1))
    (fun z hz=>div_ne_zero hM0 (hW0 z hz).1)
  have hRe:∀ z∈ball (0:ℂ) R,(L z).re=Real.log (M/‖W z‖):=by
    intro z hz
    have hh:=congrArg norm (hEq z hz)
    rw [norm_exp,norm_div,norm_real,Real.norm_of_nonneg hM.le] at hh
    rw [←hh,Real.log_exp]
  have hPos:∀ z∈ball (0:ℂ) R,0<(L z).re:=by
    intro z hz
    rw [hRe z hz]
    exact Real.log_pos ((one_lt_div (norm_pos_iff.2 (hW0 z hz).1)).2 (hW0 z hz).2)
  have hA:∀ z:ℂ,‖z‖≤ρ→
      (R-ρ)*(L z).re≤(R+ρ)*(L 0).re ∧
      (R-ρ)*(L 0).re≤(R+ρ)*(L z).re:=by
    intro z hz
    have hzB:z∈ball (0:ℂ) R:=mem_ball_zero_iff.2 (hz.trans_lt hρ)
    have h0B:(0:ℂ)∈ball (0:ℂ) R:=mem_ball_self hR
    have hb:=GeneralMultibrot.RayHarnack.re_bounds (hPos 0 h0B) (hPos z hzB) (norm_nonneg (z-0))
      (mem_ball_iff_norm.1 hzB) (GeneralMultibrot.RayHarnack.schwarz_half hL hPos hzB)
    rw [sub_zero] at hb
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith) (hPos z hzB).le).trans
        (hb.1.trans (mul_le_mul_of_nonneg_right (by linarith) (hPos 0 h0B).le))
    · exact (mul_le_mul_of_nonneg_right (by linarith) (hPos 0 h0B).le).trans
        (hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) (hPos z hzB).le))
  have hB:(R-ρ)*(L u).re≤(R+ρ)*(L v).re:=by
    rcases huv with rfl | rfl
    · exact (hA v hv).2
    · exact (hA u hu).1
  rw [hRe u (mem_ball_zero_iff.2 (hu.trans_lt hρ)),hRe v (mem_ball_zero_iff.2 (hv.trans_lt hρ))] at hB
  dsimp [T];rw [max_eq_left hρ0]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.2 hρ)]
  simpa [mul_comm] using hB

lemma U_two (z : ℂ) (hz : z ≠ 0) : U (2 * z) ≤ 2 * U z ∧ U z ≤ 2 * U (2 * z) := by
  have hl2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have h1 : Real.log ‖2 * z‖ = Real.log 2 + Real.log ‖z‖ := by
    rw [norm_mul, Complex.norm_ofNat, Real.log_mul two_ne_zero (norm_ne_zero_iff.2 hz)]
  unfold U
  rw [h1]
  have h2 := abs_add_le (Real.log 2) (Real.log ‖z‖)
  have h3 := abs_add_le (Real.log 2 + Real.log ‖z‖) (-Real.log 2)
  rw [add_neg_cancel_comm, abs_neg] at h3
  rw [abs_of_pos hl2] at h2 h3
  constructor <;> linarith [abs_nonneg (Real.log ‖z‖), abs_nonneg (Real.log 2 + Real.log ‖z‖)]

/-- a function that omits `0` and the value `μ`: comparison between `0` and the points of modulus `1/2`, and a lower bound at `0` -/
lemma omit_id (hS : Schottky) : ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ μ ∈ ball (0 : ℂ) 1, g μ ≠ 0 ∧ g μ ≠ μ) →
    1 ≤ C * ‖g 0‖ ∧ ∀ v : ℂ, ‖v‖ = 1 / 2 → U (g v) ≤ C * U (g 0) ∧ U (g 0) ≤ C * U (g v) := by
  obtain ⟨C₀, hC₀, hom⟩ := omit_bound hS (R' := 3 / 4) (R := 1) (by norm_num) (by norm_num)
  obtain ⟨T, hT, hha⟩ := harnack_log (R := 3 / 4) (ρ := 1 / 2) (by norm_num) (by norm_num)
  set M := C₀ + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  have hlM := Real.log_nonneg hM1
  have hK : 1 ≤ (1 + Real.log M) * (1 + T) := by nlinarith [mul_nonneg hlM hT.le]
  refine ⟨M + (1 + Real.log M) * (1 + T), by linarith, fun g hg hg0 => ?_⟩
  have hgi : DifferentiableOn ℂ (fun μ => (g μ)⁻¹) (ball 0 1) := hg.inv fun μ hμ => (hg0 μ hμ).1
  have h1 := hom (fun μ => μ * (g μ)⁻¹) (differentiableOn_id.mul hgi) (by simp)
    (fun μ hμ h => mul_ne_zero h (inv_ne_zero (hg0 μ hμ).1)) (fun μ hμ h => by
      rw [mul_inv_eq_one₀ (hg0 μ hμ).1] at h; exact (hg0 μ hμ).2 h.symm)
  have h2 : ∀ μ : ℂ, μ ≠ 0 → ‖μ‖ < 3 / 4 → ‖(g μ)⁻¹‖ ≤ C₀ := fun μ h0 hμ => by
    have h3 := h1 μ (by simpa using hμ)
    rw [norm_mul, mul_comm] at h3
    exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 h0)
  have h3 : ∀ μ : ℂ, ‖μ‖ < 3 / 4 → ‖(g μ)⁻¹‖ ≤ C₀ := fun μ hμ => by
    by_cases h0 : μ = 0
    · subst h0
      have h4 : Tendsto (fun μ => ‖(g μ)⁻¹‖) (𝓝[≠] 0) (𝓝 ‖(g 0)⁻¹‖) :=
        ((hgi.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h4 ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3 / 4))] with μ h5 h6
      exact h2 μ h5 (by simpa using h6)
    · exact h2 μ h0 hμ
  have hne : ∀ μ : ℂ, ‖μ‖ < 3 / 4 → g μ ≠ 0 := fun μ hμ => (hg0 μ (by rw [mem_ball_zero_iff]; linarith)).1
  have key : ∀ u v : ℂ, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → u = 0 ∨ v = 0 → U (g u) ≤ (1 + Real.log M) * (1 + T) * U (g v) := by
    intro u v hu hv huv
    have h4 := hha (fun μ => (g μ)⁻¹) M (by linarith) (hgi.mono (ball_subset_ball (by norm_num))) (fun z hz => by
      rw [mem_ball_zero_iff] at hz
      exact ⟨inv_ne_zero (hne z hz), (h3 z hz).trans_lt (by linarith)⟩) u v hu hv huv
    have h5 : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → Real.log (M / ‖(g w)⁻¹‖) = Real.log M + Real.log ‖g w‖ ∧ 0 ≤ Real.log M + Real.log ‖g w‖ := by
      intro w hw
      have h6 := norm_pos_iff.2 (hne w (by linarith))
      have h7 : Real.log (M / ‖(g w)⁻¹‖) = Real.log M + Real.log ‖g w‖ := by
        rw [norm_inv, div_inv_eq_mul, Real.log_mul (by linarith) h6.ne']
      refine ⟨h7, h7 ▸ Real.log_nonneg ?_⟩
      rw [one_le_div (by rw [norm_inv]; positivity)]; linarith [h3 w (by linarith)]
    obtain ⟨a1, a2⟩ := h5 u hu
    obtain ⟨b1, b2⟩ := h5 v hv
    rw [a1, b1] at h4
    have h8 := abs_nonneg (Real.log ‖g v‖)
    have h9 : |Real.log ‖g u‖| ≤ Real.log M + (Real.log M + Real.log ‖g u‖) := abs_le.2 ⟨by linarith, by linarith⟩
    have h10 := le_abs_self (Real.log ‖g v‖)
    have h11 : T * (Real.log M + Real.log ‖g v‖) ≤ T * (Real.log M + |Real.log ‖g v‖|) := by gcongr
    have h12 : (1 + Real.log M) * (1 + T) * (1 + |Real.log ‖g v‖|) = 1 + Real.log M + T * (Real.log M + |Real.log ‖g v‖|) + T +
        (1 + Real.log M) * |Real.log ‖g v‖| + T * Real.log M * |Real.log ‖g v‖| := by ring
    have h13 : 0 ≤ T * Real.log M * |Real.log ‖g v‖| := by positivity
    have h14 : 0 ≤ (1 + Real.log M) * |Real.log ‖g v‖| := by positivity
    unfold U
    rw [h12]; linarith
  have hn0 := norm_pos_iff.2 (hne 0 (by simp))
  constructor
  · have h4 := h3 0 (by simp)
    rw [norm_inv, inv_le_iff_one_le_mul₀ hn0] at h4
    nlinarith
  · intro v hv
    have a := key v 0 hv.le (by simp) (.inr rfl)
    have b := key 0 v (by simp) hv.le (.inl rfl)
    have := one_le_U (g 0); have := one_le_U (g v)
    constructor <;> nlinarith



/-- Actual quantitative comparison for a holomorphic function omitting
0 and its own argument on a slightly enlarged unit disk. The factor is
a polynomial in the reciprocal of the collar thickness. -/
theorem omitted_identity_collar :
    ∃ (C:ℝ) (E:ℕ),1≤C∧∀ δ:ℝ,0<δ→δ≤1/8→
      ∀ g:ℂ→ℂ,DifferentiableOn ℂ g (ball 0 (1+δ))→
      (∀ z∈ball (0:ℂ) (1+δ),g z≠0∧g z≠z)→
      1≤C*‖g 0‖ ∧ ∀ ζ:ℂ,‖ζ‖=1→
      U (g ζ)≤C*(1/δ)^E*U (g 0)∧U (g 0)≤C*(1/δ)^E*U (g ζ):=by
  obtain ⟨C₁,hC₁,h1⟩:=omit_id GeneralMultibrot.ElementarySchottkyConsequences.schottky
  obtain ⟨C₂,E,hC₂,h2⟩:=radial GeneralMultibrot.ElementarySchottkyConsequences.schottky
  refine ⟨2*C₁*C₂,E,by nlinarith [mul_le_mul hC₁ hC₂ zero_le_one (by linarith)],?_⟩
  intro δ hδ hδ8 g hg hO
  have hsub:ball (0:ℂ) 1⊆ball 0 (1+δ):=ball_subset_ball (by linarith)
  obtain ⟨ha,hb⟩:=h1 g (hg.mono hsub) (fun μ hμ=>hO μ (hsub hμ))
  refine ⟨ha.trans (by gcongr; nlinarith [mul_nonneg (show 0≤C₁ by linarith) (show 0≤C₂-1 by linarith)]),?_⟩
  intro ζ hζ
  obtain ⟨a2,a3⟩:=hb (ζ/2) (by rw [norm_div,hζ,Complex.norm_ofNat])
  obtain ⟨b1,b2⟩:=h2 δ (fun μ=>g μ/μ) ζ hδ hδ8 hζ fun μ h0 hμ=>by
    have hm:μ∈ball (0:ℂ) (1+δ):=mem_ball_zero_iff.2 hμ
    exact ⟨(hg.differentiableAt (isOpen_ball.mem_nhds hm)).div differentiableAt_id h0,
      div_ne_zero (hO μ hm).1 h0,fun he=>(hO μ hm).2 ((div_eq_one_iff_eq h0).1 he)⟩
  have e1:U (g ζ/ζ)=U (g ζ):=by unfold U;rw [norm_div,hζ,div_one]
  have e2aux:∀ x:ℂ,‖x/(ζ/2)‖=‖2*x‖:=by
    intro x
    rw [norm_div,norm_div,hζ,norm_mul,Complex.norm_ofNat]
    ring
  have e2:U (g (ζ/2)/(ζ/2))=U (2*g (ζ/2)):=by unfold U;rw [e2aux]
  simp only [e1,e2] at b1 b2
  obtain ⟨c1,c2⟩:=U_two (g (ζ/2)) (hO _ (mem_ball_zero_iff.2 (by rw [norm_div,hζ,Complex.norm_ofNat];linarith))).1
  have hc:0≤(1/δ)^E:=by positivity
  constructor
  · calc
      _≤C₂*(1/δ)^E*U (2*g (ζ/2)):=b1
      _≤C₂*(1/δ)^E*(2*(C₁*U (g 0))):=by gcongr;exact c1.trans (by gcongr)
      _=_:=by ring
  · calc
      _≤C₁*U (g (ζ/2)):=a3
      _≤C₁*(2*(C₂*(1/δ)^E*U (g ζ))):=by gcongr;exact c2.trans (by gcongr)
      _=_:=by ring

end GeneralMultibrot.UnboundedDelaySchottky
