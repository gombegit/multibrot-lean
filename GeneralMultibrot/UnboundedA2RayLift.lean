/-
Private GeneralMultibrot research development.
Lemma A.2 §18 path lifting with control of the cusp coordinate,
Kurik MLC/LemmaA2.lean lines 4498--4666, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The proof is degree neutral once the true cusp chart and density
identities are supplied. License retained in ported/LICENSE-Kurik-Apache-2.0.
-/
module
public import GeneralMultibrot.UnboundedA2Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
/-! ## 18. The second case, Step 8: rays that leave `Ω` are long -/

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

/-- What is needed of one member of the sequence for lifting paths. -/
structure _root_.GeneralMultibrot.UnboundedA2.LiftOK (T : CuspTheory) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ) (n : ℕ) : Prop where
  zero : Qc T B j Y n 0 = 0
  mem : pt (B n) 0 ∈ Y n
  diff : DifferentiableOn ℂ (Qc T B j Y n) (ball 0 1)
  dens : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → dens T B j Y n (Qc T B j Y n t) * ‖deriv (Qc T B j Y n) t‖ = 1 / (‖t‖ * Real.log (1 / ‖t‖))
  lift : ∀ (x : ℂ) (r : ℝ), (∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖) → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
    Qc T B j Y n t ∈ ball x r → ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball x r) ∧ MapsTo σ (ball x r) (ball 0 1) ∧
      σ (Qc T B j Y n t) = t ∧ ∀ y ∈ ball x r, Qc T B j Y n (σ y) = y

lemma liftOK : ∀ᶠ n in 𝒰, LiftOK T B j Y n := by
  filter_upwards [S.Qc_zero, S.ev, S.Qc_diff, S.lift] with n h1 h2 h3 h4
  refine ⟨h1, h2.1 0, h3, fun t ht ht0 => ?_, h4⟩
  have h5 : HasDerivAt (Qc T B j Y n) (deriv (T.χ (Y n) (pt (B n) 0)) t / lm (B n) (j n) 0) t :=
    ((((T.diff _ _ h2.2.1 (h2.1 0)).differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt).sub_const _).div_const _
  have hl := S.ell_pos n
  rw [h5.deriv, dens, Qc, Psi_PsiI (B n) h2.2.2 (S.hj n), norm_div, lm_zero, ← T.isometry _ _ h2.2.1 (h2.1 0) t ht ht0]
  field_simp

end Setting

/-- One step of the lifting of a path: over a disk that avoids `Ψ⁻¹(Y)`. -/
lemma lift_step {n : ℕ} (h : LiftOK T B j Y n) {γ γ' : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b)
    (hγ : ∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s) (hfree : ∀ y ∈ Y n, κ ≤ ‖PsiI (B n) (j n) 0 y - γ a‖)
    (hκ : ∀ s ∈ Icc a b, γ s ∈ ball (γ a) κ)
    (hint : MeasureTheory.IntegrableOn (fun s => dens T B j Y n (γ s) * ‖γ' s‖) (Icc a b)) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1)
    (ht0 : t ≠ 0) (hta : Qc T B j Y n t = γ a) : ∃ t' ∈ ball (0 : ℂ) 1, t' ≠ 0 ∧ Qc T B j Y n t' = γ b ∧
      Real.log (1 / ‖t‖) * Real.exp (-∫ s in a..b, dens T B j Y n (γ s) * ‖γ' s‖) ≤ Real.log (1 / ‖t'‖) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  obtain ⟨σ, h1, h2, h3, h4⟩ := h.lift (γ a) κ hfree t ht ht0 (by rw [hta]; exact hκ a ha)
  rw [hta] at h3
  set w : ℝ → ℂ := fun s => σ (γ s)
  have hw1 : ∀ s ∈ Icc a b, w s ∈ ball (0 : ℂ) 1 := fun s hs => h2 (hκ s hs)
  have hQw : ∀ s ∈ Icc a b, Qc T B j Y n (w s) = γ s := fun s hs => h4 _ (hκ s hs)
  have hw0 : ∀ s ∈ Icc a b, w s ≠ 0 := fun s hs h0 => by
    have h5 := hQw s hs
    rw [h0, h.zero] at h5
    have h6 := hfree _ h.mem
    have h7 := hκ s hs
    rw [PsiI_pt] at h6
    rw [← h5, mem_ball_iff_norm] at h7
    exact absurd h7 (not_lt.2 h6)
  have hwd : ∀ s ∈ Icc a b, HasDerivAt w (deriv σ (γ s) * γ' s) s := fun s hs =>
    HasDerivAt.comp_of_eq (h₂ := σ) s (h1.differentiableAt (isOpen_ball.mem_nhds (hκ s hs))).hasDerivAt (hγ s hs) rfl
  have hspeed : ∀ s ∈ Icc a b, ‖deriv σ (γ s) * γ' s‖ / (‖w s‖ * Real.log (1 / ‖w s‖)) = dens T B j Y n (γ s) * ‖γ' s‖ :=
    fun s hs => by
      have h5 : HasDerivAt (fun y => Qc T B j Y n (σ y)) (deriv (Qc T B j Y n) (w s) * deriv σ (γ s)) (γ s) :=
        HasDerivAt.comp (h₂ := Qc T B j Y n) (γ s) (h.diff.differentiableAt (isOpen_ball.mem_nhds (hw1 s hs))).hasDerivAt
          (h1.differentiableAt (isOpen_ball.mem_nhds (hκ s hs))).hasDerivAt
      have h6 : HasDerivAt (fun y => Qc T B j Y n (σ y)) 1 (γ s) :=
        (hasDerivAt_id' (γ s)).congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds (hκ s hs)] with y hy using h4 y hy)
      have h7 := congrArg norm (h5.unique h6)
      rw [norm_mul, norm_one] at h7
      have h8 := h.dens (w s) (hw1 s hs) (hw0 s hs)
      rw [hQw s hs] at h8
      rw [div_eq_mul_one_div, ← h8, norm_mul]
      calc _ = (‖deriv (Qc T B j Y n) (w s)‖ * ‖deriv σ (γ s)‖) * (dens T B j Y n (γ s) * ‖γ' s‖) := by ring
        _ = _ := by rw [h7, one_mul]
  -- the function `log log (1/|w|)`
  set N : ℝ → ℝ := fun s => ‖w s‖ ^ 2
  have hN0 : ∀ s ∈ Icc a b, 0 < N s := fun s hs => by have := norm_pos_iff.2 (hw0 s hs); positivity
  have hN1 : ∀ s ∈ Icc a b, N s < 1 := fun s hs => by
    have h5 := mem_ball_zero_iff.1 (hw1 s hs)
    have := norm_nonneg (w s)
    simp only [N]; nlinarith
  have hlogN : ∀ s ∈ Icc a b, Real.log (N s) < 0 := fun s hs => Real.log_neg (hN0 s hs) (hN1 s hs)
  have hlN : ∀ s, Real.log (N s) = -(2 * Real.log (1 / ‖w s‖)) := fun s => by
    simp only [N, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have hNd : ∀ s ∈ Icc a b, HasDerivAt N (2 * inner ℝ (w s) (deriv σ (γ s) * γ' s)) s := fun s hs => (hwd s hs).norm_sq
  have hUd : ∀ s ∈ Icc a b, HasDerivAt (fun s => -Real.log (-Real.log (N s)))
      (-(2 * inner ℝ (w s) (deriv σ (γ s) * γ' s) / N s / Real.log (N s))) s := fun s hs => by
    have h5 := (((hNd s hs).log (hN0 s hs).ne').fun_neg.log (neg_pos.2 (hlogN s hs)).ne').fun_neg
    convert h5 using 1
    rw [neg_div_neg_eq]
  have h5 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun s hs => (hUd s hs).continuousAt.continuousWithinAt) (fun s hs => (hUd s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    hint (fun s hs => by
      have hs := Ioo_subset_Icc_self hs
      rw [← hspeed s hs]
      have h6 := abs_real_inner_le_norm (w s) (deriv σ (γ s) * γ' s)
      have h7 := norm_pos_iff.2 (hw0 s hs)
      have h8 : 0 < Real.log (1 / ‖w s‖) := by have := hlogN s hs; rw [hlN] at this; linarith
      rw [hlN]
      set I₀ := inner ℝ (w s) (deriv σ (γ s) * γ' s)
      set d := ‖deriv σ (γ s) * γ' s‖
      have h9 : -(2 * I₀ / N s / -(2 * Real.log (1 / ‖w s‖))) = I₀ / (‖w s‖ ^ 2 * Real.log (1 / ‖w s‖)) := by
        simp only [N]; field_simp
      rw [h9, div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : I₀ ≤ ‖w s‖ * d := (le_abs_self _).trans h6
      calc I₀ * (‖w s‖ * Real.log (1 / ‖w s‖)) ≤ ‖w s‖ * d * (‖w s‖ * Real.log (1 / ‖w s‖)) := by gcongr
        _ = _ := by ring)
  have hwa : w a = t := h3
  refine ⟨w b, hw1 b hb, hw0 b hb, hQw b hb, ?_⟩
  have e1 : 0 < -Real.log (N a) := neg_pos.2 (hlogN a ha)
  have e2 : 0 < -Real.log (N b) := neg_pos.2 (hlogN b hb)
  have h6 : Real.log (-Real.log (N a)) + -(∫ s in a..b, dens T B j Y n (γ s) * ‖γ' s‖) ≤ Real.log (-Real.log (N b)) := by
    linarith
  have h7 := Real.exp_le_exp.2 h6
  rw [Real.exp_add, Real.exp_log e1, Real.exp_log e2, hlN, hlN, hwa] at h7
  linarith

/-- **Lifting of a path, with control of the end point** (Step 3 of the paper, "Lifting"). -/
theorem ray_lift {n : ℕ} (h : LiftOK T B j Y n) {γ γ' : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (hγ : ∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s) (hfree : ∀ s ∈ Icc a b, ∀ y ∈ Y n, κ ≤ ‖PsiI (B n) (j n) 0 y - γ s‖)
    (hcont : ContinuousOn (fun s => dens T B j Y n (γ s) * ‖γ' s‖) (Icc a b)) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1)
    (ht0 : t ≠ 0) (hta : Qc T B j Y n t = γ a) : ∃ t' ∈ ball (0 : ℂ) 1, t' ≠ 0 ∧ Qc T B j Y n t' = γ b ∧
      Real.log (1 / ‖t‖) * Real.exp (-∫ s in a..b, dens T B j Y n (γ s) * ‖γ' s‖) ≤ Real.log (1 / ‖t'‖) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) (f := γ)
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, huc⟩ := huc κ hκ
  suffices H : ∀ k : ℕ, ∀ s ∈ Icc a b, s ≤ a + k * (η / 2) → ∃ t' ∈ ball (0 : ℂ) 1, t' ≠ 0 ∧ Qc T B j Y n t' = γ s ∧
      Real.log (1 / ‖t‖) * Real.exp (-∫ s in a..s, dens T B j Y n (γ s) * ‖γ' s‖) ≤ Real.log (1 / ‖t'‖) by
    obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / (η / 2))
    exact H k b (right_mem_Icc.2 hab) (by rw [div_le_iff₀ (by positivity)] at hk; linarith)
  intro k
  induction k with
  | zero =>
    intro s hs hsa
    have : s = a := le_antisymm (by simpa using hsa) hs.1
    rw [this]
    exact ⟨t, ht, ht0, hta, by simp⟩
  | succ k ih =>
    intro s hs hsk
    set s' := max a (s - η / 2)
    have h1 : s' ≤ s := max_le hs.1 (by linarith)
    have hs' : s' ∈ Icc a b := ⟨le_max_left _ _, h1.trans hs.2⟩
    obtain ⟨t₁, g1, g2, g3, g4⟩ := ih s' hs' (max_le (le_add_of_nonneg_right (by positivity)) (by push_cast at hsk; linarith))
    have hsub : Icc s' s ⊆ Icc a b := Icc_subset_Icc hs'.1 hs.2
    have hic : ContinuousOn (fun s => dens T B j Y n (γ s) * ‖γ' s‖) (Icc s' s) := hcont.mono hsub
    obtain ⟨t₂, e1, e2, e3, e4⟩ := lift_step h h1 (fun v hv => hγ v (hsub hv)) (hfree s' hs') (fun v hv => by
      refine huc v (hsub hv) s' hs' ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
      have := le_max_right a (s - η / 2)
      have := hv.2
      simp only [s'] at *; linarith) (hic.integrableOn_compact isCompact_Icc) g1 g2 g3
    refine ⟨t₂, e1, e2, e3, le_trans ?_ e4⟩
    have i1 : IntervalIntegrable (fun s => dens T B j Y n (γ s) * ‖γ' s‖) MeasureTheory.volume a s' :=
      (hcont.mono (by rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc le_rfl hs'.2)).intervalIntegrable
    have i2 : IntervalIntegrable (fun s => dens T B j Y n (γ s) * ‖γ' s‖) MeasureTheory.volume s' s :=
      (by rw [uIcc_of_le h1]; exact hic : ContinuousOn _ (uIcc s' s)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, neg_add, Real.exp_add, ← mul_assoc]
    gcongr

/-- Eventually the sets `Ψ⁻¹(Y)` have points near all points of `Y_∞` in a given disk. -/
lemma Yinf_approx (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in 𝒰, ∀ x ∈ Yinf 𝒰 B j Y, ‖x‖ ≤ R →
    ∃ y ∈ Y n, ‖PsiI (B n) (j n) 0 y - x‖ < ε := by
  have hK : IsCompact (Yinf 𝒰 B j Y ∩ closedBall 0 R) := (isCompact_closedBall _ _).inter_left isClosed_Yinf
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (ε / 2)) fun x _ => ball_mem_nhds _ (half_pos hε)
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => (ht x hx).1 (ε / 2) (half_pos hε)] with n hn x hx hxR
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htK ⟨hx, by simpa using hxR⟩)
  obtain ⟨y, hy, hyz⟩ := hn z hz
  refine ⟨y, hy, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 y) z x
  rw [mem_ball, dist_comm, dist_eq_norm] at hxz
  linarith

end seq

end GeneralMultibrot.UnboundedA2
