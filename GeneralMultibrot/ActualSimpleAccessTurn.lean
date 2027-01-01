/- Adapted from Kaarel Kurik, MLC/PtZE.lean (pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0).
Simple actual access loops have winding at most one, without any
quadratic restriction. The checked Jordan index and logarithmic
winding are used, not an assumed Jordan index principle. -/
module
public import GeneralMultibrot.UnboundedJordanIndex
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalWinding GeneralMultibrot.UnboundedJordanIndex
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000
/-- **the change of the logarithm along the lift of a simple loop is at most one turn** -/
theorem actual_simple_access_turn_bound {p Lg : ℂ → ℂ} (hL : ContinuousOn Lg (ball 0 1)) {y₀ : ℂ} (hLe : ∀ u ∈ ball (0 : ℂ) 1, exp (Lg u) = p u - y₀) {w : ℝ → ℂ} (w1 : ContinuousOn w (Ioo 0 1)) (w2 : MapsTo w (Ioo 0 1) (ball 0 1)) (w3 : Tendsto w (𝓝[<] 1) (𝓝 0))
    (wi : InjOn (fun s => p (w s)) (Ioo 0 1)) (wn : ∀ s ∈ Ioo (0 : ℝ) 1, p (w s) ≠ p 0) {β : ℝ → ℂ} {δ : ℝ} (hδ : δ ≤ 1) (b1 : ContinuousOn β (Ioo 0 δ)) (b2 : MapsTo β (Ioo 0 δ) (ball 0 1)) (b3 : Tendsto β (𝓝[>] 0) (𝓝 0))
    (b4 : ∀ s ∈ Ioo 0 δ, p (β s) = p (w s)) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 δ) : ‖Lg (β s₀) - Lg (w s₀)‖ ≤ 2 * π := by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsub : Ioo 0 δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hδ
  set Δ := Lg (β s₀) - Lg (w s₀) with hΔ
  have hw : ContinuousOn (fun s => Lg (w s)) (Ioo 0 1) := hL.comp w1 w2
  have hb : ContinuousOn (fun s => Lg (β s)) (Ioo 0 δ) := hL.comp b1 b2
  have e1 : ∀ s ∈ Ioo 0 δ, Lg (β s) = Lg (w s) + Δ := fun s hs => by
    have := log_unique isPreconnected_Ioo hb (hw.mono hsub) (fun s hs => by rw [hLe _ (b2 hs), hLe _ (w2 (hsub hs)), b4 s hs]) hs hs₀
    rw [hΔ]; linear_combination -this
  have eΔ : exp Δ = 1 := by
    rw [hΔ, exp_sub, hLe _ (b2 hs₀), hLe _ (w2 (hsub hs₀)), b4 s₀ hs₀, div_self]
    rw [← hLe _ (w2 (hsub hs₀))]; exact exp_ne_zero _
  -- the logarithm along the loop
  set L : ℝ → ℂ := fun s => if s ≤ 0 then Lg 0 else if s < 1 then Lg (w s) + Δ else Lg 0 + Δ with hLd
  have L0 : L 0 = Lg 0 := by simp [hLd]
  have L1 : L 1 = Lg 0 + Δ := by simp [hLd]
  have Lm : ∀ s ∈ Ioo (0 : ℝ) 1, L s = Lg (w s) + Δ := fun s hs => by simp only [hLd]; rw [ite_eq_right (not_le.2 hs.1), ite_eq_left hs.2]
  have Lg0 : Tendsto Lg (𝓝 0) (𝓝 (Lg 0)) := (hL 0 b0).continuousAt (isOpen_ball.mem_nhds b0)
  have Lc : ContinuousOn L (Icc 0 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | h0
    · refine ContinuousWithinAt.mono (t := Ici 0) ?_ Icc_subset_Ici_self
      rw [← insert_Ioi, continuousWithinAt_insert_self]
      change Tendsto _ _ (𝓝 (L 0)); rw [L0]
      exact (Lg0.comp b3).congr' (by filter_upwards [Ioo_mem_nhdsGT (hs₀.1.trans hs₀.2)] with s hs; rw [Lm s (hsub hs), ← e1 s hs]; rfl)
    rcases hs.2.eq_or_lt with rfl | h1
    · refine ContinuousWithinAt.mono (t := Iic 1) ?_ Icc_subset_Iic_self
      rw [← insert_Iio, continuousWithinAt_insert_self]
      change Tendsto _ _ (𝓝 (L 1)); rw [L1]
      exact ((Lg0.comp w3).add_const Δ).congr' (by filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs; rw [Lm s hs]; rfl)
    · have h5 : Ioo (0 : ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨h0, h1⟩
      exact (((hw.continuousAt h5).add_const Δ).congr (by filter_upwards [h5] with s hs using (Lm s hs).symm)).continuousWithinAt
  -- the loop
  set J : ℝ → ℂ := fun s => exp (L s) + y₀ with hJ
  have Jm : ∀ s ∈ Ioo (0 : ℝ) 1, J s = p (w s) := fun s hs => by simp only [hJ]; rw [Lm s hs, exp_add, eΔ, mul_one, hLe _ (w2 hs)]; ring
  have J0 : J 0 = p 0 := by simp only [hJ]; rw [L0, hLe 0 b0]; ring
  have J1 : J 1 = p 0 := by simp only [hJ]; rw [L1, exp_add, eΔ, mul_one, hLe 0 b0]; ring
  have Ji : InjOn J (Ico 0 1) := by
    intro s hs s' hs' e
    rcases hs.1.eq_or_lt with rfl | h0 <;> rcases hs'.1.eq_or_lt with rfl | h0'
    · rfl
    · rw [J0, Jm _ ⟨h0', hs'.2⟩] at e; exact absurd e.symm (wn _ ⟨h0', hs'.2⟩)
    · rw [J0, Jm _ ⟨h0, hs.2⟩] at e; exact absurd e (wn _ ⟨h0, hs.2⟩)
    · rw [Jm _ ⟨h0, hs.2⟩, Jm _ ⟨h0', hs'.2⟩] at e; exact wi ⟨h0, hs.2⟩ ⟨h0', hs'.2⟩ e
  obtain ⟨ε, hε, hi⟩ := jordan_index J ((continuous_exp.comp_continuousOn Lc).add continuousOn_const) (by rw [J0, J1]) Ji
  have h1 := wind_eq (J := J) (q := y₀) Lc fun s _ => by simp [hJ]
  rw [L0, L1, add_sub_cancel_left] at h1
  have h2 : ‖wind J y₀‖ ≤ 1 := by
    rcases hi y₀ (fun s _ h => by simp [hJ] at h) with h | h
    · rw [h]; simp
    · rw [h]; rcases hε with rfl | rfl <;> simp
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
  exact mul_le_of_le_one_right (by positivity) h2

/-! ## The loop of two rays -/

/-- the angle along the loop -/
def actualRayLoopAngle (φ θ s : ℝ) : ℝ := φ + (θ - φ) * max 0 (min 1 (3 * s - 1))
/-- the potential along the loop -/
def actualRayLoopPotential (s : ℝ) : ℝ := min (1 / 2) (min s (1 - s))

lemma actualRayLoopPotential_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : actualRayLoopPotential s ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (lt_min hs.1 (by linarith [hs.2])), (min_le_left _ _).trans_lt (by norm_num)⟩
lemma actualRayLoopAngle_mem {φ θ : ℝ} (h : φ ≤ θ) (s : ℝ) : actualRayLoopAngle φ θ s ∈ Icc φ θ := by
  have h1 : 0 ≤ max 0 (min 1 (3 * s - 1)) := le_max_left _ _
  have h2 : max 0 (min 1 (3 * s - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h3 : 0 ≤ θ - φ := by linarith
  unfold actualRayLoopAngle; constructor <;> nlinarith
lemma actualRayLoop_beg (φ θ : ℝ) {s : ℝ} (h2 : s ≤ 1 / 3) : actualRayLoopAngle φ θ s = φ ∧ actualRayLoopPotential s = s := by
  rw [actualRayLoopAngle, actualRayLoopPotential, max_eq_left ((min_le_right _ _).trans (by linarith)), min_eq_left (by linarith : s ≤ 1 - s), min_eq_right (by linarith)]
  exact ⟨by ring, rfl⟩
lemma actualRayLoop_end (φ θ : ℝ) {s : ℝ} (h1 : 2 / 3 ≤ s) : actualRayLoopAngle φ θ s = θ ∧ actualRayLoopPotential s = 1 - s := by
  rw [actualRayLoopAngle, actualRayLoopPotential, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * s - 1), max_eq_right zero_le_one, min_eq_right (by linarith : 1 - s ≤ s), min_eq_right (by linarith)]
  exact ⟨by ring, rfl⟩

lemma actualRayLoop_ne {φ θ : ℝ} (h : φ < θ) {s s' : ℝ} (hs : s < s') (h1 : actualRayLoopAngle φ θ s = actualRayLoopAngle φ θ s') (h2 : actualRayLoopPotential s = actualRayLoopPotential s') : False := by
  have h3 : max 0 (min 1 (3 * s - 1)) = max 0 (min 1 (3 * s' - 1)) := mul_left_cancel₀ (sub_pos.2 h).ne' (add_left_cancel h1)
  rcases le_or_gt s' (1 / 3) with a | a
  · rw [(actualRayLoop_beg φ θ a).2, (actualRayLoop_beg φ θ (hs.le.trans a)).2] at h2; exact hs.ne h2
  rcases le_or_gt (2 / 3) s with b | b
  · rw [(actualRayLoop_end φ θ b).2, (actualRayLoop_end φ θ (b.trans hs.le)).2] at h2; linarith
  have h4 : 0 < min 1 (3 * s' - 1) := lt_min one_pos (by linarith)
  rw [max_eq_right h4.le] at h3
  have h5 : min 1 (3 * s - 1) = min 1 (3 * s' - 1) := by
    rcases max_choice 0 (min 1 (3 * s - 1)) with e | e
    · rw [e] at h3; linarith
    · rw [← e, h3]
  rw [min_eq_right (by linarith : 3 * s - 1 ≤ 1)] at h5
  rcases min_choice 1 (3 * s' - 1) with e | e <;> rw [e] at h5 <;> linarith


end GeneralMultibrot.ActualNormalizedFilledEnd
