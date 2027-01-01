/- Degree-free source from Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Collars Section 17.3; adapted to the checked universal-disk metric. -/
module
public import GeneralMultibrot.UnboundedDiskMetric

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.MotionDiskChainLift
set_option maxHeartbeats 1000000

lemma step_lift {Y : Set ℂ} {ϖ l : ℂ → ℂ} (B : Univ Y ϖ) {w₀ : ℂ} (hw₀ : w₀ ∉ Y) (hl : ContinuousOn l (ball 0 1))
    (hle : ∀ v ∈ ball (0 : ℂ) 1, exp (l v) = (ϖ v - w₀) / (ϖ 0 - w₀)) {v z' : ℂ} (hv : ‖v‖ < 1)
    (h : ∀ w ∉ Y, 8 * ‖z' - ϖ v‖ ≤ ‖w - ϖ v‖) :
    ∃ v', ‖v'‖ < 1 ∧ ϖ v' = z' ∧ dd v' v ≤ 1 ∧ l v' - l v = log ((z' - w₀) / (ϖ v - w₀)) := by
  have hv' : v ∈ ball (0 : ℂ) 1 := by simpa using hv
  have hne : ∀ x ∈ Y, x - w₀ ≠ 0 := fun x hx h0 => hw₀ (sub_eq_zero.1 h0 ▸ hx)
  have hvY := B.maps hv'
  rcases eq_or_ne z' (ϖ v) with rfl | hz
  · exact ⟨v, hv, rfl, by rw [dd_self]; exact zero_le_one, by rw [sub_self, div_self (hne _ hvY), log_one]⟩
  set z := ϖ v
  set r := 8 * ‖z' - z‖
  have hr : 0 < r := by have := norm_pos_iff.2 (sub_ne_zero.2 hz); positivity
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hgY : ∀ t ∈ ball (0 : ℂ) 1, z + r * t ∈ Y := fun t ht => by
    by_contra hcon
    have h1 := h _ hcon
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le] at h1
    rw [mem_ball_zero_iff] at ht
    nlinarith
  obtain ⟨F, hFd, h2, h3, h4⟩ := B.lift (fun t : ℂ => z + r * t) (by fun_prop) hgY
    0 (mem_ball_self one_pos) v hv' (by simp [z])
  have h1 := hFd.continuousOn
  have hFm : ∀ t : ℂ, ‖t‖ < 1 → ‖F t‖ < 1 := fun t ht => by simpa using h2 (mem_ball1.2 ht)
  set t₀ := (z' - z) / r
  have ht₀ : ‖t₀‖ = 1 / 8 := by
    simp only [t₀]; rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]; simp only [r]
    have := norm_pos_iff.2 (sub_ne_zero.2 hz); field_simp
  have ht₀' : t₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, ht₀]; norm_num
  have ez : z + r * t₀ = z' := by simp only [t₀]; field_simp; ring
  refine ⟨F t₀, hFm _ (by simpa using ht₀'), by rw [h3 _ ht₀', ez], ?_, ?_⟩
  · have h5 := dd_map hFd h2 (a := t₀) (b := 0) (by simpa using ht₀') (by simp)
    rw [h4] at h5
    refine h5.trans ?_
    rw [dd_comm t₀ 0, dd, pd_zero, ht₀, Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    linarith
  · have hwr : r ≤ ‖w₀ - z‖ := h _ hw₀
    have hz0 : z - w₀ ≠ 0 := hne _ hvY
    have hslit : ∀ t ∈ ball (0 : ℂ) 1, (z + r * t - w₀) / (z - w₀) ∈ slitPlane := fun t ht => by
      have e : (z + r * t - w₀) / (z - w₀) = 1 + r * t / (z - w₀) := by field_simp; ring
      rw [e]
      refine mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev z, div_lt_one (hr.trans_le hwr)]
      rw [mem_ball_zero_iff] at ht; nlinarith
    have hc : ContinuousOn (fun t => l (F t) - l v - log ((z + r * t - w₀) / (z - w₀))) (ball 0 1) := by
      refine ((hl.comp h1 h2).sub continuousOn_const).sub (ContinuousOn.clog ?_ hslit)
      fun_prop
    have hexp : ∀ t ∈ ball (0 : ℂ) 1, exp (l (F t) - l v - log ((z + r * t - w₀) / (z - w₀))) = 1 := fun t ht => by
      have h00 := hne _ (B.maps (mem_ball_self one_pos))
      have h01 := hne _ (hgY t ht)
      rw [exp_sub, exp_sub, exp_log (slitPlane_ne_zero (hslit t ht)), hle _ (h2 ht), hle _ hv', h3 t ht]
      field_simp
      exact div_self hz0
    have h6 := GeneralMultibrot.CanonicalDeckStrip.const_of_exp_eq_one (convex_ball (0 : ℂ) 1).isPreconnected hc hexp ht₀' (mem_ball_self one_pos)
    simp only [h4, mul_zero, add_zero, div_self hz0, log_one, sub_self, ez] at h6
    exact sub_eq_zero.1 h6

/-- the lift of a chain of `N` steps -/
lemma chain_lift {Y : Set ℂ} {ϖ l : ℂ → ℂ} (B : Univ Y ϖ) {w₀ : ℂ} (hw₀ : w₀ ∉ Y) (hl : ContinuousOn l (ball 0 1))
    (hle : ∀ v ∈ ball (0 : ℂ) 1, exp (l v) = (ϖ v - w₀) / (ϖ 0 - w₀)) {z : ℕ → ℂ} {u : ℂ} (hu : ‖u‖ < 1) (h0 : ϖ u = z 0) (N : ℕ)
    (h : ∀ m < N, ∀ w ∉ Y, 8 * ‖z (m + 1) - z m‖ ≤ ‖w - z m‖) :
    ∃ v, ‖v‖ < 1 ∧ ϖ v = z N ∧ dd v u ≤ N ∧ l v - l u = ∑ m ∈ Finset.range N, log ((z (m + 1) - w₀) / (z m - w₀)) := by
  induction N with
  | zero => exact ⟨u, hu, h0, by simp [dd_self], by simp⟩
  | succ N ih =>
    obtain ⟨v, h1, h2, h3, h4⟩ := ih fun m hm => h m (by omega)
    obtain ⟨v', h5, h6, h7, h8⟩ := step_lift B hw₀ hl hle h1 (z' := z (N + 1)) (by rw [h2]; exact h N (by omega))
    refine ⟨v', h5, h6, ?_, ?_⟩
    · have := dd_tri h5 h1 hu; push_cast; linarith
    · rw [Finset.sum_range_succ, ← h4, ← h2, ← h8]; ring


end GeneralMultibrot.MotionDiskChainLift
