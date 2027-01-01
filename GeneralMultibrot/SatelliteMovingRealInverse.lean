/-
Copyright (c) 2026 Kaarel Kurik and contributors.
Released under Apache 2.0. Exact degree-independent local inverse
and moving-path cone of MLC/Centers.lean, pinned revision
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Lemmas 10.2/10.3).
No quadratic polynomial/model, boundary extension, or local-connectivity
assumption is imported into these generic analytic lemmas.
-/
module
public import GeneralMultibrot.UnboundedPLYLinearize
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.SatelliteMovingRealInverse
set_option maxHeartbeats 2500000
/-- a family of maps near `v`, holomorphic, jointly continuous with the parameter `s` near `0` -/
def Nice (P : ℝ → ℂ → ℂ) (v : ℂ) : Prop := ∃ ρ > 0, ∃ δ > 0, ContinuousOn (fun q : ℝ × ℂ => P q.1 q.2) (Ioo (-δ) δ ×ˢ ball v ρ) ∧
  ∀ s ∈ Ioo (-δ) δ, DifferentiableOn ℂ (P s) (ball v ρ)

lemma Nice.comp {P Q : ℝ → ℂ → ℂ} {v : ℂ} (hQ : Nice Q (P 0 v)) (hP : Nice P v) : Nice (fun s => Q s ∘ P s) v := by
  obtain ⟨ρ, hρ, δ, hδ, h1, h2⟩ := hP
  obtain ⟨ρ', hρ', δ', hδ', h3, h4⟩ := hQ
  have h0 : ((0 : ℝ), v) ∈ Ioo (-δ) δ ×ˢ ball v ρ := ⟨⟨by linarith, hδ⟩, mem_ball_self hρ⟩
  have hop : IsOpen (Ioo (-δ) δ ×ˢ ball v ρ) := isOpen_Ioo.prod isOpen_ball
  have h5 := ((h1 _ h0).continuousAt (hop.mem_nhds h0)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (x := P 0 v) hρ'))
  obtain ⟨r, hr, h6⟩ := Metric.mem_nhds_iff.1 h5
  have hmap : ∀ s w, |s| < r → w ∈ ball v r → P s w ∈ ball (P 0 v) ρ' := fun s w hs hw => h6 (show ((s, w) : ℝ × ℂ) ∈ ball ((0 : ℝ), v) r by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]; exact ⟨hs, hw⟩)
  set d := min r (min δ δ') with hd
  have hd0 : 0 < d := by positivity
  have hdr : d ≤ r := min_le_left _ _
  have hdδ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hdδ' : d ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min r ρ, by positivity, d, hd0, ?_, fun s hs => ?_⟩
  · refine ContinuousOn.comp (g := fun q : ℝ × ℂ => Q q.1 q.2) (f := fun q : ℝ × ℂ => (q.1, P q.1 q.2)) h3
      (continuousOn_fst.prodMk (h1.mono (prod_mono (Ioo_subset_Ioo (by linarith) hdδ) (ball_subset_ball (min_le_right _ _))))) fun q hq => ?_
    have h7 := hq.1
    exact ⟨Ioo_subset_Ioo (by linarith) hdδ' h7, hmap _ _ (abs_lt.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩) (ball_subset_ball (min_le_left _ _) hq.2)⟩
  · refine (h4 s (Ioo_subset_Ioo (by linarith) hdδ' hs)).comp ((h2 s (Ioo_subset_Ioo (by linarith) hdδ hs)).mono (ball_subset_ball (min_le_right _ _)))
      fun w hw => hmap _ _ (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (ball_subset_ball (min_le_left _ _) hw)

/-- near `v` the maps `P_s` are close to one linear map -/
lemma Nice.linear {P : ℝ → ℂ → ℂ} {v M : ℂ} (hP : Nice P v) (hM : HasDerivAt (P 0) M v) {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∃ δ > 0,
    ContinuousOn (fun q : ℝ × ℂ => P q.1 q.2) (Ioo (-δ) δ ×ˢ ball v r) ∧
    ∀ s ∈ Ioo (-δ) δ, ∀ w ∈ ball v r, ∀ w' ∈ ball v r, ‖P s w - P s w' - M * (w - w')‖ ≤ η * ‖w - w'‖ := by
  obtain ⟨ρ, hρ, δ, hδ, h1, h2⟩ := hP
  have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hd0 := h2 0 h00
  have h3 : ContinuousAt (deriv (P 0)) v := ((hd0.deriv isOpen_ball) v (mem_ball_self hρ)).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  obtain ⟨r₁, hr₁, h4⟩ := Metric.continuousAt_iff.1 h3 (η / 2) (by positivity)
  rw [hM.deriv] at h4
  -- uniform closeness on a compact disk
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ closedBall v (3 * ρ / 4), dist (P s w) (P 0 w) < η * ρ / 8 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually (P := fun s w => dist (P s w) (P 0 w) < η * ρ / 8) fun w hw => ?_
    have hw' : w ∈ ball v ρ := closedBall_subset_ball (by linarith) hw
    have h6 := (h1 (0, w) ⟨h00, hw'⟩).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h00, hw'⟩)
    have h7 : ContinuousAt (fun q : ℝ × ℂ => P 0 q.2) (0, w) :=
      ContinuousAt.comp (g := P 0) (f := Prod.snd) (hd0.continuousOn.continuousAt (isOpen_ball.mem_nhds hw')) continuousAt_snd
    exact (h6.dist h7).eventually (gt_mem_nhds (by simp only [dist_self]; positivity))
  obtain ⟨δ₁, hδ₁, h6⟩ := Metric.eventually_nhds_iff.1 h5
  refine ⟨min r₁ (ρ / 2), by positivity, min δ δ₁, by positivity, h1.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
    (ball_subset_ball ((min_le_right _ _).trans (by linarith)))), fun s hs w hw w' hw' => ?_⟩
  have hsδ : s ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, min_le_left δ δ₁], hs.2.trans_le (min_le_left _ _)⟩
  have hs1 : dist s 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1, min_le_right δ δ₁], hs.2.trans_le (min_le_right _ _)⟩
  have hsub : ball v (min r₁ (ρ / 2)) ⊆ ball v ρ := ball_subset_ball ((min_le_right _ _).trans (by linarith))
  have h7 : ∀ z ∈ ball v (min r₁ (ρ / 2)), ‖deriv (P s) z - M‖ ≤ η := fun z hz => by
    have hz2 : dist z v < ρ / 2 := (mem_ball.1 hz).trans_le (min_le_right _ _)
    have hcb : closedBall z (ρ / 4) ⊆ closedBall v (3 * ρ / 4) := closedBall_subset_closedBall' (by linarith)
    have hcb' : closedBall z (ρ / 4) ⊆ ball v ρ := hcb.trans (closedBall_subset_ball (by linarith))
    have hds := (h2 s hsδ).sub hd0
    have h8 : ‖deriv (P s - P 0) z‖ ≤ η * ρ / 8 / (ρ / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        ((hds.mono hcb').diffContOnCl_ball subset_rfl) fun w hw => by
          have := h6 hs1 w (hcb (sphere_subset_closedBall hw)); rw [dist_eq_norm] at this; exact this.le
    have e1 : deriv (P s - P 0) z = deriv (P s) z - deriv (P 0) z :=
      deriv_sub ((h2 s hsδ).differentiableAt (isOpen_ball.mem_nhds (hsub hz))) (hd0.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
    have e2 : η * ρ / 8 / (ρ / 4) = η / 2 := by field_simp; ring
    rw [e1, e2] at h8
    have h9 := h4 (show dist z v < r₁ from (mem_ball.1 hz).trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h9
    have := norm_add_le (deriv (P s) z - deriv (P 0) z) (deriv (P 0) z - M)
    rw [sub_add_sub_cancel] at this; linarith
  have h8 : ∀ z ∈ ball v (min r₁ (ρ / 2)), HasDerivWithinAt (fun z => P s z - M * z) (deriv (P s) z - M) (ball v (min r₁ (ρ / 2))) z := fun z hz => by
    have h9 := ((h2 s hsδ).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have h10 : HasDerivAt (fun z => M * z) M z := by simpa using (hasDerivAt_id z).const_mul M
    exact (h9.sub h10).hasDerivWithinAt
  have h9 := (convex_ball v (min r₁ (ρ / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le h8 h7 hw' hw
  convert h9 using 2; ring

/-- the data of the inverse branch: `h_s : D → D`, `D` the closed disk of radius `r` about `v` -/
structure Inv (P : ℝ → ℂ → ℂ) (h : ℝ → ℂ → ℂ) (v : ℂ) (M r δ : ℝ) : Prop where
  r_pos : 0 < r
  δ_pos : 0 < δ
  M_gt : 1 < M
  P_cont : ContinuousOn (fun q : ℝ × ℂ => P q.1 q.2) (Ioo (-δ) δ ×ˢ closedBall v r)
  lin : ∀ s ∈ Ioo (-δ) δ, ∀ w ∈ closedBall v r, ∀ w' ∈ closedBall v r, ‖P s w - P s w' - M * (w - w')‖ ≤ (M - 1) / 2 * ‖w - w'‖
  maps : ∀ s ∈ Ioo (-δ) δ, MapsTo (h s) (closedBall v r) (closedBall v r)
  inv : ∀ s ∈ Ioo (-δ) δ, ∀ u ∈ closedBall v r, P s (h s u) = u

lemma exists_Inv {P : ℝ → ℂ → ℂ} {v : ℂ} {M : ℝ} (hP : Nice P v) (hM : HasDerivAt (P 0) (M : ℂ) v) (hM1 : 1 < M) (hfix : P 0 v = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ h r δ, r ≤ ε ∧ δ ≤ ε ∧ Inv P h v M r δ := by
  have hη : 0 < (M - 1) / 2 := by linarith
  have hM0 : 0 < M := by linarith
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hMn : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM0.le]
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h1, h2⟩ := hP.linear hM hη
  set r := min (r₁ / 2) ε with hr
  have hr0 : 0 < r := by positivity
  have hrr : closedBall v r ⊆ ball v r₁ := closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have h00 : ((0 : ℝ), v) ∈ Ioo (-δ₁) δ₁ ×ˢ ball v r₁ := ⟨⟨by linarith, hδ₁⟩, mem_ball_self hr₁⟩
  have h3 : ContinuousAt (fun s : ℝ => P s v) 0 := by
    have := (h1 _ h00).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds h00)
    exact ContinuousAt.comp (g := fun q : ℝ × ℂ => P q.1 q.2) (f := fun s : ℝ => (s, v)) this (by fun_prop)
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.continuousAt_iff.1 h3 ((M - 1) / 2 * r) (by positivity)
  have hv : v ∈ closedBall v r := mem_closedBall_self hr0.le
  set δ := min δ₁ (min δ₂ ε) with hδ
  have hδd : 0 < δ := by positivity
  have hs1 : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-δ₁) δ₁ := fun s hs => ⟨by linarith [hs.1, min_le_left δ₁ (min δ₂ ε)], hs.2.trans_le (min_le_left _ _)⟩
  have hs2 : ∀ s ∈ Ioo (-δ) δ, ‖P s v - v‖ < (M - 1) / 2 * r := fun s hs => by
    have h5 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have := h4 (show dist s 0 < δ₂ by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rwa [hfix, dist_eq_norm] at this
  -- solve `P_s(w) = u` by contraction
  have hex : ∀ s u, ∃ w, s ∈ Ioo (-δ) δ → u ∈ closedBall v r → w ∈ closedBall v r ∧ P s w = u := fun s u => by
    by_cases hs : s ∈ Ioo (-δ) δ; swap; · exact ⟨0, fun h => absurd h hs⟩
    by_cases hu : u ∈ closedBall v r; swap; · exact ⟨0, fun _ h => absurd h hu⟩
    let N : ℂ → ℂ := fun w => w - (P s w - u) / M
    have hN : ∀ w ∈ closedBall v r, ∀ w' ∈ closedBall v r, ‖N w - N w'‖ ≤ (M - 1) / 2 / M * ‖w - w'‖ := fun w hw w' hw' => by
      have h5 := h2 s (hs1 s hs) w (hrr hw) w' (hrr hw')
      have e : N w - N w' = -((P s w - P s w' - M * (w - w')) / M) := by simp only [N]; field_simp; ring
      rw [e, norm_neg, norm_div, hMn, div_le_iff₀ hM0]
      calc _ ≤ _ := h5
        _ = _ := by field_simp
    have hNv : ‖N v - v‖ ≤ (M + 1) / 2 / M * r := by
      rw [show N v - v = -(((P s v - v) - (u - v)) / M) by simp only [N]; ring, norm_neg, norm_div, hMn, div_le_iff₀ hM0]
      have h5 := norm_sub_le (P s v - v) (u - v)
      have h6 := hs2 s hs
      have h7 := mem_closedBall_iff_norm.1 hu
      calc _ ≤ (M - 1) / 2 * r + r := by linarith
        _ = _ := by field_simp; ring
    have hmaps : MapsTo N (closedBall v r) (closedBall v r) := fun w hw => by
      have h5 := hN w hw v hv
      have h6 := norm_add_le (N w - N v) (N v - v)
      rw [sub_add_sub_cancel] at h6
      have h7 := mem_closedBall_iff_norm.1 hw
      rw [mem_closedBall_iff_norm]
      have h8 : (M - 1) / 2 / M * ‖w - v‖ ≤ (M - 1) / 2 / M * r := by gcongr
      calc _ ≤ (M - 1) / 2 / M * r + (M + 1) / 2 / M * r := by linarith
        _ = r := by field_simp; ring
    have hK : (M - 1) / 2 / M < 1 := by rw [div_lt_one hM0]; linarith
    have hcon : ContractingWith ((M - 1) / 2 / M).toNNReal (hmaps.restrict N _ _) :=
      ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; exact hK, LipschitzWith.of_dist_le_mul fun w w' => by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]; exact hN w w.2 w' w'.2⟩
    obtain ⟨w, hw, hwf, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hv (edist_ne_top _ _)
    refine ⟨w, fun _ _ => ⟨hw, ?_⟩⟩
    have h5 : w - (P s w - u) / M = w := hwf
    have h6 : (P s w - u) / M = 0 := by linear_combination -h5
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h6).resolve_right hMc)
  choose h hh using hex
  exact ⟨h, r, δ, min_le_right _ _, (min_le_right _ _).trans (min_le_right _ _), hr0, hδd, hM1,
    h1.mono (prod_mono (fun s hs => hs1 s hs) hrr), fun s hs w hw w' hw' => h2 s (hs1 s hs) w (hrr hw) w' (hrr hw'), fun s hs u hu => (hh s u hs hu).1,
    fun s hs u hu => (hh s u hs hu).2⟩

namespace Inv
variable {P h : ℝ → ℂ → ℂ} {v : ℂ} {M r δ : ℝ}

lemma expand (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {w w' : ℂ} (hw : w ∈ closedBall v r) (hw' : w' ∈ closedBall v r) :
    (M + 1) / 2 * ‖w - w'‖ ≤ ‖P s w - P s w'‖ := by
  have h1 := W.lin s hs w hw w' hw'
  have h2 := norm_sub_norm_le ((M : ℂ) * (w - w')) (M * (w - w') - (P s w - P s w'))
  rw [sub_sub_cancel, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [W.M_gt]), norm_sub_rev ((M : ℂ) * (w - w'))] at h2
  linarith

/-- the inverse branch contracts by this factor -/
lemma lam_lt (W : Inv P h v M r δ) : 0 < 2 / (M + 1) ∧ 2 / (M + 1) < 1 := by
  have := W.M_gt; exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

lemma contr (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u u' : ℂ} (hu : u ∈ closedBall v r) (hu' : u' ∈ closedBall v r) :
    ‖h s u - h s u'‖ ≤ 2 / (M + 1) * ‖u - u'‖ := by
  have h1 := W.expand hs (W.maps s hs hu) (W.maps s hs hu')
  rw [W.inv s hs u hu, W.inv s hs u' hu'] at h1
  have := W.M_gt
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith

lemma cont (W : Inv P h v M r δ) : ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo (-δ) δ ×ˢ closedBall v r) := by
  rintro ⟨s₀, u₀⟩ ⟨hs₀, hu₀⟩
  have hM := W.M_gt
  have hw₀ := W.maps s₀ hs₀ hu₀
  have h1 : Tendsto (fun q : ℝ × ℂ => ‖q.2 - u₀‖ + ‖P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀)‖) (𝓝[Ioo (-δ) δ ×ˢ closedBall v r] (s₀, u₀)) (𝓝 0) := by
    have h2 : ContinuousWithinAt (fun q : ℝ × ℂ => P q.1 (h s₀ u₀)) (Ioo (-δ) δ ×ˢ closedBall v r) (s₀, u₀) :=
      ContinuousWithinAt.comp (g := fun q : ℝ × ℂ => P q.1 q.2) (f := fun q : ℝ × ℂ => (q.1, h s₀ u₀)) (W.P_cont _ ⟨hs₀, hw₀⟩) (by fun_prop)
        fun q hq => ⟨hq.1, hw₀⟩
    have h3 : ContinuousWithinAt (fun q : ℝ × ℂ => ‖q.2 - u₀‖ + ‖P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀)‖) (Ioo (-δ) δ ×ˢ closedBall v r) (s₀, u₀) :=
      (continuousWithinAt_snd.sub continuousWithinAt_const).norm.add (h2.sub continuousWithinAt_const).norm
    have := h3.tendsto; simpa using this
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h4 := W.expand hq.1 (W.maps _ hq.1 hq.2) hw₀
  rw [W.inv _ hq.1 _ hq.2] at h4
  have h5 : q.2 - P q.1 (h s₀ u₀) = (q.2 - u₀) - (P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀)) := by rw [W.inv s₀ hs₀ u₀ hu₀]; ring
  rw [h5] at h4
  have h6 := norm_sub_le (q.2 - u₀) (P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀))
  have h7 := norm_nonneg (h q.1 q.2 - h s₀ u₀)
  nlinarith

/-- comparison with the real part, for maps that are real on the line -/
lemma re_mem (hv : v.im = 0) {w : ℂ} (hw : w ∈ closedBall v r) : ((w.re : ℝ) : ℂ) ∈ closedBall v r := by
  rw [mem_closedBall_iff_norm] at hw ⊢
  have e : ((w.re : ℝ) : ℂ) - v = (((w - v).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hv]
  rw [e, norm_real]; exact (abs_re_le_norm _).trans hw

lemma im_eq (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im = 0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {w : ℂ}
    (hw : w ∈ closedBall v r) : |(P s w).im - M * w.im| ≤ (M - 1) / 2 * |w.im| := by
  have h1 := W.lin s hs w hw _ (re_mem hv hw)
  have h2 : w - ((w.re : ℝ) : ℂ) = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have h3 := (abs_im_le_norm _).trans h1
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h3
  convert h3 using 2
  simp [hreal s hs _ (ofReal_im w.re)]

lemma im_pos (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im = 0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u : ℂ}
    (hu : u ∈ closedBall v r) (h0 : 0 < u.im) : 0 < (h s u).im := by
  have h1 := W.im_eq hv hreal hs (W.maps s hs hu)
  rw [W.inv s hs u hu] at h1
  by_contra! h2
  have hM := W.M_gt
  rw [abs_of_nonpos h2, abs_le] at h1
  nlinarith [h1.2]

lemma exists_fix (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) : ∃ z ∈ closedBall v r, h s z = z := by
  have hcon : ContractingWith (2 / (M + 1)).toNNReal ((W.maps s hs).restrict (h s) _ _) :=
    ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ W.lam_lt.1.le]; exact W.lam_lt.2, LipschitzWith.of_dist_le_mul fun w w' => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ W.lam_lt.1.le]; exact W.contr hs w.2 w'.2⟩
  obtain ⟨w, hw, hwf, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete (W.maps s hs) (mem_closedBall_self W.r_pos.le) (edist_ne_top _ _)
  exact ⟨w, hw, hwf⟩

lemma fix_unique (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {w w' : ℂ} (hw : w ∈ closedBall v r) (hw' : w' ∈ closedBall v r) (h1 : P s w = w)
    (h2 : P s w' = w') : w = w' := by
  have h3 := W.expand hs hw hw'
  rw [h1, h2] at h3
  by_contra h4
  have := norm_pos_iff.2 (sub_ne_zero.2 h4); have := W.M_gt
  nlinarith

lemma iter_mem (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u : ℂ} (hu : u ∈ closedBall v r) (j : ℕ) : (h s)^[j] u ∈ closedBall v r := by
  induction j with
  | zero => exact hu
  | succ j ih => rw [Function.iterate_succ_apply']; exact W.maps s hs ih

lemma iter_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im = 0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u : ℂ}
    (hu : u ∈ closedBall v r) (h0 : 0 < u.im) (j : ℕ) : 0 < ((h s)^[j] u).im := by
  induction j with
  | zero => exact h0
  | succ j ih => rw [Function.iterate_succ_apply']; exact W.im_pos hv hreal hs (W.iter_mem hs hu j) ih

lemma iter_contr (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u z : ℂ} (hu : u ∈ closedBall v r) (hz : z ∈ closedBall v r) (hf : h s z = z) (j : ℕ) :
    ‖(h s)^[j] u - z‖ ≤ (2 / (M + 1)) ^ j * (2 * r) := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul, Function.iterate_zero, id]
    have h1 := norm_sub_le (u - v) (z - v)
    rw [sub_sub_sub_cancel_right] at h1
    linarith [mem_closedBall_iff_norm.1 hu, mem_closedBall_iff_norm.1 hz]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := W.contr hs (W.iter_mem hs hu j) hz
    rw [hf] at h1
    calc _ ≤ 2 / (M + 1) * ((2 / (M + 1)) ^ j * (2 * r)) := h1.trans (mul_le_mul_of_nonneg_left ih W.lam_lt.1.le)
      _ = _ := by ring

lemma iter_cont (W : Inv P h v M r δ) (j : ℕ) : ContinuousOn (fun q : ℝ × ℂ => (h q.1)^[j] q.2) (Ioo (-δ) δ ×ˢ closedBall v r) := by
  induction j with
  | zero => exact continuousOn_snd
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact ContinuousOn.comp (g := fun q : ℝ × ℂ => h q.1 q.2) (f := fun q : ℝ × ℂ => (q.1, (h q.1)^[j] q.2)) W.cont (continuousOn_fst.prodMk ih)
      fun q hq => ⟨hq.1, W.iter_mem hq.1 hq.2 j⟩

/-- the start of the path: the segment from `v + iη`, `η = r/2`, to its image -/
noncomputable def seg (h : ℝ → ℂ → ℂ) (v : ℂ) (r s t : ℝ) : ℂ := (1 - t) • (v + (r / 2 : ℝ) * Complex.I) + t • h s (v + (r / 2 : ℝ) * Complex.I)

/-- the path `ϖ_s`: "we … concatenate the successive images under this branch" -/
noncomputable def pw (h : ℝ → ℂ → ℂ) (v : ℂ) (r s τ : ℝ) : ℂ := (h s)^[⌊τ⌋₊] (seg h v r s (τ - ⌊τ⌋₊))

lemma start_mem (W : Inv P h v M r δ) : v + (r / 2 : ℝ) * Complex.I ∈ closedBall v r := by
  have := W.r_pos
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma seg_mem (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seg h v r s t ∈ closedBall v r :=
  (convex_closedBall v r) W.start_mem (W.maps s hs W.start_mem) (by linarith [ht.2]) ht.1 (by ring)

lemma seg_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im = 0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (seg h v r s t).im := by
  have hr := W.r_pos
  have h1 : 0 < (v + (r / 2 : ℝ) * Complex.I).im := by simp [hv, hr]
  have h2 := W.im_pos hv hreal hs W.start_mem h1
  have h3 : 1 - t + t = 1 := by ring
  have h1' : v + (r / 2 : ℝ) * Complex.I ∈ {c : ℂ | 0 < c.im} := h1
  have h2' : h s (v + (r / 2 : ℝ) * Complex.I) ∈ {c : ℂ | 0 < c.im} := h2
  exact (convex_halfSpace_im_gt 0) h1' h2' (sub_nonneg.2 ht.2) ht.1 h3

/-- on each interval between integers the path is an iterate of the segment -/
lemma pw_eq (j : ℕ) {s τ : ℝ} (hτ : τ ∈ Icc (j : ℝ) (j + 1)) : pw h v r s τ = (h s)^[j] (seg h v r s (τ - j)) := by
  rcases hτ.2.eq_or_lt with h1 | h1
  · have h2 : ⌊τ⌋₊ = j + 1 := by rw [h1]; exact_mod_cast Nat.floor_natCast (j + 1)
    rw [pw, h2, h1, Function.iterate_succ_apply]
    congr 1
    simp [seg]
  · have h2 : ⌊τ⌋₊ = j := by rw [Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hτ.1)]; exact ⟨hτ.1, h1⟩
    rw [pw, h2]

lemma floor_mem {τ : ℝ} (hτ : 0 ≤ τ) : τ ∈ Icc ((⌊τ⌋₊ : ℕ) : ℝ) (⌊τ⌋₊ + 1) := ⟨Nat.floor_le hτ, (Nat.lt_floor_add_one τ).le⟩

lemma sub_mem' {j : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (j : ℝ) (j + 1)) : τ - j ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

lemma pw_mem (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {τ : ℝ} (hτ : 0 ≤ τ) : pw h v r s τ ∈ closedBall v r := by
  rw [pw_eq _ (floor_mem hτ)]; exact W.iter_mem hs (W.seg_mem hs (sub_mem' (floor_mem hτ))) _

lemma pw_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im = 0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 < (pw h v r s τ).im := by
  rw [pw_eq _ (floor_mem hτ)]
  exact W.iter_im hv hreal hs (W.seg_mem hs (sub_mem' (floor_mem hτ))) (W.seg_im hv hreal hs (sub_mem' (floor_mem hτ))) _

lemma pw_step (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {τ : ℝ} (hτ : 0 ≤ τ) : P s (pw h v r s (τ + 1)) = pw h v r s τ := by
  have h1 := floor_mem hτ
  have h2 : τ + 1 ∈ Icc (((⌊τ⌋₊ + 1 : ℕ)) : ℝ) ((⌊τ⌋₊ + 1 : ℕ) + 1) := by push_cast; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [pw_eq _ h1, pw_eq _ h2, Function.iterate_succ_apply', show τ + 1 - ((⌊τ⌋₊ + 1 : ℕ) : ℝ) = τ - ⌊τ⌋₊ by push_cast; ring]
  exact W.inv s hs _ (W.iter_mem hs (W.seg_mem hs (sub_mem' h1)) _)

lemma pw_lim (W : Inv P h v M r δ) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 0 ≤ T ∧ ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ closedBall v r, h s z = z → ∀ τ, T ≤ τ →
    ‖pw h v r s τ - z‖ < ε := by
  have h1 : Tendsto (fun j : ℕ => (2 / (M + 1)) ^ j * (2 * r)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one W.lam_lt.1.le W.lam_lt.2).mul_const (2 * r); rwa [zero_mul] at this
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨J, Nat.cast_nonneg J, fun s hs z hz hf τ hτ => ?_⟩
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg J).trans hτ
  rw [pw_eq _ (floor_mem hτ0)]
  exact (W.iter_contr hs (W.seg_mem hs (sub_mem' (floor_mem hτ0))) hz hf _).trans_lt (hJ _ (Nat.le_floor hτ))

lemma pw_cont (W : Inv P h v M r δ) : ContinuousOn (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Ici 0) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => seg h v r q.1 q.2) (Ioo (-δ) δ ×ˢ univ) := by
    have h2 : ContinuousOn (fun q : ℝ × ℝ => h q.1 (v + (r / 2 : ℝ) * Complex.I)) (Ioo (-δ) δ ×ˢ univ) :=
      ContinuousOn.comp (g := fun q : ℝ × ℂ => h q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, v + (r / 2 : ℝ) * Complex.I)) W.cont (by fun_prop)
        fun q hq => ⟨hq.1, W.start_mem⟩
    unfold seg
    exact ((continuous_const.sub continuous_snd).smul continuous_const).continuousOn.add (continuousOn_snd.smul h2)
  have h2 : ∀ j : ℕ, ContinuousOn (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Icc (j : ℝ) (j + 1)) := fun j => by
    have h3 : ContinuousOn (fun q : ℝ × ℝ => (h q.1)^[j] (seg h v r q.1 (q.2 - j))) (Ioo (-δ) δ ×ˢ Icc (j : ℝ) (j + 1)) := by
      refine ContinuousOn.comp (g := fun q : ℝ × ℂ => (h q.1)^[j] q.2) (f := fun q : ℝ × ℝ => (q.1, seg h v r q.1 (q.2 - j))) (W.iter_cont j) ?_
        fun q hq => ⟨hq.1, W.seg_mem hq.1 (sub_mem' hq.2)⟩
      refine continuousOn_fst.prodMk ?_
      exact ContinuousOn.comp (g := fun q : ℝ × ℝ => seg h v r q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, q.2 - j)) h1 (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩
    exact h3.congr fun q hq => pw_eq j hq.2
  -- finite unions of closed strips
  have h3 : ∀ j : ℕ, ContinuousOn (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Icc 0 (j + 1 : ℝ)) := fun j => by
    induction j with
    | zero => simpa using h2 0
    | succ j ih =>
      have e : Ioo (-δ) δ ×ˢ Icc 0 (((j + 1 : ℕ) : ℝ) + 1) = Ioo (-δ) δ ×ˢ Icc 0 (j + 1 : ℝ) ∪ Ioo (-δ) δ ×ˢ Icc ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) + 1) := by
        rw [← prod_union]; congr 1; push_cast
        exact (Icc_union_Icc_eq_Icc (by positivity) (by linarith)).symm
      rw [e]
      intro q hq
      have hcl : ∀ (a b : ℝ) (q : ℝ × ℝ), q ∉ Ioo (-δ) δ ×ˢ Icc a b → q.1 ∈ Ioo (-δ) δ → ContinuousWithinAt (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Icc a b) q :=
        fun a b q h4 h5 => continuousWithinAt_of_notMem_closure fun h6 => h4 ⟨h5, by
          rw [closure_prod_eq, isClosed_Icc.closure_eq] at h6; exact h6.2⟩
      have hq1 : q.1 ∈ Ioo (-δ) δ := by rcases hq with h | h <;> exact h.1
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases h4 : q ∈ Ioo (-δ) δ ×ˢ Icc 0 (j + 1 : ℝ)
        · exact ih q h4
        · exact hcl _ _ q h4 hq1
      · by_cases h4 : q ∈ Ioo (-δ) δ ×ˢ Icc ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) + 1)
        · exact h2 (j + 1) q h4
        · exact hcl _ _ q h4 hq1
  intro q hq
  have hq2 : (0 : ℝ) ≤ q.2 := hq.2
  have h4 := (floor_mem hq2).2
  have h5 : q.2 < (⌊q.2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine (h3 ⌊q.2⌋₊ q ⟨hq.1, hq2, h4⟩).mono_of_mem_nhdsWithin ?_
  have h6 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, p.2 < (⌊q.2⌋₊ : ℝ) + 1 := continuousAt_snd.eventually (gt_mem_nhds h5)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h6, self_mem_nhdsWithin] with p h7 h8
  exact ⟨h8.1, h8.2, le_of_lt h7⟩

end Inv

namespace Inv
variable {P h : ℝ → ℂ → ℂ} {v : ℂ} {M r δ : ℝ}
lemma fix_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im = 0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {z : ℂ}
    (hz : z ∈ closedBall v r) (hf : P s z = z) : z.im = 0 := by
  have h1 := W.im_eq hv hreal hs hz
  rw [hf, show z.im - M * z.im = -((M - 1) * z.im) by ring, abs_neg, abs_mul, abs_of_pos (by linarith [W.M_gt])] at h1
  have := W.M_gt
  have h2 := abs_nonneg z.im
  exact abs_eq_zero.1 (by nlinarith)

/-- the end point of the path is a continuous function of `s`, uniformly approached -/
lemma pw_unif (W : Inv P h v M r δ) {z : ℝ → ℂ} (hz : ∀ s ∈ Ioo (-δ) δ, z s ∈ closedBall v r ∧ h s (z s) = z s) : ∀ s₀ ∈ Ioo (-δ) δ, ∀ ε > 0, ∃ δ' > 0, ∃ T : ℝ,
    ∀ s ∈ Ioo (-δ) δ, |s - s₀| < δ' → ∀ τ, T ≤ τ → ‖pw h v r s τ - z s₀‖ < ε := by
  intro s₀ hs₀ ε hε
  obtain ⟨T, hT0, hT⟩ := W.pw_lim (show 0 < ε / 4 by positivity)
  have h1 : ContinuousWithinAt (fun s => pw h v r s T) (Ioo (-δ) δ) s₀ :=
    ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => pw h v r q.1 q.2) (f := fun s : ℝ => (s, T)) (W.pw_cont (s₀, T) ⟨hs₀, hT0⟩) (by fun_prop) fun s hs => ⟨hs, hT0⟩
  obtain ⟨δ', hδ', h2⟩ := Metric.continuousWithinAt_iff.1 h1 (ε / 4) (by positivity)
  refine ⟨δ', hδ', T, fun s hs hd τ hτ => ?_⟩
  have h3 := hT s hs (z s) (hz s hs).1 (hz s hs).2 τ hτ
  have h4 := hT s hs (z s) (hz s hs).1 (hz s hs).2 T le_rfl
  have h5 := h2 hs hd
  have h6 := hT s₀ hs₀ (z s₀) (hz s₀ hs₀).1 (hz s₀ hs₀).2 T le_rfl
  rw [dist_eq_norm] at h5
  have e : pw h v r s τ - z s₀ = (pw h v r s τ - z s) - (pw h v r s T - z s) + (pw h v r s T - pw h v r s₀ T) + (pw h v r s₀ T - z s₀) := by ring
  rw [e]
  have h7 := norm_add_le ((pw h v r s τ - z s) - (pw h v r s T - z s) + (pw h v r s T - pw h v r s₀ T)) (pw h v r s₀ T - z s₀)
  have h8 := norm_add_le ((pw h v r s τ - z s) - (pw h v r s T - z s)) (pw h v r s T - pw h v r s₀ T)
  have h9 := norm_sub_le (pw h v r s τ - z s) (pw h v r s T - z s)
  linarith
end Inv

lemma reparam {A : Set ℝ} {γ : ℝ → ℝ → ℂ} (hγ : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (A ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => γ p.1 (p.2 / (1 - p.2))) (A ×ˢ Ico 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 / (1 - p.2)) (A ×ˢ Ico 0 1) :=
    continuous_snd.continuousOn.div (continuous_const.sub continuous_snd).continuousOn fun p hp => (sub_pos.2 hp.2.2).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2 / (1 - p.2))) (A ×ˢ Ico 0 1) := continuous_fst.continuousOn.prodMk h1
  exact ContinuousOn.comp (g := fun p : ℝ × ℝ => γ p.1 p.2) hγ h2 fun p hp => ⟨hp.1, div_nonneg hp.2.1 (sub_pos.2 hp.2.2).le⟩

lemma close_up {A : Set ℝ} {γ : ℝ → ℝ → ℂ} {y : ℝ → ℂ} (hγ : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (A ×ˢ Ici 0))
    (H : ∀ s₀ ∈ A, ∀ ε > 0, ∃ δ > 0, ∃ T : ℝ, ∀ s ∈ A, |s - s₀| < δ → ∀ τ, T ≤ τ → ‖γ s τ - y s₀‖ < ε) :
    ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then γ p.1 (p.2 / (1 - p.2)) else y p.1) (A ×ˢ Icc 0 1) := by
  rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
  rcases ht₀.2.lt_or_eq with h1 | h1
  · have h2 := reparam hγ
    have h3 := (h2.congr (g := fun p : ℝ × ℝ => if p.2 < 1 then γ p.1 (p.2 / (1 - p.2)) else y p.1) fun p hp => ite_eq_left hp.2.2) (s₀, t₀) ⟨hs₀, ht₀.1, h1⟩
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually (gt_mem_nhds h1))] with p hp h4
    exact ⟨hp.1, hp.2.1, h4⟩
  · simp only at h1; subst h1
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨δ, hδ, T, hT⟩ := H s₀ hs₀ (ε / 2) (by positivity)
    have hy : ∀ s ∈ A, |s - s₀| < δ → ‖y s - y s₀‖ ≤ ε / 2 := fun s hs h2 => by
      have h3 : Tendsto (γ s) atTop (𝓝 (y s)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨δ', hδ', T', hT'⟩ := H s hs η hη
        exact ⟨T', fun τ hτ => by rw [dist_eq_norm]; exact hT' s hs (by simpa using hδ') τ hτ⟩
      exact le_of_tendsto (h3.sub_const _).norm (by filter_upwards [eventually_ge_atTop T] with τ hτ using (hT s hs h2 τ hτ).le)
    have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), |p.1 - s₀| < δ := by
      have : Continuous fun p : ℝ × ℝ => |p.1 - s₀| := by fun_prop
      exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
    have h5 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), max T 0 * (1 - p.2) < p.2 := by
      have h6 : Continuous fun p : ℝ × ℝ => p.2 - max T 0 * (1 - p.2) := by fun_prop
      filter_upwards [h6.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (s₀, (1 : ℝ)).2 - max T 0 * (1 - (s₀, (1 : ℝ)).2) by simp))] with p hp
      linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h4, mem_nhdsWithin_of_mem_nhds h5] with p hp h6 h7
    simp only [lt_irrefl, if_false]
    rw [dist_eq_norm]
    split_ifs with h8
    · have h9 : T ≤ p.2 / (1 - p.2) := by
        rw [le_div_iff₀ (by linarith)]
        exact (mul_le_mul_of_nonneg_right (le_max_left T 0) (by linarith)).trans h7.le
      linarith [hT p.1 hp.1 h6 _ h9]
    · linarith [hy p.1 hp.1 h6]


end GeneralMultibrot.SatelliteMovingRealInverse
