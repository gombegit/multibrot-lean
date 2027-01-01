/- Degree-neutral hyperbolic quasi-geodesic stability, adapted
from pinned Kurik Displace §§1–2, Apache-2.0. -/
module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace GeneralMultibrot.UnboundedMotionDisplaceHyperbolic
open UpperHalfPlane
set_option maxHeartbeats 2200000

/-! ## 1. Distances from the imaginary axis of the half-plane -/

/-- the point `i e^t` of the imaginary axis -/
noncomputable def P (t : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)

lemma dist_P (s t : ℝ) : dist (P s) (P t) = |s - t| := by
  rw [← Real.dist_eq]; exact (isometry_vertical_line 0).dist_eq s t

lemma P_cont : Continuous P := (isometry_vertical_line 0).continuous

lemma nz (z : ℍ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero

/-- the position on the axis of the projection of `z` -/
noncomputable def lg (z : ℍ) : ℝ := Real.log ‖(z : ℂ)‖

/-- the reciprocal of the hyperbolic cosine of the distance from the axis -/
noncomputable def ang (z : ℍ) : ℝ := z.im / ‖(z : ℂ)‖

lemma ang_pos (z : ℍ) : 0 < ang z := div_pos z.im_pos (nz z)
lemma ang_le (z : ℍ) : ang z ≤ 1 := by
  rw [ang, div_le_one (nz z)]; exact (le_abs_self _).trans (Complex.abs_im_le_norm (z : ℂ))

lemma lg_P (t : ℝ) : lg (P t) = t := by
  have : ((P t : ℍ) : ℂ) = ((Real.exp t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, Complex.I_re, mul_zero]; rfl
    · simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]; rfl
  rw [lg, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, Real.log_exp]

lemma ang_cont : Continuous ang := by
  unfold ang
  exact continuous_im.div (continuous_coe.norm) fun z => (nz z).ne'

/-- the distance from a point of the axis -/
lemma cosh_P (z : ℍ) (s : ℝ) : Real.cosh (dist z (P s)) = Real.cosh (lg z - s) / ang z := by
  have ha := nz z
  have hy := z.im_pos
  have he := Real.exp_pos s
  have h1 : dist (z : ℂ) (P s) ^ 2 = ‖(z : ℂ)‖ ^ 2 - 2 * z.im * Real.exp s + Real.exp s ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have e1 : ((P s : ℍ) : ℂ).re = 0 := rfl
    have e2 : ((P s : ℍ) : ℂ).im = Real.exp s := rfl
    rw [Complex.sub_re, Complex.sub_im, e1, e2, ← coe_im]; ring
  have h2 : (P s).im = Real.exp s := rfl
  rw [cosh_dist, h1, h2, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, lg, Real.exp_log ha, ang]
  field_simp; ring

lemma ang_ge {z : ℍ} (s : ℝ) : 1 / ang z ≤ Real.cosh (dist z (P s)) := by
  rw [cosh_P]; have := ang_pos z; have := Real.one_le_cosh (lg z - s); gcongr

lemma le_exp_cosh {d x : ℝ} (h : Real.cosh d ≤ x) : d ≤ Real.log (2 * x) := by
  have h1 : Real.exp d ≤ 2 * x := by rw [Real.cosh_eq] at h; linarith [Real.exp_pos (-d)]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).2 h1

/-- the projection is the nearest point -/
lemma proj_le (z : ℍ) (s : ℝ) : dist z (P (lg z)) ≤ dist z (P s) := by
  have h : Real.cosh (dist z (P (lg z))) ≤ Real.cosh (dist z (P s)) := by
    rw [cosh_P, sub_self, Real.cosh_zero]; exact ang_ge s
  simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 h

lemma proj_log {z : ℍ} {ε : ℝ} (hε : 0 < ε) (h : ε ≤ ang z) : dist z (P (lg z)) ≤ Real.log (2 / ε) := by
  have h1 : Real.cosh (dist z (P (lg z))) ≤ 1 / ε := by
    rw [cosh_P, sub_self, Real.cosh_zero]; gcongr
  have := le_exp_cosh h1
  rwa [mul_one_div] at this

/-- **The projection to the axis contracts**, by the factor `ang` far from the axis -/
lemma sinh_lg (z w : ℍ) : Real.sinh (|lg z - lg w| / 2) ≤ Real.sinh (dist z w / 2) * √(ang z * ang w) := by
  have key : ∀ z w : ℍ, lg w ≤ lg z → Real.sinh ((lg z - lg w) / 2) ≤ Real.sinh (dist z w / 2) * √(ang z * ang w) := fun z w h => by
    have ha := nz z
    have hb := nz w
    have hy := z.im_pos
    have hy' := w.im_pos
    set p := Real.exp (lg z / 2) with hp
    set q := Real.exp (lg w / 2) with hq
    have hp0 : 0 < p := Real.exp_pos _
    have hq0 : 0 < q := Real.exp_pos _
    have e1 : ‖(z : ℂ)‖ = p ^ 2 := by rw [hp, ← Real.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, lg, Real.exp_log ha]
    have e2 : ‖(w : ℂ)‖ = q ^ 2 := by rw [hq, ← Real.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, lg, Real.exp_log hb]
    have e3 : Real.sinh ((lg z - lg w) / 2) = (p ^ 2 - q ^ 2) / (2 * (p * q)) := by
      rw [Real.sinh_eq, show -((lg z - lg w) / 2) = lg w / 2 - lg z / 2 by ring, show (lg z - lg w) / 2 = lg z / 2 - lg w / 2 by ring, Real.exp_sub, Real.exp_sub, ← hp, ← hq]
      field_simp
    have e4 : √(ang z * ang w) = √(z.im * w.im) / (p * q) := by
      rw [ang, ang, e1, e2, div_mul_div_comm, Real.sqrt_div (by positivity), ← mul_pow, Real.sqrt_sq (by positivity)]
    have h5 : p ^ 2 - q ^ 2 ≤ dist (z : ℂ) w := by rw [← e1, ← e2, dist_eq_norm]; exact norm_sub_norm_le _ _
    have h6 : 0 < √(z.im * w.im) := Real.sqrt_pos.2 (by positivity)
    rw [e3, e4, sinh_half_dist]
    calc (p ^ 2 - q ^ 2) / (2 * (p * q)) ≤ dist (z : ℂ) w / (2 * (p * q)) := by gcongr
      _ = _ := by field_simp
  rcases le_total (lg w) (lg z) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key z w h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), dist_comm, mul_comm (ang z)]; exact key w z h

lemma lg_le (z w : ℍ) : |lg z - lg w| ≤ dist z w := by
  have h1 : √(ang z * ang w) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [ang_le z, ang_le w, ang_pos z, ang_pos w])
  have h2 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have h3 : Real.sinh (|lg z - lg w| / 2) ≤ Real.sinh (dist z w / 2) := (sinh_lg z w).trans (mul_le_of_le_one_right h2 h1)
  linarith [Real.sinh_le_sinh.1 h3]

lemma lg_far {z w : ℍ} {ε ρ : ℝ} (hz : ang z ≤ ε) (hw : ang w ≤ ε) (h : dist z w ≤ 2 * ρ) : |lg z - lg w| ≤ 2 * Real.sinh ρ * ε := by
  have h0 : 0 ≤ ε := (ang_pos z).le.trans hz
  have h1 : √(ang z * ang w) ≤ ε := by
    rw [Real.sqrt_le_left h0, sq]; exact mul_le_mul hz hw (ang_pos w).le h0
  have h2 : Real.sinh (dist z w / 2) ≤ Real.sinh ρ := Real.sinh_le_sinh.2 (by linarith)
  have h3 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have h4 : |lg z - lg w| / 2 ≤ Real.sinh (|lg z - lg w| / 2) := Real.self_le_sinh_iff.2 (by positivity)
  have h5 := (sinh_lg z w).trans (mul_le_mul h2 h1 (Real.sqrt_nonneg _) (h3.trans h2))
  linarith

/-! ## 2. Stability of quasi-geodesic segments -/

/-- a chain far from the axis has a short projection -/
lemma chain {b : ℝ → ℍ} {ε ρ : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) : ∀ (n : ℕ) (s t : ℝ), s ≤ t → t - s ≤ n → (∀ p ∈ Icc s t, ang (b p) ≤ ε) →
    (∀ p ∈ Icc s t, ∀ q ∈ Icc s t, |p - q| ≤ 1 → dist (b p) (b q) ≤ 2 * ρ) → |lg (b s) - lg (b t)| ≤ n * (2 * Real.sinh ρ * ε)
  | 0, s, t, h, hn, _, _ => by
    have : s = t := by push_cast at hn; linarith
    simp [this]
  | n + 1, s, t, h, hn, ha, hd => by
    push_cast at hn
    have h1 : s ≤ max s (t - 1) := le_max_left _ _
    have h2 : max s (t - 1) ≤ t := max_le h (by linarith)
    have h3 := chain hρ hε n s (max s (t - 1)) h1 (by
      rcases le_total s (t - 1) with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h', sub_self]; positivity) (fun p hp => ha p ⟨hp.1, hp.2.trans h2⟩)
      fun p hp q hq => hd p ⟨hp.1, hp.2.trans h2⟩ q ⟨hq.1, hq.2.trans h2⟩
    have h4 := lg_far (ha _ ⟨h1, h2⟩) (ha t ⟨h, le_rfl⟩) (hd _ ⟨h1, h2⟩ t ⟨h, le_rfl⟩ (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [le_max_right s (t - 1)]))
    push_cast
    have := abs_sub_le (lg (b s)) (lg (b (max s (t - 1)))) (lg (b t))
    linarith

/-- the last time before `p₀` at which `F ≥ ε` -/
lemma exit {F : ℝ → ℝ} {ε a p₀ : ℝ} (hF : ContinuousOn F (Icc a p₀)) (ha : a ≤ p₀) (h : F p₀ < ε) :
    ∃ s ∈ Icc a p₀, (s = a ∨ ε ≤ F s) ∧ ∀ q ∈ Icc s p₀, F q ≤ ε := by
  by_cases hne : (Icc a p₀ ∩ F ⁻¹' Ici ε).Nonempty
  · have hc : IsCompact (Icc a p₀ ∩ F ⁻¹' Ici ε) := isCompact_Icc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hc.exists_isGreatest hne
    have h4 : ∀ q ∈ Ioc s p₀, F q ≤ ε := fun q hq => by
      by_contra! h5; exact absurd (h3 ⟨⟨h1.1.trans hq.1.le, hq.2⟩, h5.le⟩) (not_le.2 hq.1)
    have h5 : s < p₀ := lt_of_le_of_ne h1.2 fun e => by rw [e] at h2; exact absurd h (not_lt.2 h2)
    refine ⟨s, h1, Or.inr h2, fun q hq => ?_⟩
    rcases eq_or_lt_of_le hq.1 with e | e
    · subst e
      have h6 : Tendsto F (𝓝[Ioc s p₀] s) (𝓝 (F s)) := (hF s h1).mono_left (nhdsWithin_mono _ fun x hx => ⟨h1.1.trans hx.1.le, hx.2⟩)
      have : (𝓝[Ioc s p₀] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h5.ne]; exact ⟨le_rfl, h5.le⟩
      exact le_of_tendsto h6 (eventually_mem_nhdsWithin.mono h4)
    · exact h4 q ⟨e, hq.2⟩
  · refine ⟨a, ⟨le_rfl, ha⟩, Or.inl rfl, fun q hq => ?_⟩
    by_contra! h5; exact hne ⟨q, hq, h5.le⟩

noncomputable def eps (C : ℝ) : ℝ := 1 / (4 * C * Real.sinh C)
noncomputable def TT (C : ℝ) : ℝ := Real.log (2 / eps C)
/-- the radius of stability -/
noncomputable def RR (C : ℝ) : ℝ := TT C + C * (1 + (2 * C * (1 + 2 * TT C) + 1))

lemma eps_pos {C : ℝ} (hC : 1 ≤ C) : 0 < eps C := by
  have : 0 < Real.sinh C := Real.sinh_pos_iff.2 (by linarith)
  unfold eps; positivity

lemma TT_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ TT C := by
  have h1 : 1 ≤ Real.sinh C := hC.trans (Real.self_le_sinh_iff.2 (by linarith))
  refine Real.log_nonneg ((one_le_div (eps_pos hC)).2 ?_)
  rw [eps, div_le_iff₀ (by positivity)]; nlinarith

/-- **Stability of quasi-geodesics.** `b` is a quasi-geodesic whose ends are at distance at most `M` from the ends of the segment `[P 0, P ℓ]`. A point whose
parameter is far (in terms of `M`) from both ends lies at distance at most `RR C` from the axis; this bound does not depend on `M`. -/
theorem stab {C M ℓ : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) {b : ℝ → ℍ} (hb : ContinuousOn b (Icc 0 ℓ))
    (h1 : ∀ p ∈ Icc 0 ℓ, ∀ q ∈ Icc 0 ℓ, dist (b p) (b q) ≤ C * (1 + |p - q|)) (h2 : ∀ p ∈ Icc 0 ℓ, ∀ q ∈ Icc 0 ℓ, |p - q| ≤ C * (1 + dist (b p) (b q)))
    (e0 : dist (b 0) (P 0) ≤ M) (e1 : dist (b ℓ) (P ℓ) ≤ M) {p₀ : ℝ} (g0 : 2 * C * (1 + 2 * (TT C + M)) + 1 < p₀)
    (g1 : 2 * C * (1 + 2 * (TT C + M)) + 1 < ℓ - p₀) : dist (b p₀) (P (lg (b p₀))) ≤ RR C := by
  have hT := TT_nonneg hC
  have hε := eps_pos hC
  have hsC : 0 < Real.sinh C := Real.sinh_pos_iff.2 (by linarith)
  have hK : 0 ≤ 2 * C * (1 + 2 * (TT C + M)) + 1 := by positivity
  rcases le_or_gt (eps C) (ang (b p₀)) with h | h
  · refine (proj_log hε h).trans ?_
    change TT C ≤ RR C
    unfold RR; have : 0 ≤ C * (1 + (2 * C * (1 + 2 * TT C) + 1)) := by positivity
    linarith
  have hF : ContinuousOn (fun p => ang (b p)) (Icc 0 ℓ) := ang_cont.comp_continuousOn hb
  obtain ⟨s, hs, hs1, hs2⟩ := exit (F := fun p => ang (b p)) (hF.mono (Icc_subset_Icc le_rfl (by linarith))) (by linarith : 0 ≤ p₀) h
  obtain ⟨t', ht, ht1, ht2⟩ := exit (F := fun p => ang (b (-p))) (a := -ℓ) (p₀ := -p₀)
    (hF.comp (f := fun p : ℝ => -p) (by fun_prop) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩) (by linarith) (by simpa using h)
  obtain ⟨t, rfl⟩ : ∃ t, t' = -t := ⟨-t', by simp⟩
  simp only [neg_neg] at ht1 ht2
  have ht' : t ∈ Icc p₀ ℓ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht2' : ∀ q ∈ Icc p₀ t, ang (b q) ≤ eps C := fun q hq => by
    have := ht2 (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩; simpa using this
  have hst : s ≤ t := hs.2.trans ht'.1
  have hsI : s ∈ Icc 0 ℓ := ⟨hs.1, hst.trans ht'.2⟩
  have htI : t ∈ Icc 0 ℓ := ⟨hs.1.trans hst, ht'.2⟩
  have hsub : ∀ p ∈ Icc s t, p ∈ Icc 0 ℓ := fun p hp => ⟨hs.1.trans hp.1, hp.2.trans ht'.2⟩
  have hall : ∀ p ∈ Icc s t, ang (b p) ≤ eps C := fun p hp => by
    rcases le_total p p₀ with h' | h'
    · exact hs2 p ⟨hp.1, h'⟩
    · exact ht2' p ⟨h', hp.2⟩
  -- the length of the excursion
  have hlen : |lg (b s) - lg (b t)| ≤ (t - s + 1) / (2 * C) := by
    have hn := Nat.le_ceil (t - s)
    have hn' := (Nat.ceil_lt_add_one (sub_nonneg.2 hst)).le
    refine (chain (ρ := C) (by linarith) hε.le ⌈t - s⌉₊ s t hst hn hall fun p hp q hq hpq => (h1 p (hsub p hp) q (hsub q hq)).trans (by nlinarith)).trans ?_
    have e : 2 * Real.sinh C * eps C = 1 / (2 * C) := by unfold eps; field_simp; ring
    rw [e, mul_one_div]; gcongr
  have hexc : ∀ {A : ℝ}, dist (b s) (P (lg (b s))) ≤ A → dist (b t) (P (lg (b t))) ≤ A → t - s ≤ 2 * C * (1 + 2 * A) + 1 := fun {A} h3 h4 => by
    have h5 := h2 t htI s hsI
    rw [abs_of_nonneg (sub_nonneg.2 hst)] at h5
    have h6 : dist (b t) (b s) ≤ A + (t - s + 1) / (2 * C) + A := by
      have a1 := dist_triangle4 (b t) (P (lg (b t))) (P (lg (b s))) (b s)
      rw [dist_P, dist_comm (P (lg (b s))), abs_sub_comm] at a1; linarith
    have h7 : t - s ≤ C * (1 + (A + (t - s + 1) / (2 * C) + A)) := h5.trans (by gcongr)
    have h8 : C * (1 + (A + (t - s + 1) / (2 * C) + A)) = C * (1 + 2 * A) + (t - s + 1) / 2 := by field_simp; ring
    rw [h8] at h7; linarith
  have hsT : s = 0 ∨ dist (b s) (P (lg (b s))) ≤ TT C := hs1.imp id fun h => proj_log hε h
  have htT : t = ℓ ∨ dist (b t) (P (lg (b t))) ≤ TT C := ht1.imp (fun h => by linarith) fun h => proj_log hε h
  have hsM : dist (b s) (P (lg (b s))) ≤ TT C + M := by
    rcases hsT with e | e
    · rw [e]; exact ((proj_le _ 0).trans e0).trans (by linarith)
    · linarith
  have htM : dist (b t) (P (lg (b t))) ≤ TT C + M := by
    rcases htT with e | e
    · rw [e]; exact ((proj_le _ ℓ).trans e1).trans (by linarith)
    · linarith
  have h3 := hexc hsM htM
  have hs3 := hsT.resolve_left fun e => by rw [e] at h3; linarith [ht'.1]
  have ht3 := htT.resolve_left fun e => by rw [e] at h3; linarith [hs.2]
  have h4 := hexc hs3 ht3
  have h5 := h1 p₀ (hsub p₀ ⟨hs.2, ht'.1⟩) s hsI
  rw [abs_of_nonneg (sub_nonneg.2 hs.2)] at h5
  have h6 : dist (b p₀) (b s) ≤ C * (1 + (2 * C * (1 + 2 * TT C) + 1)) := h5.trans (by gcongr; linarith [ht'.1])
  calc _ ≤ dist (b p₀) (P (lg (b s))) := proj_le _ _
    _ ≤ _ := dist_triangle _ (b s) _
    _ ≤ RR C := by unfold RR; linarith

/-- a point with a small excess over `[P 0, P ℓ]` is close to the axis -/
lemma near_axis {o : ℍ} {ℓ κ : ℝ} (hκ : dist o (P 0) + dist o (P ℓ) ≤ ℓ + κ) : dist o (P (lg o)) ≤ 2 * Real.log 2 + κ / 2 := by
  have ha := ang_pos o
  have h0 : ∀ x : ℝ, Real.exp x / 2 ≤ Real.cosh x := fun x => by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  have h1 : ∀ s : ℝ, Real.cosh (lg o - s) / ang o ≤ Real.exp (dist o (P s)) := fun s => by
    have := Real.exp_le_exp.2 (show -dist o (P s) ≤ dist o (P s) by linarith [dist_nonneg (x := o) (y := P s)])
    rw [← cosh_P, Real.cosh_eq]; linarith
  have h2 : (Real.exp (lg o) / 2 / ang o) * (Real.exp (ℓ - lg o) / 2 / ang o) ≤ Real.exp (ℓ + κ) := by
    refine le_trans ?_ (Real.exp_le_exp.2 hκ)
    rw [Real.exp_add]
    have a1 := h1 0; have a2 := h1 ℓ
    rw [sub_zero] at a1
    rw [← Real.cosh_neg, neg_sub] at a2
    gcongr
    · exact le_trans (by gcongr; exact h0 _) a1
    · exact le_trans (by gcongr; exact h0 _) a2
  have h3 : (1 / ang o) ^ 2 ≤ (2 * Real.exp (κ / 2)) ^ 2 := by
    have e1 : (Real.exp (lg o) / 2 / ang o) * (Real.exp (ℓ - lg o) / 2 / ang o) = Real.exp ℓ * (1 / ang o) ^ 2 / 4 := by
      rw [Real.exp_sub]; field_simp; ring
    have e2 : (2 * Real.exp (κ / 2)) ^ 2 = 4 * Real.exp κ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero]; ring
    rw [e1, Real.exp_add] at h2
    rw [e2]
    have := Real.exp_pos ℓ
    by_contra! h; nlinarith
  have h4 : 1 / ang o ≤ 2 * Real.exp (κ / 2) := le_of_sq_le_sq h3 (by positivity)
  have h5 := le_exp_cosh (d := dist o (P (lg o))) (x := 2 * Real.exp (κ / 2)) (by rw [cosh_P, sub_self, Real.cosh_zero]; exact h4)
  refine h5.trans (le_of_eq ?_)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring

noncomputable def GG (C κ : ℝ) : ℝ := RR C + C * (1 + (2 * Real.log 2 + κ / 2))

/-- **The image of a point near the middle of a long segment has bounded excess over the segment.** The bound does not depend on `M`. -/
theorem excess {C κ M : ℝ} (hC : 1 ≤ C) (hκ : 0 ≤ κ) (hM : 0 ≤ M) : ∃ L : ℝ, ∀ (ρ : ℍ → ℍ) (ℓ : ℝ) (o : ℍ), 0 ≤ ℓ → Continuous (fun t => ρ (P t)) →
    (∀ z w, dist (ρ z) (ρ w) ≤ C * (1 + dist z w)) → (∀ z w, dist z w ≤ C * (1 + dist (ρ z) (ρ w))) →
    dist (ρ (P 0)) (P 0) ≤ M → dist (ρ (P ℓ)) (P ℓ) ≤ M → dist (ρ o) o ≤ M → dist o (P 0) + dist o (P ℓ) ≤ ℓ + κ →
    L < dist o (P 0) → L < dist o (P ℓ) → dist (ρ o) (P 0) + dist (ρ o) (P ℓ) ≤ ℓ + 2 * GG C κ := by
  set δ := 2 * Real.log 2 + κ / 2 with hδ
  have hδ0 : 0 ≤ δ := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have hT := TT_nonneg hC
  have hG : 0 ≤ GG C κ := by unfold GG RR; positivity
  set K := 2 * C * (1 + 2 * (TT C + M)) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + δ + κ + GG C κ + M + δ, fun ρ ℓ o hℓ hc h1 h2 e0 e1 e2 he l0 l1 => ?_⟩
  have hn := near_axis he
  rw [← hδ] at hn
  set X := lg o with hX
  have a0 : dist o (P 0) ≤ δ + |X| := by have := dist_triangle o (P X) (P 0); rw [dist_P, sub_zero] at this; linarith
  have a1 : dist o (P ℓ) ≤ δ + |X - ℓ| := by have := dist_triangle o (P X) (P ℓ); rw [dist_P] at this; linarith
  have b0 : |X| ≤ dist o (P 0) := by have := lg_le o (P 0); rwa [lg_P, sub_zero] at this
  have b1 : |X - ℓ| ≤ dist o (P ℓ) := by have := lg_le o (P ℓ); rwa [lg_P] at this
  have hX0 : 0 ≤ X := by
    by_contra! h
    rw [abs_of_neg h] at a0 b0
    rw [abs_of_neg (by linarith : X - ℓ < 0)] at b1
    linarith
  have hX1 : X ≤ ℓ := by
    by_contra! h
    rw [abs_of_nonneg hX0] at b0
    rw [abs_of_pos (by linarith : 0 < X - ℓ)] at a1 b1
    linarith
  rw [abs_of_nonneg hX0] at a0
  rw [abs_of_nonpos (by linarith : X - ℓ ≤ 0)] at a1
  have hs := stab hC hM (b := fun t => ρ (P t)) hc.continuousOn (fun p _ q _ => by have := h1 (P p) (P q); rwa [dist_P] at this)
    (fun p _ q _ => by have := h2 (P p) (P q); rwa [dist_P] at this) e0 e1 (p₀ := X) (by linarith) (by linarith)
  set Z := lg (ρ (P X)) with hZ
  have hg : dist (ρ o) (P Z) ≤ GG C κ := by
    have c1 := dist_triangle (ρ o) (ρ (P X)) (P Z)
    have c2 : dist (ρ o) (ρ (P X)) ≤ C * (1 + δ) := (h1 _ _).trans (by gcongr)
    unfold GG; rw [← hδ]; linarith
  have hZX : |Z - X| ≤ GG C κ + M + δ := by
    rw [← dist_P]
    have := dist_triangle4 (P Z) (ρ o) o (P X)
    rw [dist_comm (P Z) (ρ o)] at this; linarith
  have hZ' := abs_le.1 hZX
  have d0 := dist_triangle (ρ o) (P Z) (P 0)
  have d1 := dist_triangle (ρ o) (P Z) (P ℓ)
  rw [dist_P, sub_zero, abs_of_nonneg (by linarith)] at d0
  rw [dist_P, abs_of_nonpos (by linarith)] at d1
  linarith

end GeneralMultibrot.UnboundedMotionDisplaceHyperbolic

