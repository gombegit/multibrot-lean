/- Degree-neutral explicit correction coordinate and log path and
uniform avoidance, adapted from Kurik Centers.lean, Apache-2.0,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.ActualMotionBasinRetraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000
def chi (q : ℝ) (b : ℂ) : ℂ := ((1 - b) - q * (1 + b)) / ((1 - b) + q * (1 + b))
/-- the denominator of `χ` -/
lemma chi_den {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : 2 * q ≤ ‖(1 - b) + q * (1 + b)‖ := by
  have h2 := re_le_norm b
  have h3 : ((1 - b) + q * (1 + b)).re = (1 + q) - (1 - q) * b.re := by simp; ring
  have h4 := re_le_norm ((1 - b) + q * (1 + b))
  rw [h3] at h4
  nlinarith

lemma chi_den_ne {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : (1 - b) + q * (1 + b) ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (chi_den h0 h1 hb))

lemma chi_chi {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : chi q (chi q b) = b := by
  have h := chi_den_ne h0 h1 hb
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  unfold chi
  set D := (1 - b) + q * (1 + b) with hD
  have e1 : 1 - (1 - b - q * (1 + b)) / D = 2 * q * (1 + b) / D := by rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, hD]; ring
  have e2 : 1 + (1 - b - q * (1 + b)) / D = 2 * (1 - b) / D := by rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h, hD]; ring
  rw [e1, e2]
  have e3 : 2 * q * (1 + b) / D + q * (2 * (1 - b) / D) = 4 * q / D := by field_simp; ring
  rw [e3]
  field_simp; ring

lemma chi_sub {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b b' : ℂ} (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) : ‖chi q b - chi q b'‖ ≤ ‖b - b'‖ / q := by
  have h := chi_den_ne h0 h1 hb
  have h' := chi_den_ne h0 h1 hb'
  have e : chi q b - chi q b' = -(4 * q) * (b - b') / (((1 - b) + q * (1 + b)) * ((1 - b') + q * (1 + b'))) := by
    unfold chi; field_simp; ring
  have hn : ‖(-(4 * (q : ℂ)))‖ = 4 * q := by rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg h0.le]; norm_num
  rw [e, norm_div, norm_mul, norm_mul, hn, div_le_div_iff₀ (mul_pos (norm_pos_iff.2 h) (norm_pos_iff.2 h')) h0]
  have h2 : (2 * q) * (2 * q) ≤ ‖(1 - b) + q * (1 + b)‖ * ‖(1 - b') + q * (1 + b')‖ :=
    mul_le_mul (chi_den h0 h1 hb) (chi_den h0 h1 hb') (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (b - b')]

lemma normSq_chi {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖(1 - b) + q * (1 + b)‖ ^ 2 * (1 - ‖chi q b‖ ^ 2) = 4 * q * (1 - ‖b‖ ^ 2) := by
  have h := norm_pos_iff.2 (chi_den_ne h0 h1 hb)
  rw [chi, norm_div, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, normSq_apply]
  simp; ring

lemma norm_chi_le {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1) : ‖chi q b‖ ≤ 1 := by
  have h := normSq_chi h0 h1 hb
  have h2 : 0 < ‖(1 - b) + q * (1 + b)‖ ^ 2 := by have := norm_pos_iff.2 (chi_den_ne h0 h1 hb); positivity
  have h3 : 0 ≤ 4 * q * (1 - ‖b‖ ^ 2) := by have : ‖b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
                                            have : 0 ≤ 1 - ‖b‖ ^ 2 := by linarith
                                            positivity
  rw [← h] at h3
  have h4 := nonneg_of_mul_nonneg_right h3 h2
  nlinarith [norm_nonneg (chi q b)]

lemma norm_chi_eq {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b : ℂ} (hb : ‖b‖ = 1) : ‖chi q b‖ = 1 := by
  have h := normSq_chi h0 h1 hb.le
  have h2 : 0 < ‖(1 - b) + q * (1 + b)‖ ^ 2 := by have := norm_pos_iff.2 (chi_den_ne h0 h1 hb.le); positivity
  rw [hb, one_pow, sub_self, mul_zero] at h
  have h4 := (mul_eq_zero.1 h).resolve_left h2.ne'
  have h5 : ‖chi q b‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5

/-- the path in the coordinate `log χ`: from `L₀` straight to `iπ`, then along the imaginary axis to `iθ` -/
noncomputable def ell (L₀ : ℂ) (θ t : ℝ) : ℂ :=
  L₀ + ((min (2 * t) 1 : ℝ) : ℂ) * (π * Complex.I - L₀) + ((max (2 * t - 1) 0 : ℝ) : ℂ) * ((θ - π) * Complex.I)

lemma ell_zero (L₀ : ℂ) (θ : ℝ) : ell L₀ θ 0 = L₀ := by simp [ell]
lemma ell_one (L₀ : ℂ) (θ : ℝ) : ell L₀ θ 1 = θ * Complex.I := by
  rw [ell, min_eq_right (by norm_num), max_eq_left (by norm_num)]; push_cast; ring

lemma ell_first {L₀ : ℂ} {θ t : ℝ} (ht : t ≤ 1 / 2) : ell L₀ θ t = L₀ + ((2 * t : ℝ) : ℂ) * (π * Complex.I - L₀) := by
  rw [ell, min_eq_left (by linarith), max_eq_right (by linarith)]; push_cast; ring

lemma ell_second {L₀ : ℂ} {θ t : ℝ} (ht : 1 / 2 ≤ t) : ell L₀ θ t = ((π + (2 * t - 1) * (θ - π) : ℝ) : ℂ) * Complex.I := by
  rw [ell, min_eq_right (by linarith), max_eq_left (by linarith)]; push_cast; ring

lemma ell_re {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ t : ℝ} (ht : 0 ≤ t) : L₀.re ≤ (ell L₀ θ t).re ∧ (ell L₀ θ t).re ≤ 0 := by
  rcases le_total t (1 / 2) with h | h
  · have : (ell L₀ θ t).re = L₀.re * (1 - 2 * t) := by rw [ell_first h]; simp; ring
    rw [this]; constructor <;> nlinarith
  · have : (ell L₀ θ t).re = 0 := by rw [ell_second h]; simp
    rw [this]; exact ⟨hL, le_rfl⟩

lemma ell_sub (L₀ : ℂ) (θ s t : ℝ) : ‖ell L₀ θ s - ell L₀ θ t‖ ≤ (2 * ‖π * Complex.I - L₀‖ + 2 * |θ - π|) * |s - t| := by
  have e : ell L₀ θ s - ell L₀ θ t = ((min (2 * s) 1 - min (2 * t) 1 : ℝ) : ℂ) * (π * Complex.I - L₀) +
      ((max (2 * s - 1) 0 - max (2 * t - 1) 0 : ℝ) : ℂ) * ((θ - π) * Complex.I) := by
    unfold ell; rw [ofReal_sub, ofReal_sub]; ring
  have h1 : |min (2 * s) 1 - min (2 * t) 1| ≤ 2 * |s - t| := by
    rw [min_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (s - t) <;> linarith
  have h2 : |max (2 * s - 1) 0 - max (2 * t - 1) 0| ≤ 2 * |s - t| := by
    rw [max_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (s - t) <;> linarith
  have h3 : ‖((θ : ℂ) - π) * Complex.I‖ = |θ - π| := by
    rw [norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, h3]
  have := abs_nonneg (θ - π)
  have := norm_nonneg (π * Complex.I - L₀)
  nlinarith [mul_le_mul_of_nonneg_right h1 this, mul_le_mul_of_nonneg_right h2 (abs_nonneg (θ - π))]

/-- the exponential contracts the closed left half-plane -/
lemma exp_sub_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) : ‖exp a - exp b‖ ≤ ‖a - b‖ := by
  have h := (convex_halfSpace_re_le (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := exp) (C := 1) (x := b) (y := a)
    (fun z _ => Complex.differentiableAt_exp) (fun z hz => by rw [Complex.deriv_exp, norm_exp]; exact Real.exp_le_one_iff.2 hz) hb ha
  simpa using h

/-- the path of Section 10.3 in the disk coordinate `b` -/
noncomputable def kap (q : ℝ) (L₀ : ℂ) (θ t : ℝ) : ℂ := chi q (exp (ell L₀ θ t))

lemma norm_exp_le {a : ℂ} (h : a.re ≤ 0) : ‖exp a‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.2 h

lemma kap_norm {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ t : ℝ} (ht : 0 ≤ t) : ‖kap q L₀ θ t‖ ≤ 1 :=
  norm_chi_le h0 h1 (norm_exp_le (ell_re hL ht).2)

lemma kap_sub {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖kap q L₀ θ s - kap q L₀ θ t‖ ≤ (2 * ‖π * Complex.I - L₀‖ + 2 * |θ - π|) / q * |s - t| := by
  have h2 := (ell_re (θ := θ) hL hs).2
  have h3 := (ell_re (θ := θ) hL ht).2
  refine (chi_sub h0 h1 (norm_exp_le h2) (norm_exp_le h3)).trans ?_
  rw [div_mul_eq_mul_div]
  gcongr
  exact (exp_sub_le h2 h3).trans (ell_sub _ _ _ _)

/-! ## Exchange of initial parts -/

/-- distance in the disk coordinate from distance in `χ` -/
lemma chi_dist {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {b p : ℂ} (hb : ‖b‖ ≤ 1) (hp : ‖p‖ ≤ 1) : q * ‖chi q b - chi q p‖ ≤ ‖b - p‖ := by
  have := chi_sub h0 h1 hb hp
  rwa [le_div_iff₀ h0, mul_comm] at this

/-- `kap` as a path -/
noncomputable def kapP {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {L₀ : ℂ} (hL : L₀.re ≤ 0) {θ : ℝ} {b u : ℂ} (hb : ‖b‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hbL : exp L₀ = chi q b) (hθ : exp (θ * Complex.I) = chi q u) : Path b u :=
  ⟨⟨fun t => kap q L₀ θ t, by
    have hk : ∀ s t : I, dist (kap q L₀ θ s) (kap q L₀ θ t) ≤ ((2 * ‖π * Complex.I - L₀‖ + 2 * |θ - π|) / q).toNNReal * dist s t := fun s t => by
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact kap_sub h0 h1 hL s.2.1 t.2.1
    exact (LipschitzWith.of_dist_le_mul hk).continuous⟩,
    by simp [kap, ell_zero, hbL, chi_chi h0 h1 hb], by simp [kap, ell_one, hθ, chi_chi h0 h1 hu]⟩

lemma cout_rd {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    cout ρ (rd (1 / 2) u t) = ((max ρ (1 / 2 + t / 2) : ℝ) : ℂ) * u := by
  have hn : ‖rd (1 / 2) u t‖ = 1 / 2 + t / 2 := by
    rw [rd, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; ring
  have hp : (0 : ℝ) < 1 / 2 + t / 2 := by linarith
  unfold cout
  rw [hn]
  split_ifs with h
  · rw [max_eq_left h.le, rad', hn, rd, ← mul_assoc, ← ofReal_mul]; congr 2
    rw [show 1 / 2 + (1 - 1 / 2) * t = 1 / 2 + t / 2 by ring, div_mul_cancel₀ _ hp.ne']
  · rw [max_eq_right (not_lt.1 h), rd]; congr 2; ring

/-- the radius of argument `u` from modulus `ρ`, which waits at modulus `ρ` -/
noncomputable def radP {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) (u : ℂ) : Path ((ρ : ℂ) * u) u :=
  ⟨⟨fun t => ((max ρ (1 / 2 + t / 2) : ℝ) : ℂ) * u,
    (continuous_ofReal.comp (continuous_const.max (by fun_prop))).mul continuous_const⟩,
    by simp only [Icc.coe_zero, zero_div, add_zero]; rw [max_eq_left h2],
    by simp only [Icc.coe_one]; rw [show (1:ℝ) / 2 + 1 / 2 = 1 by norm_num, max_eq_right h1]; simp⟩

lemma radP_apply {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) (u : ℂ) (t : I) : radP h1 h2 u t = ((max ρ (1 / 2 + (t : ℝ) / 2) : ℝ) : ℂ) * u := rfl

lemma radP_norm {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) {u : ℂ} (hu : ‖u‖ = 1) (t : I) : ρ ≤ ‖radP h1 h2 u t‖ ∧ ‖radP h1 h2 u t‖ ≤ 1 := by
  have h3 : ρ ≤ max ρ (1 / 2 + (t : ℝ) / 2) := le_max_left _ _
  rw [radP_apply, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨h3, max_le h1 (by linarith [t.2.2])⟩

lemma radP_sub {ρ : ℝ} (h1 : ρ ≤ 1) (h2 : 1 / 2 ≤ ρ) {u : ℂ} (hu : ‖u‖ = 1) (s t : I) :
    ‖radP h1 h2 u s - radP h1 h2 u t‖ ≤ |(s : ℝ) - t| := by
  rw [radP_apply, radP_apply, ← sub_mul, norm_mul, hu, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, max_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases ((s : ℝ) - t) <;> linarith

/-- The first log leg stays a controlled distance from 1 even when the
degree-dependent terminal mark approaches 1 as d increases. -/
lemma leg_far_general {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){L:ℂ}
    (hL:‖exp L‖≤1-δ)(hArg:|L.im|≤π/2){θ t:ℝ}(ht:0≤t)(ht1:t≤1/2):
    δ/4≤‖exp (ell L θ t)-1‖:=by
  have hRe:L.re≤0:=by
    rw [norm_exp] at hL
    exact Real.exp_le_one_iff.1 (by linarith)
  have hre:(ell L θ t).re=L.re*(1-2*t):=by rw [ell_first ht1];simp;ring
  have him:(ell L θ t).im=(1-2*t)*L.im+2*t*π:=by rw [ell_first ht1];simp;ring
  by_cases h:2*t≤3/4
  · let X:=Real.exp (L.re/4)
    have hX:0≤X:=(Real.exp_pos _).le
    have hX1:X≤1:=Real.exp_le_one_iff.2 (by linarith)
    have hXp:X^4=‖exp L‖:=by dsimp [X];rw [←Real.exp_nat_mul,norm_exp];congr 1;push_cast;ring
    have hXδ:δ/4≤1-X:=by
      have h1:X^4≤1-δ:=hXp ▸ hL
      have h2:X^4≥4*X-3:=by nlinarith [sq_nonneg (1-X),mul_nonneg (sq_nonneg (1-X)) (show 0≤X^2+2*X+3 by positivity)]
      linarith
    have he:‖exp (ell L θ t)‖≤X:=by
      rw [norm_exp,hre];apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (neg_nonneg.mpr hRe) (show 0≤1-2*t-1/4 by linarith)]
    have hh:=norm_sub_norm_le (1:ℂ) (exp (ell L θ t))
    rw [norm_one,norm_sub_rev] at hh
    linarith
  · have hA:=abs_le.1 hArg
    have hpi:=Real.pi_pos
    have hcos:Real.cos (ell L θ t).im≤0:=by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> rw [him] <;>
        nlinarith [mul_nonneg (show 0≤1-2*t by linarith) (show 0≤L.im+π/2 by linarith),
          mul_nonneg (show 0≤1-2*t by linarith) (show 0≤π/2-L.im by linarith),
          mul_nonneg (show 0≤2*t-3/4 by linarith) hpi.le]
    have hRe':(exp (ell L θ t)-1).re≤ -1:=by
      rw [sub_re,exp_re,one_re]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (ell L θ t).re).le hcos]
    have h9:=abs_re_le_norm (exp (ell L θ t)-1)
    have h10:=neg_abs_le (exp (ell L θ t)-1).re
    linarith

/-- Complete explicit correction path stays at order q*δ from every
prior physical mark in the common basin chart. The two possible
categories are exactly the critical mark χ=0 and the other marks
near χ=1. The second leg is on the actual unit-circle boundary. -/
theorem kap_prior_mark_avoid {q δ:ℝ}(hq:0<q)(hq1:q≤1)(hδ:0<δ)(hδ1:δ≤1)
    {L:ℂ}(hLow:δ≤‖exp L‖)(hHigh:‖exp L‖≤1-δ)(hArg:|L.im|≤π/2)
    {θ:ℝ}{b:ℂ}(hb:‖b‖≤1-q)
    (hMark:chi q b=0 ∨ ‖chi q b-1‖≤δ/8)
    (t:unitInterval):q*δ/8≤‖kap q L θ t-b‖:=by
  have hL:L.re≤0:=by rw [norm_exp] at hHigh;exact Real.exp_le_one_iff.1 (by linarith)
  have hk:=kap_norm hq hq1 (θ:=θ) hL t.property.1
  have hb1:‖b‖≤1:=hb.trans (by linarith)
  have h2:=ell_re (θ:=θ) hL t.property.1
  have h3:chi q (kap q L θ t)=exp (ell L θ t):=
    chi_chi hq hq1 (norm_exp_le h2.2)
  rcases hMark with hzero|hNear
  · have hDist:=chi_dist hq hq1 hk hb1
    rw [h3,hzero,sub_zero,norm_exp] at hDist
    rw [norm_exp] at hLow
    have hBound:=hLow.trans (Real.exp_le_exp.2 h2.1)
    nlinarith [mul_nonneg hq.le (show 0≤Real.exp (ell L θ t).re-δ by linarith)]
  · by_cases ht:(t:ℝ)≤1/2
    · have hFar:=leg_far_general hδ hδ1 hHigh hArg (θ:=θ) t.property.1 ht
      have hDist:=chi_dist hq hq1 hk hb1
      rw [h3] at hDist
      have hh:=norm_sub_le_norm_sub_add_norm_sub (exp (ell L θ t)) (chi q b) 1
      have hB:δ/8≤‖exp (ell L θ t)-chi q b‖:=by linarith
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hB)]
    · have hk1:‖kap q L θ t‖=1:=by
        unfold kap
        apply norm_chi_eq hq hq1
        rw [ell_second (by linarith),norm_exp_ofReal_mul_I]
      have hB:=norm_sub_norm_le (kap q L θ t) b
      rw [hk1] at hB
      nlinarith [mul_nonneg hq.le (show 0≤1-δ by linarith)]

end GeneralMultibrot.ActualMotionQuasisymmetry
