/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/ArmLoop.lean §§1,2,6;
MLC/DiskGeom.lean. Actual hyperbolic distance and universal-cover balls. -/
module
public import GeneralMultibrot.UnboundedPLYLoopMetric

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate unitInterval ENNReal
namespace GeneralMultibrot.UnboundedDiskMetric
open UnboundedCuspTheory
open UnboundedPunctureCharts (lift_eq)
set_option maxHeartbeats 2000000

namespace Pick
/-- `|1 - ā z|² = |z - a|² + (1 - |z|²)(1 - |a|²)` -/
lemma sq_one_sub (a z : ℂ) : ‖1 - conj a * z‖ ^ 2 = ‖z - a‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]; ring

/-- the automorphism of the disk that takes `a` to `0` -/
noncomputable def φ (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

lemma pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]

lemma den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 := sq_one_sub a z
  rw [h, norm_zero] at h1
  nlinarith [mul_pos (pos hz) (pos ha), sq_nonneg ‖z - a‖]

lemma φ_sq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖φ a z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  have h := norm_pos_iff.2 (den_ne ha hz)
  rw [φ, norm_div, div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), sq_one_sub]; ring

lemma φ_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖φ a z‖ < 1 := by
  have h := norm_pos_iff.2 (den_ne ha hz)
  have h1 := φ_sq ha hz
  have h2 : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := div_pos (mul_pos (pos hz) (pos ha)) (by positivity)
  nlinarith [norm_nonneg (φ a z)]

lemma φ_diff {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (φ a) (ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => z - a) (ball 0 1) := differentiableOn_id.sub_const a
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1 - conj a * z) (ball 0 1) :=
    (differentiableOn_id.const_mul (conj a)).const_sub 1
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, (fun z : ℂ => 1 - conj a * z) z ≠ 0 := fun z hz => den_ne ha (mem_ball_zero_iff.1 hz)
  exact h1.div h2 h3

lemma φ_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : φ (-a) (φ a z) = z := by
  have h := den_ne ha hz
  have h1 : (1 : ℂ) - conj a * a ≠ 0 := den_ne ha ha
  have h2 : (1 : ℂ) - conj (-a) * φ a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [φ, map_neg]; field_simp; ring
  rw [show φ (-a) (φ a z) = (φ a z - -a) / (1 - conj (-a) * φ a z) from rfl, h2]
  have h3 : φ a z - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [φ, sub_neg_eq_add, div_add' _ _ _ h]; congr 1; ring
  rw [h3, div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ h1]

/-- the exponential of the hyperbolic distance to the origin -/
noncomputable def E (u : ℂ) : ℝ := (1 + ‖u‖) / (1 - ‖u‖)

lemma E_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < E u := div_pos (by linarith [norm_nonneg u]) (by linarith)

lemma E_le_iff {u : ℂ} (hu : ‖u‖ < 1) {r : ℝ} (hr : r < 1) : E u ≤ (1 + r) / (1 - r) ↔ ‖u‖ ≤ r := by
  rw [E, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- the triangle inequality for `E` -/
lemma E_tri {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : E x ≤ E y * ((1 + ‖φ y x‖) / (1 - ‖φ y x‖)) := by
  have hr1 := φ_lt hy hx
  set r := ‖φ y x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hy0 := norm_nonneg y
  have hx0 := norm_nonneg x
  -- `1 - |x|² ≥ (1 - |y|²)(1 - r²) / (1 + |y| r)²`
  have h1 : (1 - ‖y‖ ^ 2) * (1 - r ^ 2) ≤ (1 - ‖x‖ ^ 2) * (1 + ‖y‖ * r) ^ 2 := by
    have hy' : ‖-y‖ < 1 := by rwa [norm_neg]
    have h2 := φ_sq hy' hr1
    rw [φ_neg hy hx, norm_neg, map_neg, neg_mul, sub_neg_eq_add] at h2
    have h3 : 0 < ‖1 + conj y * φ y x‖ := by
      have := norm_pos_iff.2 (den_ne hy' hr1); rwa [map_neg, neg_mul, sub_neg_eq_add] at this
    have h4 : ‖1 + conj y * φ y x‖ ≤ 1 + ‖y‖ * r := by
      refine (norm_add_le _ _).trans ?_; rw [norm_one, norm_mul, RCLike.norm_conj]
    rw [eq_div_iff (by positivity)] at h2
    have h5 : (1 - ‖x‖ ^ 2) * ‖1 + conj y * φ y x‖ ^ 2 ≤ (1 - ‖x‖ ^ 2) * (1 + ‖y‖ * r) ^ 2 := by
      have := (pos hx).le; gcongr
    rw [h2] at h5; linarith
  have h6 : ‖x‖ * (1 + ‖y‖ * r) ≤ ‖y‖ + r := by
    have h7 : (‖x‖ * (1 + ‖y‖ * r)) ^ 2 ≤ (‖y‖ + r) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h7 (by positivity)
  rw [E, E, div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
  nlinarith


end Pick
/-- the hyperbolic distance (curvature `-1`) of the unit disk -/
noncomputable def dd (a b : ℂ) : ℝ := Real.log ((1 + pd a b) / (1 - pd a b))

lemma mem_ball1 {u : ℂ} : u ∈ ball (0 : ℂ) 1 ↔ ‖u‖ < 1 := mem_ball_zero_iff

lemma pd_eq_φ (a b : ℂ) : ‖Pick.φ a b‖ = pd a b := by rw [Pick.φ, norm_div, pd, norm_sub_rev]

lemma ee_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 ≤ (1 + pd a b) / (1 - pd a b) := by
  have h1 := pd_lt_one ha hb
  have h2 := pd_nonneg a b
  rw [le_div_iff₀ (by linarith)]; linarith

lemma exp_dd {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : Real.exp (dd a b) = (1 + pd a b) / (1 - pd a b) :=
  Real.exp_log (by linarith [ee_pos ha hb])

lemma dd_nonneg {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 ≤ dd a b := Real.log_nonneg (ee_pos ha hb)

lemma dd_comm (a b : ℂ) : dd a b = dd b a := by rw [dd, dd, pd_comm]

lemma exp_dd_zero {u : ℂ} (hu : ‖u‖ < 1) : Real.exp (dd 0 u) = Pick.E u := by
  rw [exp_dd (by simp) hu, pd_zero, Pick.E]

lemma dd_self (a : ℂ) : dd a a = 0 := by simp [dd, pd]

/-- monotonicity in the pseudohyperbolic distance -/
lemma dd_le_dd {a b a' b' : ℂ} (ha' : ‖a'‖ < 1) (hb' : ‖b'‖ < 1) (h : pd a b ≤ pd a' b') : dd a b ≤ dd a' b' := by
  have h1 := pd_lt_one ha' hb'
  have h2 := pd_nonneg a b
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma pd_le_of_dd {a b a' b' : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ha' : ‖a'‖ < 1) (hb' : ‖b'‖ < 1) (h : dd a b ≤ dd a' b') :
    pd a b ≤ pd a' b' := by
  have h1 := pd_lt_one ha' hb'
  have h2 := pd_lt_one ha hb
  have h3 := Real.exp_le_exp.2 h
  rw [exp_dd ha hb, exp_dd ha' hb', div_le_div_iff₀ (by linarith) (by linarith)] at h3
  nlinarith

/-- Schwarz–Pick -/
lemma dd_map {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : dd (F a) (F b) ≤ dd a b :=
  dd_le_dd ha hb (pd_le hF hm (mem_ball1.2 ha) (mem_ball1.2 hb))

lemma mob_neg_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖mob (-a) b‖ < 1 := norm_mob_lt (by simpa using ha) hb

lemma dd_mob {a b : ℂ} : dd a b = dd 0 (mob (-a) b) := by rw [dd, dd, pd_zero, pd_eq]

lemma dd_tri {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) : dd a c ≤ dd a b + dd b c := by
  have hna : ‖-a‖ < 1 := by simpa using ha
  have h1 := Pick.E_tri (mob_neg_lt ha hc) (mob_neg_lt ha hb)
  rw [pd_eq_φ] at h1
  have h2 := pd_le (differentiableOn_mob hna) (mapsTo_mob hna) (mem_ball1.2 hb) (mem_ball1.2 hc)
  have h3 := pd_lt_one hb hc
  have h4 := pd_nonneg (mob (-a) b) (mob (-a) c)
  have h5 : Pick.E (mob (-a) c) ≤ Pick.E (mob (-a) b) * ((1 + pd b c) / (1 - pd b c)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Pick.E_pos (mob_neg_lt ha hb)).le)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [← exp_dd_zero (mob_neg_lt ha hc), ← exp_dd_zero (mob_neg_lt ha hb), ← dd_mob, ← dd_mob, ← exp_dd hb hc, ← Real.exp_add,
    Real.exp_le_exp] at h5
  exact h5

/-- invariance under automorphisms -/
lemma dd_mob_mob {a x y : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : dd (mob a x) (mob a y) = dd x y := by
  have hna : ‖-a‖ < 1 := by simpa using ha
  refine le_antisymm (dd_map (differentiableOn_mob ha) (mapsTo_mob ha) hx hy) ?_
  have := dd_map (differentiableOn_mob hna) (mapsTo_mob hna) (norm_mob_lt ha hx) (norm_mob_lt ha hy)
  have e : ∀ z : ℂ, ‖z‖ < 1 → mob (-a) (mob a z) = z := fun z hz => by
    have := mob_neg_mob (a := -a) (z := z) hna hz; rwa [neg_neg] at this
  rwa [e x hx, e y hy] at this

lemma dd_eq_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : dd a b ≤ 0) : a = b := by
  have h1 := pd_le_of_dd ha hb ha ha (by rwa [dd_self])
  have h2 : pd a a = 0 := by simp [pd]
  have h3 : pd a b = 0 := le_antisymm (h2 ▸ h1) (pd_nonneg _ _)
  rw [pd, div_eq_zero_iff] at h3
  rcases h3 with h3 | h3
  · exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · have := Pick.den_ne ha hb
    exact absurd (norm_eq_zero.1 h3) this

/-- points of a radius -/
lemma dd_real {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) : dd 0 (t : ℂ) = dd 0 (s : ℂ) + dd (s : ℂ) (t : ℂ) := by
  have hs1 : s < 1 := by linarith
  have nt : ‖(t : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact ht
  have ns : ‖(s : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hs]; exact hs1
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hst1 : 0 < 1 - s * t := by nlinarith
  have hst2 : 1 - s * t ≠ 0 := hst1.ne'
  have hp : pd (s : ℂ) (t : ℂ) = (t - s) / (1 - s * t) := by
    rw [pd, conj_ofReal, norm_sub_rev]
    norm_cast
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hst1.le]
  apply Real.exp_injective
  rw [Real.exp_add, exp_dd_zero nt, exp_dd_zero ns, exp_dd ns nt, hp, Pick.E, Pick.E, norm_real, norm_real,
    Real.norm_of_nonneg hs, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
  have h1 : 1 - t ≠ 0 := by linarith
  have h2 : 1 - s ≠ 0 := by linarith
  have h3 : 1 - (t - s) / (1 - s * t) ≠ 0 := by
    have : 1 - (t - s) / (1 - s * t) = (1 - t) * (1 + s) / (1 - s * t) := by rw [eq_div_iff hst2, sub_mul, div_mul_cancel₀ _ hst2]; ring
    rw [this]; have : 0 < (1 - t) * (1 + s) := mul_pos (by linarith) (by linarith)
    positivity
  have h4 : (1 + (t - s) / (1 - s * t)) / (1 - (t - s) / (1 - s * t)) = (1 + t) * (1 - s) / ((1 - t) * (1 + s)) := by
    have e1 : 1 + (t - s) / (1 - s * t) = (1 + t) * (1 - s) / (1 - s * t) := by rw [eq_div_iff hst2, add_mul, div_mul_cancel₀ _ hst2]; ring
    have e2 : 1 - (t - s) / (1 - s * t) = (1 - t) * (1 + s) / (1 - s * t) := by rw [eq_div_iff hst2, sub_mul, div_mul_cancel₀ _ hst2]; ring
    rw [e1, e2, div_div_div_cancel_right₀ hst1.ne']
  have h5 : 1 + s ≠ 0 := by linarith
  rw [h4]; field_simp

lemma pd_continuousOn : ContinuousOn (fun x : ℂ × ℂ => pd x.1 x.2) (ball 0 1 ×ˢ ball 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => norm_ne_zero_iff.2 (Pick.den_ne (mem_ball1.1 hx.1) (mem_ball1.1 hx.2))

lemma dd_continuousOn : ContinuousOn (fun x : ℂ × ℂ => dd x.1 x.2) (ball 0 1 ×ˢ ball 0 1) := by
  have h : ∀ x ∈ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 : Set (ℂ × ℂ)), 1 - pd x.1 x.2 ≠ 0 := fun x hx => by
    have := pd_lt_one (mem_ball1.1 hx.1) (mem_ball1.1 hx.2); linarith
  refine ContinuousOn.log ((continuousOn_const.add pd_continuousOn).div (continuousOn_const.sub pd_continuousOn) h) fun x hx => ?_
  have := ee_pos (mem_ball1.1 hx.1) (mem_ball1.1 hx.2); linarith

/-- a bounded hyperbolic distance keeps away from the circle -/
lemma norm_le_of_dd {R S : ℝ} (hR : R < 1) : ∃ R' < 1, ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ < 1 → dd u v ≤ S → ‖v‖ ≤ R' := by
  set M := (1 + max R 0) / (1 - max R 0) * Real.exp (max S 0) with hM
  have hR0 : max R 0 < 1 := max_lt hR one_pos
  have hR1 : 0 ≤ max R 0 := le_max_right _ _
  have hM0 : 0 < M := mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)
  refine ⟨1 - 1 / (M + 1), by have : 0 < 1 / (M + 1) := by positivity
                              linarith, fun u v hu hv h => ?_⟩
  have hu1 : ‖u‖ < 1 := by linarith
  have h1 := dd_tri (a := 0) (by simp) hu1 hv
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_add, exp_dd_zero hv, exp_dd_zero hu1] at h2
  have h3 : Pick.E u ≤ (1 + max R 0) / (1 - max R 0) := by
    rw [Pick.E, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [le_max_left R 0, norm_nonneg u]
  have h4 : Pick.E v ≤ M := h2.trans (mul_le_mul h3 (Real.exp_le_exp.2 (h.trans (le_max_left _ _))) (Real.exp_pos _).le
    (div_nonneg (by linarith) (by linarith)))
  rw [Pick.E, div_le_iff₀ (by linarith)] at h4
  rw [le_sub_comm, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg v]

variable {X : Set ℂ} {P : ℂ → ℂ}
/-- Two universal coverings of the same domain differ by an isometry. -/
lemma transfer {P Q : ℂ → ℂ} (hP : Univ X P) (hQ : Univ X Q) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : Q b = P a) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 1) ∧ MapsTo T (ball 0 1) (ball 0 1) ∧ (∀ z : ℂ, ‖z‖ < 1 → Q (T z) = P z) ∧ T a = b ∧
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dd (T x) (T y) = dd x y := by
  obtain ⟨T, h1, h2, h3, h4⟩ := hQ.lift P hP.diff hP.maps a (mem_ball1.2 ha) b (mem_ball1.2 hb) hab
  obtain ⟨S, k1, k2, k3, k4⟩ := hP.lift Q hQ.diff hQ.maps b (mem_ball1.2 hb) a (mem_ball1.2 ha) hab.symm
  have hid : EqOn (fun z => S (T z)) (fun z => z) (ball 0 1) :=
    hP.lift_unique (F := fun z => S (T z)) (G := fun z => z) (k1.comp h1 h2) differentiableOn_id (fun z hz => k2 (h2 hz))
      (fun z hz => by rw [k3 _ (h2 hz), h3 z hz]) (mem_ball1.2 ha) (by simp only [h4, k4])
  refine ⟨T, h1, h2, fun z hz => h3 z (mem_ball1.2 hz), h4, fun x y hx hy => le_antisymm (dd_map h1 h2 hx hy) ?_⟩
  have := dd_map k1 k2 (mem_ball1.1 (h2 (mem_ball1.2 hx))) (mem_ball1.1 (h2 (mem_ball1.2 hy)))
  rwa [show S (T x) = x from hid (mem_ball1.2 hx), show S (T y) = y from hid (mem_ball1.2 hy)] at this

lemma univ_aut (h : Univ X P) {T S : ℂ → ℂ} (hT : DifferentiableOn ℂ T (ball 0 1)) (hTm : MapsTo T (ball 0 1) (ball 0 1))
    (hS : DifferentiableOn ℂ S (ball 0 1)) (hSm : MapsTo S (ball 0 1) (ball 0 1)) (hST : ∀ z : ℂ, ‖z‖ < 1 → S (T z) = z)
    (hTS : ∀ z : ℂ, ‖z‖ < 1 → T (S z) = z) : Univ X fun z => P (T z) := by
  have hdT : ∀ z ∈ ball (0 : ℂ) 1, deriv T z ≠ 0 := fun z hz h0 => by
    have h1 : HasDerivAt T (deriv T z) z := (hT.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt S (deriv S (T z)) (T z) := (hS.differentiableAt (isOpen_ball.mem_nhds (hTm hz))).hasDerivAt
    have h3 := h2.comp z h1
    have h4 : S ∘ T =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hST y (mem_ball1.1 hy)
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id z)
    rw [h0, mul_zero] at h5; exact zero_ne_one h5
  refine ⟨h.diff.comp hT hTm, h.maps.comp hTm, fun z hz => ?_, fun f hf hfm a ha b hb hab => ?_⟩
  · have h1 : HasDerivAt T (deriv T z) z := (hT.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt P (deriv P (T z)) (T z) := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hTm hz))).hasDerivAt
    have h3 := h2.comp z h1
    rw [Function.comp_def] at h3
    rw [h3.deriv]; exact mul_ne_zero (h.deriv_ne _ (hTm hz)) (hdT z hz)
  · obtain ⟨F, h1, h2, h3, h4⟩ := h.lift f hf hfm a ha (T b) (hTm hb) hab
    exact ⟨fun z => S (F z), hS.comp h1 h2, hSm.comp h2, fun z hz => by rw [hTS _ (mem_ball1.1 (h2 hz)), h3 z hz], by
      simp only [h4, hST b (mem_ball1.1 hb)]⟩

lemma mob_mob_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by
  have := mob_neg_mob (a := -a) (z := z) (by simpa using ha) hz; rwa [neg_neg] at this

lemma univ_mob (h : Univ X P) {a : ℂ} (ha : ‖a‖ < 1) : Univ X fun z => P (mob a z) := by
  have hna : ‖-a‖ < 1 := by simpa using ha
  exact univ_aut h (differentiableOn_mob ha) (mapsTo_mob ha) (differentiableOn_mob hna) (mapsTo_mob hna)
    (fun z hz => mob_mob_neg ha hz) fun z hz => mob_neg_mob ha hz

/-- `x` and `y` are joined by a path of length at most `S`; `P` is a universal covering. -/
def Near (P : ℂ → ℂ) (S : ℝ) (x y : ℂ) : Prop := ∃ u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ P u = x ∧ P v = y ∧ dd u v ≤ S

lemma Near.symm {P : ℂ → ℂ} {S : ℝ} {x y : ℂ} (h : Near P S x y) : Near P S y x := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨v, u, h2, h1, h4, h3, by rwa [dd_comm]⟩

lemma Near.at {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {S : ℝ} {u : ℂ} (hu : ‖u‖ < 1) {y : ℂ} (h : Near P S (P u) y) :
    ∃ v : ℂ, ‖v‖ < 1 ∧ P v = y ∧ dd u v ≤ S := by
  obtain ⟨u', v', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP h1 hu h3.symm
  exact ⟨γ v', mem_ball1.1 (k2 (mem_ball1.2 h2)), by rw [k3 _ h2, h4], by rw [← k4, k5 _ _ h1 h2]; exact h5⟩

lemma Near.trans {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {S S' : ℝ} {x y z : ℂ} (h : Near P S x y) (h' : Near P S' y z) :
    Near P (S + S') x z := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  rw [← h4] at h'
  obtain ⟨w, k1, k2, k3⟩ := h'.at hP h2
  exact ⟨u, w, h1, k1, h3, k2, (dd_tri h1 h2 k1).trans (by linarith)⟩

lemma Near.mono {P : ℂ → ℂ} {S S' : ℝ} {x y : ℂ} (h : Near P S x y) (hS : S ≤ S') : Near P S' x y := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨u, v, h1, h2, h3, h4, h5.trans hS⟩

/-- The open ball of radius `s` about `p` in the metric of which `P` is the universal covering. -/
def Bl (P : ℂ → ℂ) (p : ℂ) (s : ℝ) : Set ℂ := {z | ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ P a = p ∧ P b = z ∧ dd a b < s}

/-- the disk of hyperbolic radius `s` about `a` is connected -/
lemma dd_ball {a : ℂ} (ha : ‖a‖ < 1) {s : ℝ} (hs : 0 < s) : IsConnected {b : ℂ | ‖b‖ < 1 ∧ dd a b < s} := by
  have h0 : IsConnected (mob a '' {b : ℂ | ‖b‖ < 1 ∧ dd 0 b < s}) := by
    refine IsConnected.image ⟨⟨0, show _ ∧ _ from ⟨by simp, by rwa [dd_self]⟩⟩, ?_⟩ _ ((differentiableOn_mob ha).continuousOn.mono fun b hb => mem_ball1.2 hb.1)
    refine Convex.isPreconnected ?_
    have : {b : ℂ | ‖b‖ < 1 ∧ dd 0 b < s} = {b : ℂ | ‖b‖ < 1 ∧ ‖b‖ < (Real.exp s - 1) / (Real.exp s + 1)} := by
      ext b; refine and_congr_right fun hb => ?_
      have := Real.exp_pos s
      rw [← Real.exp_lt_exp, exp_dd_zero hb, Pick.E, div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
      constructor <;> intro h <;> nlinarith
    rw [this]
    have h2 : {b : ℂ | ‖b‖ < 1 ∧ ‖b‖ < (Real.exp s - 1) / (Real.exp s + 1)} = ball 0 1 ∩ ball 0 ((Real.exp s - 1) / (Real.exp s + 1)) := by
      ext b; simp
    rw [h2]; exact (convex_ball _ _).inter (convex_ball _ _)
  convert h0 using 1
  ext b; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mob (-a) b, ⟨mob_neg_lt ha h1, by rwa [← dd_mob]⟩, mob_neg_mob ha h1⟩
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    refine ⟨norm_mob_lt ha h1, ?_⟩
    have := dd_mob_mob ha (x := 0) (y := c) (by simp) h1
    rw [mob_zero] at this; rwa [this]

lemma Bl_eq {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {a : ℂ} (ha : ‖a‖ < 1) (s : ℝ) : Bl P (P a) s = P '' {b : ℂ | ‖b‖ < 1 ∧ dd a b < s} := by
  ext z; constructor
  · rintro ⟨a', b, h1, h2, h3, h4, h5⟩
    obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP h1 ha h3.symm
    exact ⟨γ b, ⟨mem_ball1.1 (k2 (mem_ball1.2 h2)), by rw [← k4, k5 _ _ h1 h2]; exact h5⟩, by rw [k3 _ h2, h4]⟩
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    exact ⟨a, b, ha, h1, rfl, rfl, h2⟩

lemma Bl_conn {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {a : ℂ} (ha : ‖a‖ < 1) {s : ℝ} (hs : 0 < s) : IsConnected (Bl P (P a) s) := by
  rw [Bl_eq hP ha]
  exact (dd_ball ha hs).image _ (hP.diff.continuousOn.mono fun b hb => mem_ball1.2 hb.1)

lemma lam_unit' {l l' d e : ℝ} (h1 : l * (d * (e * (1 / 4))) ≤ 2) (h2 : l' * d = 2 / e) (hd : 0 < d) (he : 0 < e) : l ≤ 4 * l' := by
  rw [eq_div_iff he.ne'] at h2
  refine le_of_mul_le_mul_right ?_ (mul_pos hd he)
  calc _ = 4 * (l * (d * (e * (1 / 4)))) := by ring
    _ ≤ 4 * 2 := by gcongr
    _ = _ := by rw [← h2]; ring

/-- the density increases at most by a constant factor (`coth (1/2)` in the paper, here `4`) from `Y` to a set that contains the unit ball
of `Y` -/
lemma lam_unit {Y Ω : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) (hY : IsOpen Y) {u : ℂ} (hu : ‖u‖ < 1) (hsub : Bl P (P u) 1 ⊆ Ω) :
    lam Ω (P u) ≤ 4 * lam Y (P u) := by
  -- the unit ball has radius `tanh (1/2) ≥ 1/4`
  have hq : ∀ z : ℂ, ‖z‖ < 1 → ‖mob u (1 / 4 * z)‖ < 1 ∧ P (mob u (1 / 4 * z)) ∈ Ω := fun z hz => by
    have h1 : ‖1 / 4 * z‖ < 1 / 4 := by rw [norm_mul]; norm_num; linarith
    have h2 := norm_mob_lt hu (h1.trans (by norm_num))
    refine ⟨h2, hsub ⟨u, _, hu, h2, rfl, rfl, ?_⟩⟩
    have h3 := dd_mob_mob hu (x := 0) (y := 1 / 4 * z) (by simp) (by linarith)
    rw [mob_zero] at h3
    rw [h3, ← Real.exp_lt_exp, exp_dd_zero (by linarith)]
    have := Real.exp_one_gt_d9
    refine lt_trans ?_ this
    rw [Pick.E, div_lt_iff₀ (by linarith)]; linarith
  have hd : HasDerivAt (fun z : ℂ => P (mob u (1 / 4 * z))) (deriv P u * (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 / 4))) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => 1 / 4 * z) (1 / 4) 0 := by
      have := (hasDerivAt_id' (0 : ℂ)).const_mul (1 / 4 : ℂ); rwa [mul_one] at this
    have h0 : (1 / 4 : ℂ) * 0 = 0 := mul_zero _
    have h2 : HasDerivAt (fun z : ℂ => mob u (1 / 4 * z)) (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 / 4)) 0 :=
      HasDerivAt.comp_of_eq (h₂ := mob u) (h := fun z : ℂ => 1 / 4 * z) 0 (hasDerivAt_mob u) h1 h0.symm
    have h3 : HasDerivAt P (deriv P u) u := (hP.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hu))).hasDerivAt
    exact HasDerivAt.comp_of_eq (h₂ := P) (h := fun z : ℂ => mob u (1 / 4 * z)) 0 h3 h2 (by simp only [h0, mob_zero])
  have hm : MapsTo (fun z : ℂ => 1 / 4 * z) (ball 0 1) (ball 0 1) := fun z hz => by
    rw [mem_ball1] at hz ⊢; rw [norm_mul]; norm_num; linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => P (mob u (1 / 4 * z))) (ball 0 1) :=
    hP.diff.comp (g := P) (f := fun z : ℂ => mob u (1 / 4 * z)) ((differentiableOn_mob hu).comp (g := mob u) (f := fun z : ℂ => 1 / 4 * z)
      (by fun_prop) hm) fun z hz => mem_ball1.2 (hq z (mem_ball1.1 hz)).1
  have h1 := lam_mul_le hdiff (X := Ω) (fun z hz => (hq z (mem_ball1.1 hz)).2) (t := 0) (by simp)
  have h2 := hP.lam_mul hY (mem_ball1.2 hu)
  rw [hd.deriv] at h1
  have hp := Pick.pos hu
  have hn : ‖deriv P u * (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 / 4))‖ = ‖deriv P u‖ * ((1 - ‖u‖ ^ 2) * (1 / 4)) := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hp.le]; norm_num
  rw [hn, mul_zero, mob_zero, norm_zero] at h1
  exact lam_unit' (h1.trans (by norm_num)) h2 (norm_pos_iff.2 (hP.deriv_ne u (mem_ball1.2 hu))) hp

/-- Exact path lift using the actual universal covering. -/
lemma _root_.GeneralMultibrot.UnboundedCuspTheory.Univ.path_lift (h : Univ X P) (hX : IsOpen X) {γ : I → ℂ}
    (hγ : Continuous γ) (hγX : ∀ t, γ t ∈ X) {a : ℂ}
    (ha : ‖a‖ < 1) (haγ : P a = γ 0) :
    ∃ δ : I → ℂ, Continuous δ ∧ (∀ t, ‖δ t‖ < 1) ∧ (∀ t, P (δ t) = γ t) ∧ δ 0 = a := by
  letI : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  letI : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let G : C(I,X) := ⟨fun t=>⟨γ t,hγX t⟩,hγ.subtype_mk _⟩
  obtain ⟨F,⟨hF0,hF⟩,_⟩ := (h.toDCov.isCov isOpen_ball hX).existsUnique_continuousMap_lifts G
    (0:I) ⟨a,mem_ball1.mpr ha⟩ (Subtype.ext haγ)
  refine ⟨fun t=>(F t:ℂ),continuous_subtype_val.comp F.continuous,fun t=>mem_ball1.mp (F t).2,?_,congrArg Subtype.val hF0⟩
  intro t
  exact congrArg Subtype.val (congrFun hF t)

/-- Actual logarithmic branch on the universal disk over an omitted point. -/
lemma exists_logP (hP : Univ X P) {w : ℂ} (hw : w ∉ X) : ∃ Φ : ℂ → ℂ,
    (∀ z : ℂ, ‖z‖ < 1 → HasDerivAt Φ (deriv P z / (P z - w)) z) ∧ ∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) = P z - w := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, P z - w ≠ 0 := fun z hz h => hw (sub_eq_zero.1 h ▸ hP.maps hz)
  letI : ContractibleSpace (ball (0:ℂ) 1) := (convex_ball _ _).contractibleSpace ⟨0,mem_ball_self one_pos⟩
  obtain ⟨l,hld,hle⟩ := GeneralMultibrot.BoundedLocalBranches.holomorphic_log isOpen_ball
    (inferInstance : SimplyConnectedSpace (ball (0:ℂ) 1)) (hP.diff.sub_const w) hne
  refine ⟨l,fun z hz=>?_,fun z hz=>hle _ (mem_ball1.mpr hz)⟩
  have hn := isOpen_ball.mem_nhds (mem_ball1.mpr hz)
  have he0 := (hasDerivAt_exp (l z)).comp z ((hld.differentiableAt hn).hasDerivAt)
  have he:HasDerivAt (fun x=>P x-w) (exp (l z)*deriv l z) z:=he0.congr_of_eventuallyEq (by filter_upwards [hn] with x hx using (hle x hx).symm)
  have he' := he.unique (((hP.diff.differentiableAt hn).hasDerivAt).sub_const w)
  have hl := (hld.differentiableAt hn).hasDerivAt
  rw [hle _ (mem_ball1.mpr hz)] at he'
  exact hl.congr_deriv (by rw [eq_div_iff (hne _ (mem_ball1.mpr hz))];linear_combination he')

end GeneralMultibrot.UnboundedDiskMetric
