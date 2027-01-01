/- Exact degree-neutral half-plane strand and link geometry, adapted
from Kurik MLC/Shorten.lean, Apache-2.0. Links now use independent
horizontal and positive height coordinates (not a binary scaling). -/
module
public import GeneralMultibrot.UnboundedShortenPacking
public import GeneralMultibrot.UnboundedCenterInjectivityMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedCenterInjectivityMetric
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

lemma ray_lt {e : ℂ} (he : ‖e‖ = 1) (s : ℝ) : ‖(Real.tanh (s / 2) : ℂ) * e‖ < 1 := by
  rw [norm_mul, he, mul_one, norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- the point at signed distance `s` from `x` in the direction `e` -/
noncomputable def gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) (s : ℝ) : ℍ := ⟨cay x (Real.tanh (s / 2) * e), cay_im x (ray_lt he s)⟩

lemma ycay_gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) (s : ℝ) : ycay x (gray x he s) = Real.tanh (s / 2) * e := ycay_cay x (ray_lt he s)

lemma continuous_gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) : Continuous (gray x he) := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have h1 : Continuous fun s : ℝ => (Real.tanh (s / 2) : ℂ) * e :=
    (continuous_ofReal.comp (continuous_tanh.comp (continuous_id.div_const 2))).mul continuous_const
  have hne : ∀ s : ℝ, 1 - (Real.tanh (s / 2) : ℂ) * e ≠ 0 := fun s => one_sub_ne (ray_lt he s)
  generalize hq : (fun s : ℝ => (Real.tanh (s / 2) : ℂ) * e) = q at h1
  have hq' : ∀ s, (Real.tanh (s / 2) : ℂ) * e = q s := fun s => congrFun hq s
  have e1 : (UpperHalfPlane.coe ∘ gray x he) = fun s => ((x : ℂ) - conj (x : ℂ) * q s) / (1 - q s) := by
    funext s; rw [← hq' s]; rfl
  rw [e1]
  exact (continuous_const.sub (continuous_const.mul h1)).div (continuous_const.sub h1) fun s => by rw [← hq' s]; exact hne s

lemma tanh_sub_aux (a b : ℝ) : |Real.tanh a - Real.tanh b| / √((1 - Real.tanh a ^ 2) * (1 - Real.tanh b ^ 2)) = Real.sinh |a - b| := by
  have p1 := Real.cosh_pos a; have p2 := Real.cosh_pos b
  have e1 : ∀ t, 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := fun t => by
    have := Real.cosh_sq t
    have h0 := Real.cosh_pos t
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have e2 : Real.tanh a - Real.tanh b = Real.sinh (a - b) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]; field_simp
  have e3 : √((1 - Real.tanh a ^ 2) * (1 - Real.tanh b ^ 2)) = 1 / (Real.cosh a * Real.cosh b) := by
    rw [e1, e1, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; field_simp
  rw [e3, e2, abs_div, abs_of_pos (mul_pos p1 p2), div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (mul_pos p1 p2).ne',
    Real.abs_sinh]

lemma dist_gray (x : ℍ) {e : ℂ} (he : ‖e‖ = 1) (s t : ℝ) : dist (gray x he s) (gray x he t) ≤ |s - t| := by
  have h1 := sinh_dist_chart x (gray x he s) (gray x he t)
  have hn : ∀ r : ℝ, ‖(r : ℂ) * e‖ = |r| := fun r => by rw [norm_mul, he, mul_one, norm_real, Real.norm_eq_abs]
  rw [ycay_gray, ycay_gray, ← sub_mul, ← ofReal_sub, hn, hn, hn, sq_abs, sq_abs, tanh_sub_aux] at h1
  have h2 := Real.sinh_le_sinh.1 h1
  have e4 : |s / 2 - t / 2| = |s - t| / 2 := by
    rw [← sub_div, abs_div, abs_two]
  linarith

/-- A geodesic path. -/
lemma exists_geodesic (x y : ℍ) : ∃ γ : Path x y, eVariationOn γ univ ≤ ENNReal.ofReal (dist x y) ∧
    ∀ t, dist x (γ t) + dist (γ t) y ≤ dist x y := by
  obtain ⟨d, hd⟩ : ∃ d, d = dist x y := ⟨_, rfl⟩
  rw [← hd]
  by_cases hd0 : d = 0
  · have hxy : x = y := dist_eq_zero.1 (hd.symm.trans hd0)
    subst hxy
    refine ⟨Path.refl x, var_le_of_lip fun a b => by simp [hd0], fun t => by simp [hd0]⟩
  have hdp : 0 < d := lt_of_le_of_ne (hd ▸ dist_nonneg) (Ne.symm hd0)
  have hT := tanh_pos (x := d / 2) (by positivity)
  have hen : ‖ycay x y / (Real.tanh (d / 2) : ℂ)‖ = 1 := by
    rw [norm_div, norm_ycay, norm_real, Real.norm_of_nonneg hT.le, dist_comm, ← hd, div_self hT.ne']
  have hc0 : gray x hen 0 = x := ycay_inj x (by rw [ycay_gray, ycay_self]; simp)
  have hc1 : gray x hen d = y := ycay_inj x (by
    rw [ycay_gray]; exact mul_div_cancel₀ _ (by exact_mod_cast hT.ne'))
  have hcd : ∀ s t : ℝ, dist (gray x hen (s * d)) (gray x hen (t * d)) ≤ d * |s - t| := fun s t => by
    refine (dist_gray x hen _ _).trans (le_of_eq ?_)
    rw [← sub_mul, abs_mul, abs_of_pos hdp, mul_comm]
  have hcont : Continuous fun t : unitInterval => gray x hen (t * d) :=
    (continuous_gray x hen).comp (continuous_subtype_val.mul continuous_const)
  refine ⟨⟨⟨_, hcont⟩, (congrArg (gray x hen) (by simp)).trans hc0, (congrArg (gray x hen) (by simp)).trans hc1⟩, var_le_of_lip fun a b => hcd a b, fun t => ?_⟩
  change dist x (gray x hen (t * d)) + dist (gray x hen (t * d)) y ≤ d
  have h1 := hcd 0 t; have h2 := hcd t 1
  rw [zero_mul, hc0] at h1; rw [one_mul, hc1] at h2
  rw [zero_sub, abs_neg, abs_of_nonneg t.2.1] at h1
  rw [abs_sub_comm, abs_of_nonneg (by linarith [t.2.2])] at h2
  linarith

/-! ## Vertical and horizontal paths -/

/-- the point `x + i y` -/
noncomputable def pt (x y : ℝ) : ℍ := if h : 0 < y then ⟨⟨x, y⟩, h⟩ else UpperHalfPlane.I

lemma pt_coe {x y : ℝ} (h : 0 < y) : (pt x y : ℂ) = ⟨x, y⟩ := by rw [pt, dite_eq_left h]
lemma pt_im {x y : ℝ} (h : 0 < y) : (pt x y).im = y := by rw [← UpperHalfPlane.coe_im, pt_coe h]
lemma pt_re {x y : ℝ} (h : 0 < y) : (pt x y).re = x := by rw [← UpperHalfPlane.coe_re, pt_coe h]

lemma pt_continuous {f g : unitInterval → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, 0 < g t) :
    Continuous fun t => pt (f t) (g t) := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have : (UpperHalfPlane.coe ∘ fun t => pt (f t) (g t)) = fun t => (f t : ℂ) + g t * Complex.I := by
    funext t; simp only [Function.comp_apply]; rw [pt_coe (h t)]; apply Complex.ext <;> simp
  rw [this]; fun_prop

lemma exists_vertical (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ γ : Path (pt x a) (pt x b),
    eVariationOn γ univ ≤ ENNReal.ofReal |Real.log a - Real.log b| ∧ ∀ t, (γ t).re = x ∧ min a b ≤ (γ t).im ∧ (γ t).im ≤ max a b := by
  set g : unitInterval → ℝ := fun t => Real.exp ((1 - t) * Real.log a + t * Real.log b) with hg
  have hg0 : ∀ t, 0 < g t := fun t => Real.exp_pos _
  refine ⟨⟨⟨fun t => pt x (g t), pt_continuous continuous_const (by fun_prop) hg0⟩, ?_, ?_⟩, var_le_of_lip fun s t => ?_, fun t => ?_⟩
  · simp [hg, Real.exp_log ha]
  · simp [hg, Real.exp_log hb]
  · change dist (pt x (g s)) (pt x (g t)) ≤ _
    rw [UpperHalfPlane.dist_of_re_eq (by rw [pt_re (hg0 _), pt_re (hg0 _)]), pt_im (hg0 _), pt_im (hg0 _), hg]
    simp only [Real.log_exp]
    rw [Real.dist_eq, ← abs_mul]
    apply le_of_eq; rw [← abs_neg]; congr 1; ring
  · change (pt x (g t)).re = x ∧ min a b ≤ (pt x (g t)).im ∧ (pt x (g t)).im ≤ max a b
    rw [pt_re (hg0 _), pt_im (hg0 _)]
    have h0 := t.2.1; have h1 := t.2.2
    have hm : 0 < min a b := lt_min ha hb
    refine ⟨rfl, ?_, ?_⟩
    · rw [← Real.log_le_iff_le_exp hm]
      have h2 := Real.log_le_log hm (min_le_left a b); have h3 := Real.log_le_log hm (min_le_right a b)
      nlinarith
    · have hM : 0 < max a b := lt_max_of_lt_left ha
      rw [hg, ← Real.le_log_iff_exp_le hM]
      have h2 := Real.log_le_log ha (le_max_left a b); have h3 := Real.log_le_log hb (le_max_right a b)
      nlinarith

lemma exists_horizontal (x x' : ℝ) {y : ℝ} (hy : 0 < y) : ∃ γ : Path (pt x y) (pt x' y),
    eVariationOn γ univ ≤ ENNReal.ofReal (|x - x'| / y) ∧ ∀ t, (γ t).im = y := by
  refine ⟨⟨⟨fun t => pt (x + t * (x' - x)) y, pt_continuous (by fun_prop) continuous_const fun _ => hy⟩, ?_, ?_⟩,
    var_le_of_lip fun s t => ?_, fun t => pt_im hy⟩
  · simp
  · simp
  · change dist (pt (x + s * (x' - x)) y) (pt (x + t * (x' - x)) y) ≤ _
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
    rw [pt_im hy, pt_im hy, Real.sqrt_mul_self hy.le, pt_coe hy, pt_coe hy, div_mul_eq_mul_div]
    gcongr
    rw [dist_eq_norm]
    have : (⟨x + s * (x' - x), y⟩ : ℂ) - ⟨x + t * (x' - x), y⟩ = (((x' - x) * (s - t) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [sub_re, ofReal_re]; ring
      · simp only [sub_im, ofReal_im]; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm x' x]
lemma var_trans {x y z : ℍ} (γ : Path x y) (γ' : Path y z) :
    eVariationOn (γ.trans γ') univ ≤ eVariationOn γ univ + eVariationOn γ' univ := by
  set m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hm
  have h1 : eVariationOn (γ.trans γ') univ = eVariationOn (γ.trans γ') (Iic m) + eVariationOn (γ.trans γ') (Ici m) := by
    rw [← eVariationOn.union _ (x := m) ⟨le_refl m, fun a ha => ha⟩ ⟨le_refl m, fun a ha => ha⟩, Iic_union_Ici]
  rw [h1]
  gcongr
  · set φ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t : ℝ)
    have h2 : EqOn (γ.trans γ') (γ ∘ φ) (Iic m) := fun t ht => by
      have ht' : (t : ℝ) ≤ 1 / 2 := ht
      rw [Path.trans_apply, dite_eq_left ht', Function.comp_apply]
      congr 1
      exact (projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩).symm
    rw [eVariationOn.congr h2]
    refine eVariationOn.comp_le_of_monotoneOn _ φ (fun a _ b _ hab => ?_) (mapsTo_univ _ _)
    exact monotone_projIcc _ (by have : (a : ℝ) ≤ b := hab
                                 linarith)
  · set φ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t - 1 : ℝ)
    have h2 : EqOn (γ.trans γ') (γ' ∘ φ) (Ici m) := fun t ht => by
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      rw [Path.trans_apply, Function.comp_apply]
      split_ifs with h3
      · have : (t : ℝ) = 1 / 2 := le_antisymm h3 ht'
        have e1 : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h3⟩⟩ : unitInterval) = 1 := by
          ext; simp [this]
        have e2 : φ t = 0 := by
          ext; simp only [φ, this]; norm_num [projIcc]
        rw [e1, e2, γ.target, γ'.source]
      · congr 1
        exact (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩).symm
    rw [eVariationOn.congr h2]
    refine eVariationOn.comp_le_of_monotoneOn _ φ (fun a _ b _ hab => ?_) (mapsTo_univ _ _)
    exact monotone_projIcc _ (by have : (a : ℝ) ≤ b := hab
                                 linarith)

lemma exists_sub {a b : ℍ} (c : Path a b) (t t' : unitInterval) : ∃ κ : Path (c t) (c t'), eVariationOn κ univ ≤ eVariationOn c univ ∧
    ∀ s, ∃ r, κ s = c r := by
  have key : ∀ t t' : unitInterval, t ≤ t' → ∃ κ : Path (c t) (c t'), eVariationOn κ univ ≤ eVariationOn c univ ∧ ∀ s, ∃ r, κ s = c r := by
    intro t t' htt
    have hm : ∀ s : unitInterval, (t : ℝ) + s * (t' - t) ∈ Icc (0 : ℝ) 1 := fun s => by
      have h1 : (t : ℝ) ≤ t' := htt
      have := t.2.1; have := t'.2.2; have := s.2.1; have := s.2.2
      constructor <;> nlinarith
    set φ : unitInterval → unitInterval := fun s => ⟨t + s * (t' - t), hm s⟩ with hφ
    have hφc : Continuous φ := by fun_prop
    have hφm : Monotone φ := fun a b hab => by
      have h1 : (t : ℝ) ≤ t' := htt
      have h2 : (a : ℝ) ≤ b := hab
      change (t : ℝ) + a * (t' - t) ≤ t + b * (t' - t)
      nlinarith
    refine ⟨⟨⟨c ∘ φ, c.continuous.comp hφc⟩, ?_, ?_⟩, ?_, fun s => ⟨φ s, rfl⟩⟩
    · simp [hφ]
    · simp [hφ]
    · exact eVariationOn.comp_le_of_monotoneOn c φ (hφm.monotoneOn _) (mapsTo_univ _ _)
  rcases le_total t t' with h | h
  · exact key t t' h
  · obtain ⟨κ, h1, h2⟩ := key t' t h
    refine ⟨κ.symm, le_trans (le_of_eq ?_) h1, fun s => h2 _⟩
    have : eVariationOn (κ ∘ unitInterval.symm) univ = eVariationOn κ (unitInterval.symm '' univ) :=
      eVariationOn.comp_eq_of_antitoneOn κ unitInterval.symm (fun a _ b _ hab => unitInterval.symm_le_symm.2 hab)
    rw [image_univ_of_surjective (fun s => ⟨unitInterval.symm s, unitInterval.symm_symm s⟩)] at this
    exact this

/-- a path between two points within distance `1` of a path of length `ℓ` -/
lemma near_path {a b : ℍ} (c : Path a b) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hv : eVariationOn c univ ≤ ENNReal.ofReal ℓ) {z z' : ℍ} {t t' : unitInterval}
    (hz : dist z (c t) < 1) (hz' : dist z' (c t') < 1) : ∃ κ : Path z z', eVariationOn κ univ ≤ ENNReal.ofReal (ℓ + 2) ∧
      ∀ s, ∃ r, dist (κ s) (c r) < 1 := by
  obtain ⟨κ₁, h1, h1'⟩ := exists_geodesic z (c t)
  obtain ⟨κ₂, h2, h2'⟩ := exists_sub c t t'
  obtain ⟨κ₃, h3, h3'⟩ := exists_geodesic (c t') z'
  refine ⟨(κ₁.trans κ₂).trans κ₃, ?_, fun s => ?_⟩
  · refine (var_trans _ _).trans ?_
    have e : ENNReal.ofReal (ℓ + 2) = ENNReal.ofReal 1 + ENNReal.ofReal ℓ + ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) hℓ, ← ENNReal.ofReal_add (by linarith) (by norm_num)]; congr 1; ring
    rw [e]
    refine add_le_add ((var_trans _ _).trans (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal hz.le)) (h2.trans hv)))
      (h3.trans (ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact hz'.le)))
  · have : ((κ₁.trans κ₂).trans κ₃) s ∈ range ((κ₁.trans κ₂).trans κ₃) := ⟨s, rfl⟩
    rw [Path.trans_range, Path.trans_range] at this
    rcases this with (⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, hr⟩ <;> rw [← hr]
    · exact ⟨t, by linarith [h1' r, dist_nonneg (x := z) (y := κ₁ r)]⟩
    · obtain ⟨r', hr'⟩ := h2' r; exact ⟨r', by rw [hr']; simp⟩
    · refine ⟨t', ?_⟩
      have := h3' r; rw [dist_comm (c t') z', dist_comm (c t') (κ₃ r)] at this
      linarith [dist_nonneg (x := κ₃ r) (y := z')]


lemma exists_link (φ φ' : ℝ) {s s' y : ℝ} (hs : 0 < s) (hs' : 0 < s') (hy₀ : s ≤ y) (hy : s' ≤ y) : ∃ κ : Path (pt φ s) (pt φ' s'),
    eVariationOn κ univ ≤ ENNReal.ofReal ((Real.log y - Real.log s) + |φ - φ'| / y + (Real.log y - Real.log s')) ∧ ∀ t, (κ t).im ≤ y := by
  have hy0 : 0 < y := by linarith
  obtain ⟨κ₁, h1, h1'⟩ := exists_vertical φ hs hy0
  obtain ⟨κ₂, h2, h2'⟩ := exists_horizontal φ φ' hy0
  obtain ⟨κ₃, h3, h3'⟩ := exists_vertical φ' hy0 hs'
  have e1 := Real.log_le_log hs (show s ≤ y by linarith)
  have e2 := Real.log_le_log hs' hy
  refine ⟨(κ₁.trans κ₂).trans κ₃, ?_, fun t => ?_⟩
  · refine (var_trans _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity [sub_nonneg.2 e1]) (sub_nonneg.2 e2), ENNReal.ofReal_add (sub_nonneg.2 e1) (by positivity)]
    refine add_le_add ((var_trans _ _).trans (add_le_add (h1.trans (le_of_eq ?_)) (h2))) (h3.trans (le_of_eq ?_))
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 e1)]
    · rw [abs_of_nonneg (sub_nonneg.2 e2)]
  · have : ((κ₁.trans κ₂).trans κ₃) t ∈ range ((κ₁.trans κ₂).trans κ₃) := ⟨t, rfl⟩
    rw [Path.trans_range, Path.trans_range] at this
    rcases this with (⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, hr⟩ <;> rw [← hr]
    · exact (h1' r).2.2.trans (max_le (by linarith) le_rfl)
    · exact (h2' r).le
    · exact (h3' r).2.2.trans (max_le le_rfl hy)


end GeneralMultibrot.UnboundedShorten
