/- True hyperbolic geodesic closeness to an arbitrary admissible
path, adapted from Kurik MLC/Shorten.lean (Apache-2.0),
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedShortenGoodPiece
public import GeneralMultibrot.UnboundedShortenStrandGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real UpperHalfPlane ComplexConjugate ENNReal MatrixGroups
open GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedShorten
variable [Deg:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

abbrev o : ℍ := UpperHalfPlane.I

lemma one_sub_tanh_half (d : ℝ) : 1 - Real.tanh (d / 2) = 2 / (Real.exp d + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-(d / 2)) = (Real.exp (d / 2))⁻¹ := Real.exp_neg _
  have h2 := Real.exp_pos (d / 2)
  rw [h, h1]; field_simp; ring

lemma one_sub_norm (z : ℍ) : 1 - ‖ycay o z‖ = 2 / (Real.exp (dist o z) + 1) := by rw [norm_ycay, dist_comm, one_sub_tanh_half]

lemma one_sub_norm_le (z : ℍ) : 1 - ‖ycay o z‖ ≤ 2 * Real.exp (-dist o z) := by
  rw [one_sub_norm, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (by linarith)

lemma dist_o_le {z : ℍ} {η : ℝ} (hη : 0 < η) (h : η ≤ 1 - ‖ycay o z‖) : dist o z ≤ Real.log (2 / η) := by
  rw [one_sub_norm, le_div_iff₀ (by positivity)] at h
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hη]
  linarith [Real.exp_pos (dist o z)]

/-- the chord in the disk -/
lemma chord_eq (z w : ℍ) : ‖ycay o z - ycay o w‖ ^ 2 = (1 - ‖ycay o z‖ ^ 2) * (1 - ‖ycay o w‖ ^ 2) * Real.sinh (dist z w / 2) ^ 2 := by
  have hz := z.im_pos; have hw := w.im_pos
  have e0 : conj (o : ℂ) = -Complex.I := by simp
  have hI : (o : ℂ) = Complex.I := rfl
  have hz0 : (z : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith
  have hw0 : (w : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith
  have e1 : ∀ v : ℍ, ycay o v = ((v : ℂ) - Complex.I) / (v + Complex.I) := fun v => by rw [ycay, e0, hI, sub_neg_eq_add]
  have e2 : ycay o z - ycay o w = 2 * Complex.I * (z - w) / ((z + Complex.I) * (w + Complex.I)) := by rw [e1, e1]; field_simp; ring
  have e3 : ∀ v : ℍ, (v : ℂ) + Complex.I ≠ 0 → 1 - ‖ycay o v‖ ^ 2 = 4 * v.im / ‖(v : ℂ) + Complex.I‖ ^ 2 := fun v hv => by
    have h0 := norm_pos_iff.2 hv
    rw [e1, norm_div, div_pow, eq_div_iff (by positivity), sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im, UpperHalfPlane.coe_im]; ring
  have n1 := norm_pos_iff.2 hz0; have n2 := norm_pos_iff.2 hw0
  rw [e2, e3 z hz0, e3 w hw0, UpperHalfPlane.sinh_half_dist, dist_eq_norm, div_pow, mul_pow, Real.sq_sqrt (by positivity), norm_div, norm_mul, norm_mul,
    norm_mul, norm_I, Complex.norm_two]
  field_simp
  ring

lemma sinh_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sinh x ≤ 2 * x := by
  have h2 := tanh_le h0
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)] at h2
  have h3 : Real.cosh x ≤ 2 := by
    rw [Real.cosh_eq]
    have hxp:=Real.exp_le_exp.2 h1
    have hxn:Real.exp (-x)≤1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_one_lt_d9]
  nlinarith

/-- directions from an interior point of a geodesic to its ends are opposite -/
lemma opposite {x y : ℍ} (h : dist x o + dist o y ≤ dist x y) (hx : ycay o x ≠ 0) (hy : ycay o y ≠ 0) :
    2 ≤ ‖dir (ycay o x) - dir (ycay o y)‖ := by
  obtain ⟨X, hX⟩ : ∃ X, X = ycay o x := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ycay o y := ⟨_, rfl⟩
  have h1 := chord_eq x y
  have nX : ‖X‖ = Real.tanh (dist x o / 2) := by rw [hX, norm_ycay]
  have nZ : ‖Z‖ = Real.tanh (dist o y / 2) := by rw [hZ, norm_ycay, dist_comm]
  rw [← hX] at hx; rw [← hZ] at hy
  rw [← hX, ← hZ] at h1 ⊢
  have p1 := norm_pos_iff.2 hx; have p2 := norm_pos_iff.2 hy
  have key : ‖X‖ + ‖Z‖ ≤ ‖X - Z‖ := by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (norm_nonneg _) ?_
    rw [h1, nX, nZ]
    obtain ⟨α, hα⟩ : ∃ α, α = dist x o / 2 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = dist o y / 2 := ⟨_, rfl⟩
    rw [← hα, ← hβ]
    have hα0 : 0 ≤ α := by rw [hα]; positivity
    have hβ0 : 0 ≤ β := by rw [hβ]; positivity
    have h2 : Real.sinh (α + β) ≤ Real.sinh (dist x y / 2) := Real.sinh_le_sinh.2 (by rw [hα, hβ]; linarith)
    have h3 : 0 ≤ Real.sinh (α + β) := Real.sinh_nonneg_iff.2 (by positivity)
    have c1 := Real.cosh_pos α; have c2 := Real.cosh_pos β
    have e1 : ∀ t, 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := fun t => by
      have := Real.cosh_sq t; have h0 := Real.cosh_pos t
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
    have e2 : (Real.tanh α + Real.tanh β) ^ 2 = 1 / Real.cosh α ^ 2 * (1 / Real.cosh β ^ 2) * Real.sinh (α + β) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add]; field_simp
    rw [e1, e1, e2]; gcongr
  have hd : ∀ {U V : ℂ}, U ≠ 0 → V ≠ 0 → ‖U‖ ≤ ‖V‖ → ‖U‖ + ‖V‖ ≤ ‖U - V‖ → 2 ≤ ‖dir U - dir V‖ := by
    intro U V hU hV h1 h2
    have q1 := norm_pos_iff.2 hU
    have n1 : (‖U‖ : ℂ) ≠ 0 := by exact_mod_cast q1.ne'
    have n2 : (‖V‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hV
    have e : U - V = ‖U‖ * (dir U - dir V) - ((‖V‖ - ‖U‖ : ℝ) : ℂ) * dir V := by
      rw [dir, dir]; push_cast; field_simp; ring
    have hdV : ‖dir V‖ = 1 := by rw [dir, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hV)]
    rw [e] at h2
    have h3 := h2.trans (norm_sub_le _ _)
    rw [norm_mul, norm_mul, hdV, mul_one, norm_real, norm_real, norm_norm, Real.norm_of_nonneg (by linarith)] at h3
    exact le_of_mul_le_mul_left (by linarith) q1
  rcases le_total ‖X‖ ‖Z‖ with h2 | h2
  · exact hd hx hy h2 key
  · rw [norm_sub_rev]; exact hd hy hx h2 (by rw [norm_sub_rev]; linarith)

/-- A point of the geodesic is within distance `log (32 ℓ)` of any path of length `ℓ ≥ 1` with the same ends. -/
lemma near_geodesic {x y : ℍ} (γ : Path x y) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hv : eVariationOn γ univ ≤ ENNReal.ofReal ℓ) {m : ℍ}
    (hm : dist x m + dist m y ≤ dist x y) : ∃ t, dist m (γ t) ≤ Real.log (32 * ℓ) := by
  by_contra! hcon
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) m o
  obtain ⟨c, hc⟩ : ∃ c : unitInterval → ℍ, c = fun t => g • γ t := ⟨_, rfl⟩
  have hcd : ∀ s t, dist (c s) (c t) = dist (γ s) (γ t) := fun s t => by rw [hc]; exact dist_smul _ _ _
  have hcm : ∀ t, Real.log (32 * ℓ) < dist o (c t) := fun t => by rw [← hg, hc, dist_smul]; exact hcon t
  have hcc : Continuous c := by rw [hc]; exact (isometry_smul ℍ g).continuous.comp γ.continuous
  have hcv : eVariationOn c univ ≤ ENNReal.ofReal ℓ := by
    rw [hc]; exact (var_map (F := fun z => g • z) (fun z w => (dist_smul g z w).le) γ).trans hv
  obtain ⟨E, hE⟩ : ∃ E, E = 1 / (32 * ℓ) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hE1 : E ≤ 1 / 32 := by rw [hE]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp : ∀ t, 1 - ‖ycay o (c t)‖ ≤ 2 * E := fun t => by
    refine (one_sub_norm_le _).trans ?_
    have : Real.exp (-dist o (c t)) ≤ Real.exp (-Real.log (32 * ℓ)) := Real.exp_le_exp.2 (by linarith [hcm t])
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), ← one_div, ← hE] at this
    linarith
  have hlt : ∀ t, ‖ycay o (c t)‖ < 1 := fun t => norm_ycay_lt _ _
  have hsq : ∀ t, 0 ≤ 1 - ‖ycay o (c t)‖ ^ 2 ∧ 1 - ‖ycay o (c t)‖ ^ 2 ≤ 4 * E := fun t => by
    have := hexp t; have := hlt t; have := norm_nonneg (ycay o (c t)); constructor <;> nlinarith
  have hang := ang_of_var hcc (by linarith) hcv (h := fun t => ycay o (c t)) (A := 4 * E) (r₀ := 1 / 4) (by positivity) (by norm_num)
    (fun t => by linarith [hexp t]) fun s t hst => by
      have h0 := dist_nonneg (x := c s) (y := c t)
      refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
      rw [chord_eq]
      have h1 := sinh_le (x := dist (c s) (c t) / 2) (by positivity) (by linarith)
      have h2 : 0 ≤ Real.sinh (dist (c s) (c t) / 2) := Real.sinh_nonneg_iff.2 (by positivity)
      calc _ ≤ 4 * E * (4 * E) * dist (c s) (c t) ^ 2 := by
            have h3 : Real.sinh (dist (c s) (c t) / 2) ^ 2 ≤ dist (c s) (c t) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
            exact mul_le_mul (mul_le_mul (hsq s).2 (hsq t).2 (hsq t).1 (by positivity)) h3 (by positivity) (by positivity)
        _ = _ := by ring
  have hyc : Continuous fun t => ycay o (c t) := by
    have h1 : Continuous fun t => (c t : ℂ) := UpperHalfPlane.continuous_coe.comp hcc
    exact (h1.sub continuous_const).div (h1.sub continuous_const) fun t => conj_sub_ne (c t) o
  have hne : ∀ t, ycay o (c t) ≠ 0 := fun t => norm_pos_iff.1 (by linarith [hexp t])
  have h1 := dir_of_ang hyc hne hang 0 1
  have h2 := opposite (x := c 0) (y := c 1) (by
    have e0 : c 0 = g • x := by rw [hc]; simp
    have e1 : c 1 = g • y := by rw [hc]; simp
    rw [e0, e1, ← hg, dist_smul, dist_smul, dist_smul]; exact hm) (hne 0) (hne 1)
  have h3 : 8 * (4 * E) * ℓ = 1 := by rw [hE]; field_simp; norm_num
  linarith


end GeneralMultibrot.UnboundedShorten
