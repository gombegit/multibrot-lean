/- Actual disk/half-plane conjugacy and distance comparison for the
equivariant quasi-isometry displacement theorem. -/
module
public import GeneralMultibrot.UnboundedMotionDisplaceHyperbolic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import GeneralMultibrot.UnboundedMotionDisplaceDeck
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open UpperHalfPlane hiding I I_re I_im
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionDisplaceAux
open GeneralMultibrot.UnboundedMotionDisplaceHyperbolic GeneralMultibrot.UnboundedMotionDisplaceDeck
open GeneralMultibrot.UnboundedCenterPick
namespace GeneralMultibrot.UnboundedMotionDisplace
set_option maxHeartbeats 3200000
lemma cay_im_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < (I * (1 + u) / (1 - u)).im := by
  have h1 : (1 : ℂ) - u ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hu; simp at hu
  have h2 := normSq_pos.2 h1
  have h3 : (I * (1 + u) / (1 - u)).im = (1 - ‖u‖ ^ 2) / normSq (1 - u) := by
    rw [div_im, Complex.sq_norm]
    simp only [mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im, normSq_apply]
    ring
  rw [h3]; exact div_pos (pos hu) h2

/-- the Cayley map (`i` outside of the disk) -/
noncomputable def ca (u : ℂ) : ℍ := if h : ‖u‖ < 1 then UpperHalfPlane.mk (I * (1 + u) / (1 - u)) (cay_im_pos h) else UpperHalfPlane.I

/-- the inverse of the Cayley map -/
noncomputable def ac (z : ℍ) : ℂ := ((z : ℂ) - I) / (z + I)

lemma ca_coe {u : ℂ} (hu : ‖u‖ < 1) : (ca u : ℂ) = I * (1 + u) / (1 - u) := by rw [ca, dite_eq_left hu]

lemma ac_den (z : ℍ) : (z : ℂ) + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [add_im, I_im, Complex.zero_im, coe_im] at this
  linarith [z.im_pos]

lemma ac_lt (z : ℍ) : ‖ac z‖ < 1 := by
  rw [ac, norm_div, div_lt_one (norm_pos_iff.2 (ac_den z))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, I_re, I_im, coe_im, coe_re]
  nlinarith [z.im_pos]

lemma one_sub_ne {u : ℂ} (hu : ‖u‖ < 1) : (1 : ℂ) - u ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hu; simp at hu

lemma ca_ac (z : ℍ) : ca (ac z) = z := by
  apply UpperHalfPlane.ext
  rw [ca_coe (ac_lt z)]
  have h := ac_den z
  have h1 : (1 : ℂ) - ac z = 2 * I / (z + I) := by rw [ac]; field_simp; ring
  have h2 : (1 : ℂ) + ac z = 2 * z / (z + I) := by rw [ac]; field_simp; ring
  rw [h1, h2]; field_simp [I_ne_zero]

lemma ac_ca {u : ℂ} (hu : ‖u‖ < 1) : ac (ca u) = u := by
  have h := one_sub_ne hu
  have h1 : (ca u : ℂ) + I = 2 * I / (1 - u) := by rw [ca_coe hu]; field_simp; ring
  have h2 : (ca u : ℂ) - I = 2 * I * u / (1 - u) := by rw [ca_coe hu]; field_simp; ring
  rw [ac, h1, h2]; field_simp [I_ne_zero]

/-- the hyperbolic distances agree -/
lemma dist_ca {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : dist (ca u) (ca v) = dD u v := by
  have hu1 := one_sub_ne hu
  have hv1 := one_sub_ne hv
  have hv2 : (1 : ℂ) - conj v ≠ 0 := by have := one_sub_ne (u := conj v) (by rwa [norm_conj]); exact this
  have hd := den_ne hv hu
  have h1 : Real.tanh (dist (ca u) (ca v) / 2) = ‖φ v u‖ := by
    rw [tanh_half_dist, dist_eq_norm, dist_eq_norm, ← norm_div, ca_coe hu, ca_coe hv]
    have e1 : I * (1 + u) / (1 - u) - I * (1 + v) / (1 - v) = 2 * I * (u - v) / ((1 - u) * (1 - v)) := by field_simp; ring
    have e2 : I * (1 + u) / (1 - u) - conj (I * (1 + v) / (1 - v)) = 2 * I * (1 - conj v * u) / ((1 - u) * (1 - conj v)) := by
      rw [map_div₀, map_mul, conj_I, map_add, map_sub, map_one]; field_simp; ring
    have e3 : ‖(1 : ℂ) - conj v‖ = ‖1 - v‖ := by rw [← norm_conj (1 - v), map_sub, map_one]
    rw [e1, e2, φ, norm_div, norm_div, norm_div, norm_mul, norm_mul (2 * I), norm_mul (1 - u), norm_mul (1 - u), e3, norm_div]
    have := norm_pos_iff.2 hu1; have := norm_pos_iff.2 hv1; have := norm_pos_iff.2 hd
    have : 0 < ‖2 * I‖ := by simp
    rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by positivity)]
  have h2 : dist (ca u) (ca v) / 2 = Real.artanh ‖φ v u‖ := by rw [← h1, Real.artanh_tanh]
  have h3 : dist (ca u) (ca v) = 2 * Real.artanh ‖φ v u‖ := by linarith
  have h4 := φ_lt hv hu
  have h5 := norm_nonneg (φ v u)
  rw [h3, Real.artanh_eq_half_log ⟨by linarith, h4.le⟩, dD]; ring

lemma dist_eq_ac (z w : ℍ) : dist z w = dD (ac z) (ac w) := by rw [← dist_ca (ac_lt z) (ac_lt w), ca_ac, ca_ac]

lemma ca_cont : ContinuousOn ca (ball 0 1) := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuousOn_iff]
  have n1 : Continuous fun u : ℂ => I * (1 + u) := by fun_prop
  have n2 : Continuous fun u : ℂ => 1 - u := by fun_prop
  have : ContinuousOn (fun u : ℂ => I * (1 + u) / (1 - u)) (ball 0 1) := fun u hu =>
    (n1.continuousAt.div n2.continuousAt (one_sub_ne (mem_D.1 hu))).continuousWithinAt
  exact this.congr fun u hu => ca_coe (mem_D.1 hu)

lemma ac_cont : Continuous ac := by
  unfold ac; exact (continuous_coe.sub continuous_const).div (continuous_coe.add continuous_const) ac_den

/-- **Two points can be moved to the axis** by an isometry `ca ∘ τ` of the disk to the half-plane. -/
lemma place {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ∃ τ σ : ℂ → ℂ, (∀ u : ℂ, ‖u‖ < 1 → ‖τ u‖ < 1) ∧ (∀ u : ℂ, ‖u‖ < 1 → ‖σ u‖ < 1) ∧
    (∀ u : ℂ, ‖u‖ < 1 → σ (τ u) = u) ∧ (∀ u : ℂ, ‖u‖ < 1 → τ (σ u) = u) ∧ ContinuousOn τ (ball 0 1) ∧ ContinuousOn σ (ball 0 1) ∧
    (∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dD (τ u) (τ v) = dD u v) ∧ ca (τ x) = P 0 ∧ ca (τ y) = P (dD x y) := by
  obtain ⟨ω, hω, hωy⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω * φ x y = (‖φ x y‖ : ℂ) := by
    rcases eq_or_ne (φ x y) 0 with h | h
    · exact ⟨1, norm_one, by simp [h]⟩
    · have h' : (‖φ x y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h).ne'
      refine ⟨(‖φ x y‖ : ℂ) / φ x y, by rw [norm_div, norm_real, norm_norm, div_self (norm_pos_iff.2 h).ne'], div_mul_cancel₀ _ h⟩
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
  have hω' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  have hφ' : ∀ u : ℂ, ‖u‖ < 1 → φ x (φ (-x) u) = u := fun u hu => by have := φ_neg hx' hu; rwa [neg_neg] at this
  have hrot : ∀ u v : ℂ, φ (ω * v) (ω * u) = ω * φ v u := fun u v => by
    have : conj ω * ω = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hω]; simp
    rw [φ, φ, map_mul, show conj ω * conj v * (ω * u) = (conj ω * ω) * (conj v * u) by ring, this, one_mul]; ring
  have hm : ∀ u : ℂ, ‖u‖ < 1 → ‖ω * φ x u‖ < 1 := fun u hu => by rw [norm_mul, hω, one_mul]; exact φ_lt hx hu
  have hm' : ∀ u : ℂ, ‖u‖ < 1 → ‖ω⁻¹ * u‖ < 1 := fun u hu => by rwa [norm_mul, hω', one_mul]
  refine ⟨fun u => ω * φ x u, fun u => φ (-x) (ω⁻¹ * u), hm, fun u hu => φ_lt hx' (hm' u hu), fun u hu => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inv_mul_cancel_left₀ hω0]; exact φ_neg hx hu
  · simp only [hφ' _ (hm' u hu)]; exact mul_inv_cancel_left₀ hω0 u
  · exact continuousOn_const.mul (φ_diff hx).continuousOn
  · exact (φ_diff hx').continuousOn.comp (by fun_prop) fun u hu => mem_D.2 (hm' u (mem_D.1 hu))
  · intro u v hu hv
    simp only [dD, hrot, norm_mul, hω, one_mul, φ_inv hx hu hv]
  · apply UpperHalfPlane.ext
    rw [ca_coe (hm x hx)]
    have : φ x x = 0 := by simp [φ]
    rw [this]; simp only [mul_zero, add_zero, sub_zero, mul_one, div_one]
    apply Complex.ext
    · rfl
    · change (1 : ℝ) = Real.exp 0; rw [Real.exp_zero]
  · apply UpperHalfPlane.ext
    have h1 := φ_lt hx hy
    have h0 := norm_nonneg (φ x y)
    rw [ca_coe (hm y hy), hωy]
    have e : Real.exp (dD x y) = (1 + ‖φ x y‖) / (1 - ‖φ x y‖) := by
      rw [dD_comm x y, dD, Real.exp_log (div_pos (by linarith) (by linarith))]
    have e2 : ((P (dD x y) : ℍ) : ℂ) = ((Real.exp (dD x y) : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp only [Complex.re_ofReal_mul, I_re, mul_zero]; rfl
      · simp only [Complex.im_ofReal_mul, I_im, mul_one]; rfl
    rw [e2, e]; push_cast; ring

/-! ## 5. Exponential form of the distances in the disk -/

lemma exp_dD {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖1 - conj v * u‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ Real.exp (dD u v) ∧
      Real.exp (dD u v) ≤ 4 * (‖1 - conj v * u‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) := by
  have h1 := φ_lt hv hu
  have h0 := norm_nonneg (φ v u)
  have h2 := φ_sq hv hu
  have h3 := norm_pos_iff.2 (den_ne hv hu)
  have e : ‖1 - conj v * u‖ ^ 2 / ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) = 1 / (1 - ‖φ v u‖ ^ 2) := by
    rw [h2, one_div_div]
  have hp : 0 < 1 - ‖φ v u‖ := by linarith
  have hq : 0 < 1 - ‖φ v u‖ ^ 2 := pos h1
  rw [e, dD, Real.exp_log (div_pos (by linarith) hp)]
  constructor
  · rw [div_le_div_iff₀ hq hp]; nlinarith
  · rw [mul_one_div, div_le_div_iff₀ hp hq]; nlinarith [mul_nonneg h0 hp.le]

lemma exp_dD0 {u : ℂ} (hu : ‖u‖ < 1) : 1 / (1 - ‖u‖ ^ 2) ≤ Real.exp (dD u 0) ∧ Real.exp (dD u 0) ≤ 4 * (1 / (1 - ‖u‖ ^ 2)) := by
  have := exp_dD hu (v := 0) (by simp)
  simpa using this

/-- points in opposite directions: `0` has a small excess over the segment -/
lemma opp {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : 1 ≤ ‖1 - conj y * x‖) : dD 0 x + dD 0 y ≤ dD x y + Real.log 16 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := (exp_dD hx hy).1
  have h2 := (exp_dD0 hx).2
  have h3 := (exp_dD0 hy).2
  have p1 := pos hx
  have p2 := pos hy
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), dD_comm 0 x, dD_comm 0 y]
  calc Real.exp (dD x 0) * Real.exp (dD y 0) ≤ (4 * (1 / (1 - ‖x‖ ^ 2))) * (4 * (1 / (1 - ‖y‖ ^ 2))) := by gcongr
    _ = 1 ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) * 16 := by field_simp; norm_num
    _ ≤ ‖1 - conj y * x‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) * 16 := by gcongr
    _ ≤ _ := by gcongr

/-- a bound for the excess of `q` compared with that of `0` -/
lemma compare {x y q : ℂ} {E' : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (h : dD q x + dD q y ≤ dD 0 x + dD 0 y + E') :
    ‖1 - conj x * q‖ ^ 2 * ‖1 - conj y * q‖ ^ 2 ≤ 16 * Real.exp E' * (1 - ‖q‖ ^ 2) ^ 2 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := (exp_dD hq hx).1
  have h1' := (exp_dD hq hy).1
  have h2 := (exp_dD0 hx).2
  have h3 := (exp_dD0 hy).2
  have p1 := pos hx
  have p2 := pos hy
  have p3 := pos hq
  have h4 := Real.exp_le_exp.2 h
  rw [Real.exp_add, Real.exp_add, Real.exp_add, dD_comm 0 x, dD_comm 0 y] at h4
  have h5 : ‖1 - conj x * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖x‖ ^ 2)) * (‖1 - conj y * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖y‖ ^ 2))) ≤
      (4 * (1 / (1 - ‖x‖ ^ 2))) * (4 * (1 / (1 - ‖y‖ ^ 2))) * Real.exp E' :=
    ((mul_le_mul h1 h1' (by positivity) (Real.exp_pos _).le).trans h4).trans (by gcongr)
  have h6 : ‖1 - conj x * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖x‖ ^ 2)) * (‖1 - conj y * q‖ ^ 2 / ((1 - ‖q‖ ^ 2) * (1 - ‖y‖ ^ 2))) =
      (‖1 - conj x * q‖ ^ 2 * ‖1 - conj y * q‖ ^ 2) / ((1 - ‖q‖ ^ 2) ^ 2 * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by field_simp
  have h7 : (4 * (1 / (1 - ‖x‖ ^ 2))) * (4 * (1 / (1 - ‖y‖ ^ 2))) * Real.exp E' = 16 * Real.exp E' / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    field_simp; norm_num
  rw [h6, h7, div_le_div_iff₀ (by positivity) (by positivity)] at h5
  have p4 : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by positivity
  refine le_of_mul_le_mul_right ?_ p4
  linarith


lemma log16_nonneg : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)

/-- The bound for the displacement -/
noncomputable def CC (C : ℝ) : ℝ := Real.log 16 + GG C (Real.log 16)

lemma CC_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ CC C := by
  have h1 := log16_nonneg
  have h2 := TT_nonneg hC
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold CC GG RR; positivity

/-- the excess of `r 0` over the segment between two points that are moved as much as `0` -/
lemma core_excess {C M : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) : ∃ L : ℝ, ∀ (r : ℂ → ℂ) (x y : ℂ), ContinuousOn r (ball 0 1) → (∀ u : ℂ, ‖u‖ < 1 → ‖r u‖ < 1) →
    (∀ u : ℂ, ‖u‖ < 1 → ∀ v : ℂ, ‖v‖ < 1 → dD (r u) (r v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (r u) (r v))) →
    ‖x‖ < 1 → ‖y‖ < 1 → dD (r x) x ≤ M → dD (r y) y ≤ M → dD (r 0) 0 ≤ M → 1 ≤ ‖1 - conj y * x‖ → L < dD 0 x → L < dD 0 y →
    dD (r 0) x + dD (r 0) y ≤ dD 0 x + dD 0 y + 2 * GG C (Real.log 16) := by
  obtain ⟨L, hL⟩ := excess hC log16_nonneg hM
  refine ⟨L, fun r x y hr hm hq hx hy mx my m0 hxy lx ly => ?_⟩
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨τ, σ, t1, s1, st, ts, tc, sc, ti, tx, ty⟩ := place hx hy
  have si : ∀ z w : ℍ, dD (σ (ac z)) (σ (ac w)) = dist z w := fun z w => by
    rw [dist_eq_ac, ← ti _ _ (s1 _ (ac_lt z)) (s1 _ (ac_lt w)), ts _ (ac_lt z), ts _ (ac_lt w)]
  have hρ : ∀ u : ℂ, ‖u‖ < 1 → σ (ac (ca (τ u))) = u := fun u hu => by rw [ac_ca (t1 u hu), st u hu]
  let ρ : ℍ → ℍ := fun z => ca (τ (r (σ (ac z))))
  have ρi : ∀ z w : ℍ, dist (ρ z) (ρ w) = dD (r (σ (ac z))) (r (σ (ac w))) := fun z w => by
    have a1 := hm _ (s1 _ (ac_lt z))
    have a2 := hm _ (s1 _ (ac_lt w))
    rw [dist_ca (t1 _ a1) (t1 _ a2), ti _ _ a1 a2]
  have ρu : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dist (ρ (ca (τ u))) (ca (τ v)) = dD (r u) v := fun u v hu hv => by
    simp only [ρ, hρ u hu]
    rw [dist_ca (t1 _ (hm u hu)) (t1 _ hv), ti _ _ (hm u hu) hv]
  have τu : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dist (ca (τ u)) (ca (τ v)) = dD u v := fun u v hu hv => by
    rw [dist_ca (t1 _ hu) (t1 _ hv), ti _ _ hu hv]
  have ρc : Continuous ρ := by
    have c1 : Continuous fun z => σ (ac z) := sc.comp_continuous ac_cont fun z => mem_D.2 (ac_lt z)
    have c2 : Continuous fun z => r (σ (ac z)) := hr.comp_continuous c1 fun z => mem_D.2 (s1 _ (ac_lt z))
    have c3 : Continuous fun z => τ (r (σ (ac z))) := tc.comp_continuous c2 fun z => mem_D.2 (hm _ (s1 _ (ac_lt z)))
    exact ca_cont.comp_continuous c3 fun z => mem_D.2 (t1 _ (hm _ (s1 _ (ac_lt z))))
  have h := hL ρ (dD x y) (ca (τ 0)) (dD_nonneg hx hy) (ρc.comp P_cont)
    (fun z w => by rw [ρi, ← si z w]; exact (hq _ (s1 _ (ac_lt z)) _ (s1 _ (ac_lt w))).1)
    (fun z w => by rw [ρi, ← si z w]; exact (hq _ (s1 _ (ac_lt z)) _ (s1 _ (ac_lt w))).2)
    (by rw [← tx, ρu x x hx hx]; exact mx) (by rw [← ty, ρu y y hy hy]; exact my) (by rw [ρu 0 0 h0 h0]; exact m0)
    (by rw [← tx, ← ty, τu 0 x h0 hx, τu 0 y h0 hy]; exact opp hx hy hxy)
    (by rw [← tx, τu 0 x h0 hx]; exact lx) (by rw [← ty, τu 0 y h0 hy]; exact ly)
  rw [← tx, ← ty, ρu 0 x h0 hx, ρu 0 y h0 hy] at h
  have h2 := dD_tri hx h0 hy
  rw [dD_comm x 0] at h2
  linarith

/-- **The bound for the displacement of `0`**, if the points moved as much as `0` accumulate at every point of the circle. -/
theorem core {C : ℝ} (hC : 1 ≤ C) {r : ℂ → ℂ} (hr : ContinuousOn r (ball 0 1)) (hm : ∀ u : ℂ, ‖u‖ < 1 → ‖r u‖ < 1)
    (hq : ∀ u : ℂ, ‖u‖ < 1 → ∀ v : ℂ, ‖v‖ < 1 → dD (r u) (r v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (r u) (r v)))
    (ho : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ η > 0, ∃ x : ℂ, ‖x‖ < 1 ∧ dD (r x) x = dD (r 0) 0 ∧ ‖x - ζ‖ < η) : dD (r 0) 0 ≤ CC C := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hq0 := hm 0 h0
  obtain ⟨L, hL⟩ := core_excess hC (dD_nonneg hq0 h0)
  set q := r 0 with hqd
  set G := GG C (Real.log 16) with hG
  -- the limit inequality
  have lim : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖1 - conj ζ * q‖ ^ 2 * ‖1 - conj (-ζ) * q‖ ^ 2 ≤ 16 * Real.exp (2 * G) * (1 - ‖q‖ ^ 2) ^ 2 := by
    intro ζ hζ
    have hcl : IsClosed {p : ℂ × ℂ | ‖1 - conj p.1 * q‖ ^ 2 * ‖1 - conj p.2 * q‖ ^ 2 ≤ 16 * Real.exp (2 * G) * (1 - ‖q‖ ^ 2) ^ 2} :=
      isClosed_le (by fun_prop) continuous_const
    have hmem : (ζ, -ζ) ∈ closure {p : ℂ × ℂ | ‖1 - conj p.1 * q‖ ^ 2 * ‖1 - conj p.2 * q‖ ^ 2 ≤ 16 * Real.exp (2 * G) * (1 - ‖q‖ ^ 2) ^ 2} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set η := min ε (min (1 / 2) (Real.exp (-L))) with hη
      have e0 : 0 < η := lt_min hε (lt_min (by norm_num) (Real.exp_pos _))
      have e1 : η ≤ ε := min_le_left _ _
      have e2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have e3 : η ≤ Real.exp (-L) := (min_le_right _ _).trans (min_le_right _ _)
      have deep : ∀ ζ' x : ℂ, ‖ζ'‖ = 1 → ‖x‖ < 1 → ‖x - ζ'‖ < η → L < dD 0 x := fun ζ' x h1 h2 h3 => by
        have h4 : 1 - ‖x‖ < Real.exp (-L) := by
          have := norm_sub_norm_le ζ' x
          rw [h1, norm_sub_rev] at this; linarith
        rw [dD_comm]
        refine lt_of_lt_of_le ?_ (dD_zero_bounds h2).1
        have h5 : 0 < 1 - ‖x‖ := by linarith
        rw [one_div, Real.log_inv, lt_neg]
        exact (Real.log_lt_iff_lt_exp h5).2 h4
      have hζ' : ‖-ζ‖ = 1 := by rwa [norm_neg]
      obtain ⟨x, x1, x2, x3⟩ := ho ζ hζ η e0
      obtain ⟨y, y1, y2, y3⟩ := ho (-ζ) hζ' η e0
      refine ⟨(x, y), ?_, ?_⟩
      · refine compare x1 y1 hq0 (hL r x y hr hm hq x1 y1 x2.le y2.le le_rfl ?_ (deep ζ x hζ x1 x3) (deep (-ζ) y hζ' y1 y3))
        have e : 1 - conj y * x = 2 - (conj y * (x - ζ) + conj (y - -ζ) * ζ) := by
          have : conj ζ * ζ = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hζ]; simp
          rw [sub_neg_eq_add, map_add]; linear_combination this
        have h1 : ‖conj y * (x - ζ) + conj (y - -ζ) * ζ‖ ≤ 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_conj, norm_conj, hζ, mul_one]
          have : ‖y‖ * ‖x - ζ‖ ≤ 1 * ‖x - ζ‖ := by gcongr
          linarith
        have h2 := norm_sub_norm_le (2 : ℂ) (conj y * (x - ζ) + conj (y - -ζ) * ζ)
        rw [e]; rw [Complex.norm_ofNat] at h2; linarith
      · rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
        exact ⟨by linarith, by linarith⟩
    rw [hcl.closure_eq] at hmem
    exact hmem
  have l1 := lim 1 (by simp)
  have l2 := lim I (by simp)
  have f1 : ‖1 - conj (1 : ℂ) * q‖ ^ 2 * ‖1 - conj (-(1 : ℂ)) * q‖ ^ 2 = ‖1 - q ^ 2‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]; congr 2; rw [map_neg, map_one]; ring
  have f2 : ‖1 - conj I * q‖ ^ 2 * ‖1 - conj (-I) * q‖ ^ 2 = ‖1 + q ^ 2‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]; congr 2; rw [map_neg, conj_I]; linear_combination (-q ^ 2) * I_sq
  have f3 : ‖1 - q ^ 2‖ ^ 2 + ‖1 + q ^ 2‖ ^ 2 = 2 + 2 * (‖q‖ ^ 2) ^ 2 := by
    rw [← norm_pow q 2, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]; ring
  rw [f1] at l1
  rw [f2] at l2
  have p := pos hq0
  have hG2 : Real.exp (2 * G) = Real.exp G ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : 1 ≤ 4 * Real.exp G * (1 - ‖q‖ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hG2] at l1 l2
    nlinarith [sq_nonneg (‖q‖ ^ 2)]
  have h2 := (exp_dD0 hq0).2
  rw [← Real.exp_le_exp, CC, Real.exp_add, Real.exp_log (by norm_num)]
  refine h2.trans ?_
  rw [mul_one_div, div_le_iff₀ p]
  linarith

/-- The displacement of one point, for the complement of any finite set. -/
theorem displacement_at {C : ℝ} (hC : 1 ≤ C) {W : Finset ℂ} {π r : ℂ → ℂ} (H : Univ (W : Set ℂ)ᶜ π) (hr : ContinuousOn r (ball 0 1))
    (hm : MapsTo r (ball 0 1) (ball 0 1))
    (hq : ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (r u) (r v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (r u) (r v)))
    (hg : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ∧ π (g u) = π u) →
      ∀ u ∈ ball (0 : ℂ) 1, r (g u) = g (r u)) {a : ℂ} (ha : ‖a‖ < 1) : dD (r a) a ≤ CC C := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have k1 : ∀ z : ℂ, ‖z‖ < 1 → φ a (φ (-a) z) = z := fun z hz => by have := φ_neg ha' hz; rwa [neg_neg] at this
  have k2 : ∀ z : ℂ, ‖z‖ < 1 → φ (-a) (φ a z) = z := fun z hz => φ_neg ha hz
  have m1 : ∀ z : ℂ, ‖z‖ < 1 → ‖φ (-a) z‖ < 1 := fun z hz => φ_lt ha' hz
  have m2 : ∀ z : ℂ, ‖z‖ < 1 → ‖φ a z‖ < 1 := fun z hz => φ_lt ha hz
  have hm' : ∀ z : ℂ, ‖z‖ < 1 → ‖r z‖ < 1 := fun z hz => mem_D.1 (hm (mem_D.2 hz))
  have i1 : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dD (φ a u) (φ a v) = dD u v := fun u v hu hv => by simp only [dD, φ_inv ha hu hv]
  have i2 : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → dD (φ (-a) u) (φ (-a) v) = dD u v := fun u v hu hv => by simp only [dD, φ_inv ha' hu hv]
  have a0 : φ (-a) 0 = a := by simp [φ]
  have aa : φ a a = 0 := by simp [φ]
  have key := core hC (r := fun z => φ a (r (φ (-a) z)))
    ((φ_diff ha).continuousOn.comp (hr.comp (φ_diff ha').continuousOn fun z hz => mem_D.2 (m1 z (mem_D.1 hz)))
      fun z hz => hm (mem_D.2 (m1 z (mem_D.1 hz))))
    (fun z hz => m2 _ (hm' _ (m1 z hz)))
    (fun u hu v hv => by
      rw [i1 _ _ (hm' _ (m1 u hu)) (hm' _ (m1 v hv)), ← i2 u v hu hv]
      exact hq _ (mem_D.2 (m1 u hu)) _ (mem_D.2 (m1 v hv)))
    (fun ζ hζ η hη => by
      obtain ⟨g, g1, g2, g3, g4⟩ := dense (univ_move H ha) hζ hη
      have gm : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ < 1 := fun z hz => mem_D.1 (g2 z (mem_D.2 hz)).1
      refine ⟨g 0, gm 0 h0, ?_, g4⟩
      have hc := hg (fun z => φ (-a) (g (φ a z)))
        ((φ_diff ha').comp (g1.comp (φ_diff ha) fun z hz => mem_D.2 (m2 z (mem_D.1 hz))) fun z hz => mem_D.2 (gm _ (m2 z (mem_D.1 hz))))
        (fun z hz => ⟨mem_D.2 (m1 _ (gm _ (m2 z (mem_D.1 hz)))), by
          have := (g2 (φ a z) (mem_D.2 (m2 z (mem_D.1 hz)))).2
          simp only [k2 z (mem_D.1 hz)] at this; exact this⟩) a (mem_D.2 ha)
      simp only [aa] at hc
      simp only [a0, hc]
      rw [k1 _ (gm _ (m2 _ (hm' a ha)))]
      exact g3 _ (mem_D.2 (m2 _ (hm' a ha))) 0 zero_D)
  simp only [a0] at key
  rwa [← aa, i1 _ _ (hm' a ha) ha] at key


/-- Absolute displacement bound in the actual hyperbolic metric on
the universal cover of the plane punctured at an arbitrary finite
set. No degree, period, number of punctures, or covering choice
enters the constant. -/
theorem actual_equivariant_displacement (C:ℝ):
  ∃ C':ℝ,0≤C'∧∀(W:Finset ℂ)(π r:ℂ→ℂ),
    Univ (W:Set ℂ)ᶜ π→ContinuousOn r (ball 0 1)→MapsTo r (ball 0 1) (ball 0 1)→
    (∀ u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,
      GeneralMultibrot.UnboundedDiskMetric.dd (r u) (r v)≤C*(1+GeneralMultibrot.UnboundedDiskMetric.dd u v)∧
      GeneralMultibrot.UnboundedDiskMetric.dd u v≤C*(1+GeneralMultibrot.UnboundedDiskMetric.dd (r u) (r v))) →
    (∀ g:ℂ→ℂ,DifferentiableOn ℂ g (ball 0 1)→
      (∀u∈ball (0:ℂ) 1,g u∈ball (0:ℂ) 1∧π (g u)=π u)→
      ∀u∈ball (0:ℂ) 1,r (g u)=g (r u))→
    ∀u∈ball (0:ℂ) 1,GeneralMultibrot.UnboundedDiskMetric.dd (r u) u≤C':=by
  have hC:1≤max C 1:=le_max_right _ _
  refine ⟨CC (max C 1),CC_nonneg hC,fun W π r H hr hm hq hg u hu=>?_⟩
  rw [←dD_eq_dd]
  refine displacement_at hC H hr hm (fun v hv w hw=>?_) hg (mem_D.1 hu)
  have h:=hq v hv w hw
  simp only [←dD_eq_dd] at h
  have h1:=dD_nonneg (mem_D.1 hv) (mem_D.1 hw)
  have h2:=dD_nonneg (mem_D.1 (hm hv)) (mem_D.1 (hm hw))
  exact ⟨h.1.trans (by gcongr;exact le_max_left _ _),h.2.trans (by gcongr;exact le_max_left _ _)⟩

end GeneralMultibrot.UnboundedMotionDisplace
