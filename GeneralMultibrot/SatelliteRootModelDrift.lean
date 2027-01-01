/- Affine drift eliminated for the general degree rational parabolic model.
Degree-d adaptation of Kaarel Kurik, MLC/RootMap.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0. -/
module
public import GeneralMultibrot.SatelliteRootModelInfinity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.SatelliteTwoCoords
set_option maxHeartbeats 1500000
/-- a sequence with `y_{j+1} ≤ y_j (1 + K/(j+1)²)` is bounded -/
lemma prod_bdd {y : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hy : ∀ j, 0 ≤ y j) (h : ∀ j, y (j + 1) ≤ y j * (1 + K / ((j : ℝ) + 1) ^ 2)) :
    ∀ j, y j ≤ y 0 * Real.exp (2 * K) := by
  have key : ∀ j : ℕ, y j ≤ y 0 * Real.exp (2 * K * (1 - 1 / ((j : ℝ) + 1))) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 : 1 + K / ((j : ℝ) + 1) ^ 2 ≤ Real.exp (2 * K / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [add_comm]; gcongr ?_ + 1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hK (mul_nonneg hj.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j))]
      calc y (j + 1) ≤ y j * (1 + K / ((j : ℝ) + 1) ^ 2) := h j
        _ ≤ (y 0 * Real.exp (2 * K * (1 - 1 / ((j : ℝ) + 1)))) * Real.exp (2 * K / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
          mul_le_mul ih h1 (by positivity) (by have := hy 0; positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; field_simp; ring
  refine fun j => (key j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hy 0))
  have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  nlinarith [mul_nonneg hK this]


theorem actual_model_drift {d:ℕ}(hd:0<d) {v : ℕ → ℂ} {a β : ℝ} (ha : 0 < a) (him : ∀ j, 0 < (v j).im) (hv : ∀ j, v (j + 1) = a * rootHalfPlaneModel d (v j) + β)
    (hinf : Tendsto (fun j => ‖v j‖) atTop atTop) (hρ : Tendsto (fun j => ‖v (j + 1) - v j‖ / ‖v (j + 1) - conj (v j)‖) atTop (𝓝 0)) : a = 1 ∧ β = 0 := by
  have v0 : ∀ j, v j ≠ 0 := fun j h => by have := him j; rw [h, zero_im] at this; exact lt_irrefl _ this
  have hden : ∀ j, 0 < ‖v (j + 1) - conj (v j)‖ := fun j => norm_pos_iff.2 fun h => by
    have := congrArg im h; simp only [sub_im, conj_im, zero_im] at this; linarith [him j, him (j + 1)]
  let E:ℕ→ℂ:=fun j=>rootHalfPlaneModel d (v j)-v j
  have hfar:∀ᶠ j in atTop,2*modelPoleRadius d≤‖v j‖:=
    hinf.eventually_ge_atTop _
  have hE:Tendsto E atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim:Tendsto (fun j=>2*modelPoleMass d/‖v j‖) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using hinf.inv_tendsto_atTop.const_mul (2*modelPoleMass d)
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
      (hfar.mono fun j hf=>(rootHalfPlaneModel_far_bounds hd (him j) hf).1) hlim
  have hE1:∀ᶠ j in atTop,‖E j‖≤1:=
    (hE.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖<1))).mono fun j hj=>hj.le
  have a1 : a = 1 := by
    by_contra hne
    have h1 : 0 < |a - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    set M := |β| + a with hM
    have hM0 : 0 < M := by positivity
    -- far out the quotient is at least `|a - 1| / (2 (a + 2))`
    have h2 : ∀ᶠ j in atTop, |a - 1| / (2 * (a + 2)) ≤ ‖v (j + 1) - v j‖ / ‖v (j + 1) - conj (v j)‖ := by
      filter_upwards [hinf.eventually_ge_atTop (max 1 (2 * M / |a - 1|)), hinf.eventually_ge_atTop M,hE1] with j h3 h4 hE1j
      have h5 : 1 ≤ ‖v j‖ := (le_max_left _ _).trans h3
      have h6 : 2 * M ≤ |a - 1| * ‖v j‖ := by have := (le_max_right _ _).trans h3; rwa [div_le_iff₀' h1] at this
      have h7 : ‖(β : ℂ) + a * E j‖ ≤ M := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_real, Real.norm_eq_abs, norm_mul, norm_real, Real.norm_of_nonneg ha.le]
        have he:=mul_le_of_le_one_right ha.le hE1j
        linarith
      have e1 : v (j + 1) - v j = ((a - 1 : ℝ) : ℂ) * v j + (β + a * E j) := by rw [hv]; dsimp [E]; push_cast; ring
      have e2 : v (j + 1) - conj (v j) = a * v j + (β + a * E j) - conj (v j) := by rw [hv]; dsimp [E]; ring
      have h8 : |a - 1| * ‖v j‖ - M ≤ ‖v (j + 1) - v j‖ := by
        have := norm_sub_le_norm_add (((a - 1 : ℝ) : ℂ) * v j) (β + a * E j)
        rw [← e1, norm_mul, norm_real, Real.norm_eq_abs] at this; linarith
      have h9 : ‖v (j + 1) - conj (v j)‖ ≤ (a + 2) * ‖v j‖ := by
        rw [e2]
        refine (norm_sub_le _ _).trans ?_
        have := norm_add_le (a * v j) (β + a * E j)
        rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le] at this
        rw [norm_conj]; linarith
      rw [div_le_div_iff₀ (by positivity) (hden j)]
      nlinarith [mul_le_mul_of_nonneg_left h9 h1.le]
    exact absurd (ge_of_tendsto hρ h2) (not_le.2 (by positivity))
  refine ⟨a1, ?_⟩
  subst a1
  by_contra hβ
  have hβ' : 0 < |β| := abs_pos.2 hβ
  have hstep : ∀ j, v (j + 1) - v j = β + E j := fun j => by rw [hv, ofReal_one]; dsimp [E]; ring
  have h1 : Tendsto (fun j => ‖v (j + 1) - v j‖) atTop (𝓝 |β|) := by
    have he := (tendsto_const_nhds (x := (β : ℂ)).add hE).norm
    rw [add_zero, norm_real, Real.norm_eq_abs] at he
    exact he.congr fun j => by rw [hstep]
  -- the real parts grow linearly
  have hsg : β / |β| * β = |β| := by rw [div_mul_eq_mul_div, ← abs_mul_abs_self, mul_div_assoc, div_self hβ'.ne', mul_one]
  set σ := β / |β| with hσ
  have hσ1 : |σ| = 1 := by rw [hσ, abs_div, abs_abs, div_self hβ'.ne']
  have hsmall:∀ᶠ j in atTop,‖E j‖ < |β| / 2:=by
    exact hE.norm.eventually (p:=fun t:ℝ=>t < |β| / 2) (gt_mem_nhds (show ‖(0:ℂ)‖ < |β| / 2 by rw [norm_zero];positivity))
  obtain ⟨J,hJ⟩:=eventually_atTop.1 (hsmall.and hfar)
  have hre : ∀ j ≥ J, σ * (v j).re + |β| / 2 ≤ σ * (v (j + 1)).re := fun j hj => by
    have h2 : (v (j + 1)).re = (v j).re + β + (E j).re := by
      have he := congrArg re (hstep j); simp only [sub_re,add_re, ofReal_re] at he; linarith
    have h3 : |σ * (E j).re| ≤ |β| / 2 := by
      rw [abs_mul, hσ1, one_mul]
      exact (abs_re_le_norm _).trans (hJ j hj).1.le
    rw [h2]; nlinarith [(abs_le.1 h3).1]
  have hlin : ∀ i : ℕ, σ * (v J).re + i * (|β| / 2) ≤ σ * (v (J + i)).re := fun i => by
    induction i with
    | zero => simp
    | succ i ih => have := hre (J + i) (by omega); push_cast; rw [← add_assoc]; linarith
  obtain ⟨L, hL⟩ := exists_nat_ge ((|σ * (v J).re| + |β| / 2) / (|β| / 2))
  rw [div_le_iff₀ (by positivity)] at hL
  have hbig : ∀ i : ℕ, ((i : ℝ) + 1) * (|β| / 2) ≤ ‖v (J + L + i)‖ := fun i => by
    have h2 := hlin (L + i); rw [← add_assoc] at h2; push_cast at h2
    have h3 : σ * (v (J + L + i)).re ≤ ‖v (J + L + i)‖ := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, hσ1, one_mul]; exact abs_re_le_norm _
    have h4 := neg_abs_le (σ * (v J).re)
    nlinarith
  -- so the imaginary parts are bounded
  have hMass:=modelPoleMass_nonneg d
  have hb := prod_bdd (y := fun i => (v (J + L + i)).im) (K := 16*modelPoleMass d / |β| ^ 2)
    (by positivity) (fun j => (him _).le) (fun i => by
    show (v (J + L + i + 1)).im ≤ _
    rw [hv,ofReal_one,one_mul,add_im,ofReal_im,add_zero]
    refine (rootHalfPlaneModel_far_bounds hd (him _) (hJ _ (by omega)).2).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (him _).le
    gcongr 1 + ?_
    have h2 : (((i : ℝ) + 1) * (|β| / 2)) ^ 2 ≤ ‖v (J + L + i)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hbig i) 2
    calc 4*modelPoleMass d / ‖v (J + L + i)‖ ^ 2 ≤
          4*modelPoleMass d / (((i : ℝ) + 1) * (|β| / 2)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = _ := by field_simp; ring)
  set M := (v (J + L + 0)).im * Real.exp (2 * (16*modelPoleMass d / |β| ^ 2)) with hM
  have hM0 : 0 ≤ M := mul_nonneg (him _).le (Real.exp_pos _).le
  -- and the quotient does not tend to zero
  have h2 : ∀ᶠ j in atTop, |β| / 2 / (2 * |β| + 2 * M) ≤ ‖v (j + 1) - v j‖ / ‖v (j + 1) - conj (v j)‖ := by
    filter_upwards [h1.eventually (Ioo_mem_nhds (by linarith : |β| / 2 < |β|) (by linarith : |β| < 2 * |β|)), eventually_ge_atTop (J + L)] with j h3 h4
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4
    have h5 := hb i
    have h6 : ‖v (J + L + i + 1) - conj (v (J + L + i))‖ ≤ 2 * |β| + 2 * M := by
      have e : v (J + L + i + 1) - conj (v (J + L + i)) = (v (J + L + i + 1) - v (J + L + i)) + ((2 * (v (J + L + i)).im : ℝ) : ℂ) * I := by
        have := sub_conj (v (J + L + i)); rw [← this]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by have := him (J + L + i); positivity)]
      exact add_le_add h3.2.le (by linarith)
    exact div_le_div₀ (norm_nonneg _) h3.1.le (hden _) h6
  exact absurd (ge_of_tendsto hρ h2) (not_le.2 (by positivity))


end GeneralMultibrot.SatelliteTwoCoords
