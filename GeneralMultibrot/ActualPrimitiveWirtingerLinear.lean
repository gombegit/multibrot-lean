/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
Exact self-contained linear-algebra identities factored out of the
ported NoWanderingDomains/QC/LengthArea/CurveModulus proof; original
source untouched. No analytic-QC classification/length-area import.
-/
module
public import NoWanderingDomains.QC.Defs.Analytic
public import GeneralMultibrot.Base
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal NNReal
open NoWanderingDomains
namespace GeneralMultibrot.ActualPrimitiveWirtingerLinear
set_option maxHeartbeats 3500000
/-- **Wirtinger Jacobian identity.** The real Jacobian determinant of `f : ℂ → ℂ`
at `z` is `‖∂f‖² − ‖∂̄f‖²`. (Singular-value identity: the determinant of the real
differential equals the product of singular values `(‖∂f‖ + ‖∂̄f‖)(‖∂f‖ − ‖∂̄f‖)`.) -/
theorem det_fderiv_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = ‖dz f z‖ ^ 2 - ‖dzbar f z‖ ^ 2 := by
  -- Work with a general real-linear self-map `A` of `ℂ`.
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ f z with hA
  -- The entries of the matrix of `A` in the basis `(1, I)`.
  set a : ℝ := (A 1).re with ha
  set b : ℝ := (A 1).im with hb
  set c : ℝ := (A Complex.I).re with hc
  set d : ℝ := (A Complex.I).im with hd
  -- `dz f z` and `dzbar f z` in terms of `a, b, c, d`.
  have hpval : dz f z = (1/2 : ℂ) * ((A 1) - Complex.I * (A Complex.I)) := rfl
  have hqval : dzbar f z = (1/2 : ℂ) * ((A 1) + Complex.I * (A Complex.I)) := rfl
  -- Determinant of `A` via the matrix in `Complex.basisOneI`.
  have hdet : A.det = a * d - b * c := by
    have key : ∀ M : ℂ →ₗ[ℝ] ℂ, LinearMap.det M
        = (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI M).det := fun M =>
      (LinearMap.det_toMatrix Complex.basisOneI M).symm
    rw [ContinuousLinearMap.det, key]
    have hb0 : (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ) 0 = (1 : ℂ) := by
      simp [Complex.coe_basisOneI]
    have hb1 : (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ) 1 = Complex.I := by
      simp [Complex.coe_basisOneI]
    have c00 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 0 0 = a := by
      rw [LinearMap.toMatrix_apply, hb0, Complex.coe_basisOneI_repr]
      rfl
    have c10 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 1 0 = b := by
      rw [LinearMap.toMatrix_apply, hb0, Complex.coe_basisOneI_repr]
      rfl
    have c01 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 0 1 = c := by
      rw [LinearMap.toMatrix_apply, hb1, Complex.coe_basisOneI_repr]
      rfl
    have c11 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 1 1 = d := by
      rw [LinearMap.toMatrix_apply, hb1, Complex.coe_basisOneI_repr]
      rfl
    have h0 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) = !![a, c; b, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
          Matrix.cons_val_fin_one] <;>
        first | exact c00 | exact c01 | exact c10 | exact c11
    rw [h0, Matrix.det_fin_two_of]; ring
  -- Compute the two norms-squared.
  have hp2 : ‖dz f z‖ ^ 2 = ((a + d) ^ 2 + (b - c) ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, hpval, Complex.normSq_apply]
    have h12re : (1/2 : ℂ).re = 1/2 := by norm_num [Complex.div_re]
    have h12im : (1/2 : ℂ).im = 0 := by norm_num [Complex.div_im]
    have hre : ((1/2 : ℂ) * ((A 1) - Complex.I * (A Complex.I))).re = (a + d) / 2 := by
      rw [ha, hd]
      simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
        Complex.I_re, Complex.I_im, h12re, h12im]
      ring
    have him : ((1/2 : ℂ) * ((A 1) - Complex.I * (A Complex.I))).im = (b - c) / 2 := by
      rw [hb, hc]
      simp only [Complex.mul_im, Complex.sub_re, Complex.mul_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, h12re, h12im]
      ring
    rw [hre, him]; ring
  have hq2 : ‖dzbar f z‖ ^ 2 = ((a - d) ^ 2 + (b + c) ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, hqval, Complex.normSq_apply]
    have h12re : (1/2 : ℂ).re = 1/2 := by norm_num [Complex.div_re]
    have h12im : (1/2 : ℂ).im = 0 := by norm_num [Complex.div_im]
    have hre : ((1/2 : ℂ) * ((A 1) + Complex.I * (A Complex.I))).re = (a - d) / 2 := by
      rw [ha, hd]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.I_re, Complex.I_im, h12re, h12im]
      ring
    have him : ((1/2 : ℂ) * ((A 1) + Complex.I * (A Complex.I))).im = (b + c) / 2 := by
      rw [hb, hc]
      simp only [Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.add_im,
        Complex.I_re, Complex.I_im, h12re, h12im]
      ring
    rw [hre, him]; ring
  rw [hdet, hp2, hq2]; ring

/-- **Wirtinger operator-norm identity.** The operator norm of the real differential
of `f : ℂ → ℂ` at `z` is `‖∂f‖ + ‖∂̄f‖`, the larger singular value of the real-linear
self-map of `ℂ`. -/
theorem opNorm_fderiv_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ = ‖dz f z‖ + ‖dzbar f z‖ := by
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ f z with hA
  set p : ℂ := dz f z with hp
  set q : ℂ := dzbar f z with hq
  -- `A` is the real-linear map `w ↦ p w + q conj w`.
  have hrepr : ∀ w : ℂ, A w = p * w + q * (starRingEnd ℂ) w := by
    intro w
    rw [hp, hq, dz, dzbar]
    have hLw : A w = (↑w.re : ℂ) * A 1 + (↑w.im : ℂ) * A Complex.I := by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hcw : (starRingEnd ℂ) w = (↑w.re : ℂ) - ↑w.im * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w]
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hw : w = (↑w.re : ℂ) + ↑w.im * Complex.I := (Complex.re_add_im w).symm
    rw [hLw, hcw]
    set sa : ℂ := (↑w.re : ℂ) with hsa
    set sb : ℂ := (↑w.im : ℂ) with hsb
    rw [hw]
    linear_combination (sb * A Complex.I) * Complex.I_mul_I
  -- Upper bound: `‖A w‖ ≤ (‖p‖ + ‖q‖) ‖w‖`.
  have hub : ‖A‖ ≤ ‖p‖ + ‖q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    rw [hrepr w]
    calc ‖p * w + q * (starRingEnd ℂ) w‖
        ≤ ‖p * w‖ + ‖q * (starRingEnd ℂ) w‖ := norm_add_le _ _
      _ = ‖p‖ * ‖w‖ + ‖q‖ * ‖w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
      _ = (‖p‖ + ‖q‖) * ‖w‖ := by ring
  -- Lower bound: exhibit a unit `w₀` with `‖A w₀‖ = ‖p‖ + ‖q‖`.
  have hlb : ‖p‖ + ‖q‖ ≤ ‖A‖ := by
    -- The target unit vector squares to `t / ‖t‖`, where `t = conj p * q`.
    obtain ⟨w₀, hw₀norm, hcross⟩ :
        ∃ w₀ : ℂ, ‖w₀‖ = 1 ∧ (p * (starRingEnd ℂ) q * (w₀ * w₀)).re = ‖p‖ * ‖q‖ := by
      by_cases ht : (starRingEnd ℂ) p * q = 0
      · -- Then `p = 0` or `q = 0`; the vector `1` works.
        refine ⟨1, by simp, ?_⟩
        rcases mul_eq_zero.mp ht with h | h
        · have hp0 : p = 0 := (map_eq_zero _).mp h
          simp [hp0]
        · have hq0 : q = 0 := h
          simp [hq0]
      · -- `t ≠ 0`: take a square root of the unit `t / ‖t‖`.
        set t : ℂ := (starRingEnd ℂ) p * q with htdef
        have htnorm : (‖t‖ : ℝ) ≠ 0 := by
          simpa [norm_eq_zero] using ht
        obtain ⟨s, hs⟩ := Complex.isSquare (t / (‖t‖ : ℂ))
        have hsnorm : ‖s‖ = 1 := by
          have h1 : ‖s * s‖ = 1 := by
            rw [← hs, norm_div]
            simp [Complex.norm_real, htnorm]
          rw [norm_mul] at h1
          nlinarith [norm_nonneg s, h1]
        refine ⟨s, hsnorm, ?_⟩
        -- `p * conj q * (s * s) = conj t * (t / ‖t‖) = ‖t‖`, a positive real.
        have hpcq : p * (starRingEnd ℂ) q = (starRingEnd ℂ) t := by
          rw [htdef, map_mul, Complex.conj_conj, mul_comm]
        have htt : (starRingEnd ℂ) t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hval : p * (starRingEnd ℂ) q * (s * s) = (‖t‖ : ℂ) := by
          rw [hpcq, ← hs, ← mul_div_assoc, htt]
          rw [div_eq_iff (by exact_mod_cast htnorm)]
          push_cast; ring
        rw [hval]
        have hnormt : ‖t‖ = ‖p‖ * ‖q‖ := by
          rw [htdef, Complex.norm_mul, Complex.norm_conj]
        rw [Complex.ofReal_re, hnormt]
    -- Use the maximizer.
    have key : ‖A w₀‖ = ‖p‖ + ‖q‖ := by
      have hw₀ns : Complex.normSq w₀ = 1 := by
        rw [Complex.normSq_eq_norm_sq, hw₀norm]; norm_num
      have hcrossterm : (p * w₀ * (starRingEnd ℂ) (q * (starRingEnd ℂ) w₀)).re
          = ‖p‖ * ‖q‖ := by
        rw [map_mul, Complex.conj_conj]
        have hr : p * w₀ * ((starRingEnd ℂ) q * w₀) = p * (starRingEnd ℂ) q * (w₀ * w₀) := by
          ring
        rw [hr, hcross]
      have hpns : Complex.normSq p = ‖p‖ ^ 2 := Complex.normSq_eq_norm_sq p
      have hqns : Complex.normSq q = ‖q‖ ^ 2 := Complex.normSq_eq_norm_sq q
      have hnsq : ‖A w₀‖ ^ 2 = (‖p‖ + ‖q‖) ^ 2 := by
        rw [hrepr w₀, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
          Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj,
          hw₀ns, hcrossterm, hpns, hqns]
        ring
      have hnn : (0 : ℝ) ≤ ‖p‖ + ‖q‖ := by positivity
      nlinarith [norm_nonneg (A w₀), hnsq, hnn]
    calc ‖p‖ + ‖q‖ = ‖A w₀‖ := key.symm
      _ ≤ ‖A‖ * ‖w₀‖ := A.le_opNorm w₀
      _ = ‖A‖ := by rw [hw₀norm, mul_one]
  exact le_antisymm hub hlb


end GeneralMultibrot.ActualPrimitiveWirtingerLinear
