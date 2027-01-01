/- SPDX-License-Identifier: Apache-2.0
Uniform quantitative far-field disk correction for actual degree-d
returns. Adapted root-of-unity separation and disk Möbius estimate
from Kaarel Kurik, MLC/Centers.lean, pinned Apache revision
1927e00ddc59c199d6968d699b3ab8f20c5e8296. The d-dependent finite
coefficient and far return estimates below use the actual F_t. -/
module
public import GeneralMultibrot.SatelliteActualParentReturn

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open scoped Classical Real
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
namespace GeneralMultibrot.SatelliteFarReturnQuantitative
noncomputable section
set_option maxHeartbeats 2200000

/-- Distinct k-th roots of unity are separated by at least 4/k. -/
lemma root_dist {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {j : ℕ}
    (hj : 0 < j) (hjk : j < k) : 4 / (k : ℝ) ≤ ‖1 - ξ ^ j‖ := by
  have hk : 0 < k := by omega
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have : NeZero k := ⟨hk.ne'⟩
  have h1 : (ξ ^ j) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  have h2 : ξ ^ j ≠ 1 := hξ.pow_ne_one_of_pos_of_lt hj.ne' hjk
  obtain ⟨a, ha, h3⟩ := (Complex.isPrimitiveRoot_exp k hk.ne').eq_pow_of_pow_eq_one h1
  have ha0 : a ≠ 0 := by rintro rfl; exact h2 (by rw [← h3, pow_zero])
  have h4 : ξ ^ j = exp (Complex.I * ((2 * (π * a / k) : ℝ) : ℂ)) := by
    rw [← h3, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpi := Real.pi_pos
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha0
  have ha2 : (a : ℝ) + 1 ≤ k := by exact_mod_cast ha
  rw [h4, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, show 2 * (π * a / k) / 2 = π * a / k by ring]
  refine le_trans ?_ (le_abs_self _)
  have h5 : 2 / (k : ℝ) ≤ Real.sin (π * a / k) := by
    rcases le_total (π * a / k) (π / 2) with h6 | h6
    · refine le_trans ?_ (Real.mul_le_sin (by positivity) h6)
      rw [show 2 / π * (π * a / k) = 2 * a / k by field_simp]; gcongr; linarith
    · rw [← Real.sin_pi_sub]
      have h7 : π - π * a / k = π * (k - a) / k := by field_simp
      refine le_trans ?_ (Real.mul_le_sin (by rw [h7]; have : 0 ≤ (k : ℝ) - a := by linarith
                                              positivity) (by linarith))
      rw [h7, show 2 / π * (π * (k - a) / k) = 2 * (k - a) / k by field_simp]; gcongr; linarith
  calc 4 / (k : ℝ) = 2 * (2 / k) := by ring
    _ ≤ _ := by linarith

lemma norm_sub_le_one_sub {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(t : ℂ) - w‖ ≤ ‖1 - t * w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  rw [Complex.sq_norm, normSq_apply] at h2
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, mul_re, mul_im]
  nlinarith [mul_nonneg (show 0 ≤ 1 - t ^ 2 by nlinarith) (show 0 ≤ 1 - (w.re * w.re + w.im * w.im) by linarith)]

lemma ratio_norm_le_one {t : ℝ} (ht : 0≤t) (ht' : t≤1) {w : ℂ} (hw : ‖w‖≤1) :
    ‖ratio (t:ℂ) w‖≤1 := by
  rw [ratio,norm_div]
  exact div_le_one_of_le₀ (norm_sub_le_one_sub ht ht' hw) (norm_nonneg _)

lemma geom_norm_le {u : ℂ} (hu : ‖u‖≤1) (d : ℕ) : ‖geom u d‖≤(d:ℝ) := by
  unfold geom
  refine (norm_sum_le _ _).trans ?_
  calc (∑ j∈range d,‖u^j‖)≤∑ _j∈range d,(1:ℝ) := by
        apply sum_le_sum;intro j hj;rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hu
    _=(d:ℝ) := by simp

lemma pow_near_one {u : ℂ} (hu : ‖u‖≤1) (j : ℕ) :
    ‖u^j-1‖≤(j:ℝ)*‖u-1‖ := by
  rw [geom_pow_sub,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (geom_norm_le hu _) (norm_nonneg _)

lemma geom_near_nat {u : ℂ} (hu : ‖u‖≤1) (d : ℕ) :
    ‖geom u d-(d:ℂ)‖≤(d:ℝ)^2*‖u-1‖ := by
  unfold geom
  rw [show (d:ℂ)=∑ _j∈range d,(1:ℂ) by simp,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ j∈range d,‖u^j-1‖)≤∑ _j∈range d,(d:ℝ)*‖u-1‖ := by
      apply sum_le_sum;intro j hj
      exact (pow_near_one hu j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _))
    _=(d:ℝ)^2*‖u-1‖ := by simp [Finset.sum_const,nsmul_eq_mul];ring

lemma coeffSum_norm_le {T r : ℂ} (hT : ‖T‖≤1) (hr : ‖r‖≤1) (d : ℕ) :
    ‖coeffSum d T r‖≤2*(d:ℝ)^3 := by
  unfold coeffSum
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ j∈range d,‖(geom T (d-1-j)-geom T j)*geom r j‖)≤∑ _j∈range d,2*(d:ℝ)^2 := by
      apply sum_le_sum;intro j hj
      have hJ : (j:ℝ)≤d := by exact_mod_cast (mem_range.mp hj).le
      have hJ' : ((d-1-j:ℕ):ℝ)≤d := by exact_mod_cast (show d-1-j≤d by omega)
      have hG := (norm_sub_le _ _).trans (add_le_add ((geom_norm_le hT _).trans hJ') ((geom_norm_le hT _).trans hJ))
      rw [norm_mul]
      calc ‖geom T (d-1-j)-geom T j‖*‖geom r j‖≤((d:ℝ)+(d:ℝ))*(d:ℝ) := by
            gcongr
            exact (geom_norm_le hr _).trans hJ
        _=2*(d:ℝ)^2 := by ring
    _=2*(d:ℝ)^3 := by simp [Finset.sum_const,nsmul_eq_mul];ring

lemma far_den_lower {k : ℕ} (hk : 0<k) {t : ℝ} (ht : 0≤t) (ht' : t≤1)
    (hsmall : (1-t)*(k:ℝ)≤1) {w:ℂ} (hw : ‖w‖≤1)
    (hfar : 3/(k:ℝ)≤‖1-w‖) : 2/(k:ℝ)≤‖1-(t:ℂ)*w‖ := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have h := norm_sub_le (1-(t:ℂ)*w) (((1-t:ℝ):ℂ)*w)
  rw [show 1-(t:ℂ)*w-((1-t:ℝ):ℂ)*w=1-w by push_cast;ring,norm_mul,norm_real,Real.norm_of_nonneg (by linarith)] at h
  have hh : (1-t)*‖w‖≤1/(k:ℝ) :=
    (mul_le_of_le_one_right (by linarith) hw).trans ((le_div_iff₀ hkR).mpr hsmall)
  have he : 3/(k:ℝ)=2/(k:ℝ)+1/(k:ℝ):=by ring
  linarith

lemma ratio_near_one {k : ℕ} (hk : 0<k) {t : ℝ} (ht : 0≤t) (ht' : t≤1)
    {w : ℂ} (hw : ‖w‖≤1) (hden : 2/(k:ℝ)≤‖1-(t:ℂ)*w‖) :
    ‖ratio (t:ℂ) w-1‖≤(k:ℝ)*(1-t) := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hM : 1-(t:ℂ)*w≠0 := norm_pos_iff.mp ((show 0<2/(k:ℝ) by positivity).trans_le hden)
  have hN : ‖1+w‖≤2 := (norm_add_le _ _).trans (by rw [norm_one];linarith)
  rw [ratio_sub_one hM,norm_div,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,Real.norm_of_nonpos (by linarith)]
  calc (-(t-1))*‖1+w‖/‖1-(t:ℂ)*w‖≤(1-t)*2/(2/(k:ℝ)) := by
        rw [show -(t-1)=1-t by ring]
        gcongr
    _=(k:ℝ)*(1-t) := by field_simp

/-- Every genuine far-field step has the explicit degree-dependent
O(k(1-t)^2) error, uniformly across the full disk. -/
theorem far_return_error {d k : ℕ} (hd : 0<d) (hk : 0<k) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (hD : (d:ℝ)*((k:ℝ)+1)*(1-t)≤1/2) (hsmall : (1-t)*(k:ℝ)≤1)
    {w : ℂ} (hw : w∈ball (0:ℂ) 1) (hfar : 3/(k:ℝ)≤‖1-w‖) :
    ‖complexDiskReturn d t w-w‖≤4*(d:ℝ)^2*(k:ℝ)*(1-t)^2 := by
  let T : ℂ:=t
  let r := ratio T w
  have hWR : ‖w‖≤1 := (mem_ball_zero_iff.mp hw).le
  have hT : ‖T‖≤1 := by dsimp [T];simpa [norm_real,Real.norm_of_nonneg ht] using ht'.le
  have hr : ‖r‖≤1 := ratio_norm_le_one ht ht'.le hWR
  have hden := far_den_lower hk ht ht'.le hsmall hWR hfar
  have hNear := ratio_near_one hk ht ht'.le hWR hden
  have hTr : ‖T*r‖≤1 := by rw [norm_mul];nlinarith [norm_nonneg T,norm_nonneg r]
  have hNear' : ‖T*r-1‖≤((k:ℝ)+1)*(1-t) := by
    have hEq : T*r-1=T*(r-1)+(T-1) := by ring
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    have hval : ‖T-1‖=1-t := by
      rw [show T-1=((t-1:ℝ):ℂ) by simp [T],norm_real,Real.norm_of_nonpos (by linarith)]
      ring
    rw [norm_mul,hval]
    have h1 := mul_le_mul hT hNear (norm_nonneg _) zero_le_one
    change ‖T‖*‖r-1‖≤1*((k:ℝ)*(1-t)) at h1
    nlinarith
  have hG := geom_near_nat hTr d
  have hG' : ‖den d T r-(d:ℂ)‖≤(d:ℝ)/2 := by
    dsimp [den]
    refine hG.trans ((mul_le_mul_of_nonneg_left hNear' (by positivity)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hD (show 0≤(d:ℝ) by positivity)]
  have hL : (d:ℝ)/2≤‖den d T r‖ := by
    have h := norm_sub_norm_le (d:ℂ) (den d T r)
    rw [Complex.norm_natCast,norm_sub_rev] at h
    linarith
  have hC := coeffSum_norm_le hT hr d
  have hW : ‖1+w‖≤2 := (norm_add_le _ _).trans (by rw [norm_one];linarith)
  have hFP : ‖farCorrection d T w‖≤4*(d:ℝ)^2*(k:ℝ) := by
    unfold farCorrection
    rw [norm_div,norm_mul,norm_div,norm_mul]
    calc ‖w‖*‖1+w‖/‖1-T*w‖*‖coeffSum d T (ratio T w)‖/‖den d T (ratio T w)‖
        ≤1*2/(2/(k:ℝ))*(2*(d:ℝ)^3)/((d:ℝ)/2) := by
          gcongr
      _=4*(d:ℝ)^2*(k:ℝ) := by field_simp;ring
  rw [disk_far_exact hd ht ht' hw,add_sub_cancel_left,norm_mul,norm_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    norm_real,Real.norm_of_nonneg (by linarith)]
  calc (1-t)^2*‖farCorrection d T w‖≤(1-t)^2*(4*(d:ℝ)^2*(k:ℝ)) := by gcongr
    _=4*(d:ℝ)^2*(k:ℝ)*(1-t)^2 := by ring

end
end GeneralMultibrot.SatelliteFarReturnQuantitative
