/- SPDX-License-Identifier: Apache-2.0
Exact agreement of the regularized k-fold parent model with the
actual normalized physical return on the whole open half-plane.
The finite rotation sum, not an asymptotic substitution, is used. -/
module
public import GeneralMultibrot.SatelliteRotatedReturnRegularization

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteDiskReturnFarAnalytic
open GeneralMultibrot.SatelliteRotatedReturnRegularization GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteActualParentReturn
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

def diskPhase (d : ℕ) (ξ : ℂ) (t : ℝ) (w : ℂ) : ℂ := ξ*complexDiskReturn d t w

lemma diskPhase_maps {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    MapsTo (diskPhase d ξ t) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [diskPhase,mem_ball_zero_iff,norm_mul,hξ,one_mul]
  exact mem_ball_zero_iff.mp (complexDiskReturn_maps hd ht ht' hw)

lemma normalized_iter_disk {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    {z : ℂ} (hz : z∈Hp) (j : ℕ) :
    (normalizedReturn d ξ t)^[j] z=toHalfPlane t ((diskPhase d ξ t)^[j] (fromHalfPlane t z)) := by
  have hW := width_from_half_maps ht ht' hz
  induction j with
  | zero => simpa only [Function.iterate_zero_apply] using (width_to_from ht ht' hz).symm
  | succ j ih => 
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    change toHalfPlane t (diskPhase d ξ t (fromHalfPlane t (toHalfPlane t ((diskPhase d ξ t)^[j] (fromHalfPlane t z)))))=_
    rw [width_from_to ht ht' ((diskPhase_maps hd hξ ht ht').iterate j hW)]

/-- Exact first near-critical disk step in the scaled root model. -/
lemma first_disk_step {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) :
    complexDiskReturn d t (fromHalfPlane t z)=start d (t:ℂ) z := by
  have hT : ‖(t:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hZ : ‖chi z‖<1 := mem_ball_zero_iff.mp (chi_mem hz)
  have hDen : 1-(t:ℂ)^d*(chi z)^d≠0 := by
    intro h
    have hN := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,norm_pow,norm_pow] at hN
    have hP := pow_lt_one₀ (norm_nonneg (t:ℂ)) hT hd.ne'
    have hQ := pow_lt_one₀ (norm_nonneg (chi z)) hZ hd.ne'
    nlinarith [pow_nonneg (norm_nonneg (t:ℂ)) d,pow_nonneg (norm_nonneg (chi z)) d]
  have hz' : (scaleWidth t:ℂ)*z∈Hp := by change 0<((scaleWidth t:ℂ)*z).im;simpa [mul_im] using mul_pos (scaleWidth_pos ht ht') hz
  have h := positive_normalized_model hd ht ht' (add_I_ne hz) (add_I_ne hz') (modelDen_ne_on_Hp hd hz) hDen
  have hh := congrArg (fromHalfPlane t) h
  rw [normalizedReturn,one_mul,width_from_to ht ht' (complexDiskReturn_maps hd ht ht' (width_from_half_maps ht ht' hz)),
    ←positiveReg_real,←start_real] at hh
  exact hh

/-- Exact far regularization on every true open-disk point of a
nondegenerate attracting chart. All denominators are verified. -/
lemma disk_far_exact {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    complexDiskReturn d t w=w+(1-(t:ℂ))^2*farCorrection d (t:ℂ) w := by
  have hT : ‖(t:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hwN : ‖w‖<1 := mem_ball_zero_iff.mp hw
  have hM : 1-(t:ℂ)*w≠0 := by
    intro h;have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul] at hn;nlinarith [norm_nonneg (t:ℂ),norm_nonneg w]
  have hr : ratio (t:ℂ) w= -m (t:ℂ) w := by unfold ratio m;rw [show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp];ring
  have hrN : ‖ratio (t:ℂ) w‖<1 := by rw [hr,norm_neg];exact mem_ball_zero_iff.mp (m_maps hT hw)
  have hD : 1-(t:ℂ)^d*(ratio (t:ℂ) w)^d≠0 := by
    intro h;have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,norm_pow,norm_pow] at hn
    have hP := pow_lt_one₀ (norm_nonneg (t:ℂ)) hT hd.ne'
    have hQ := pow_lt_one₀ (norm_nonneg (ratio (t:ℂ) w)) hrN hd.ne'
    nlinarith [pow_nonneg (norm_nonneg (t:ℂ)) d,pow_nonneg (norm_nonneg (ratio (t:ℂ) w)) d]
  have hC : den d (t:ℂ) (ratio (t:ℂ) w)≠0 := by
    intro h;apply hD;rw [den_factor,h,mul_zero]
  exact disk_return_regularized hM hC hD

/-- Every term of the analytic finite rotation sum is the actual
positive-parameter disk iterate. -/
lemma actual_rotWalk {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1) {t : ℝ}
    (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) (j : ℕ) :
    rotWalk d ξ j (t:ℂ) z=(diskPhase d ξ t)^[j+1] (fromHalfPlane t z) := by
  induction j with
  | zero => rw [rotWalk_zero,←first_disk_step hd ht ht' hz,zero_add,Function.iterate_one,diskPhase]
  | succ j ih => 
    rw [rotWalk_succ,ih]
    let w := (diskPhase d ξ t)^[j+1] (fromHalfPlane t z)
    rw [show (diskPhase d ξ t)^[j+1+1] (fromHalfPlane t z)=diskPhase d ξ t w from Function.iterate_succ_apply' _ _ _]
    change ξ*(w+(1-(t:ℂ))^2*farCorrection d (t:ℂ) w)=diskPhase d ξ t w
    have hBw : (diskPhase d ξ t)^[j+1] (fromHalfPlane t z)∈ball (0:ℂ) 1 :=
      (diskPhase_maps hd hξ ht ht').iterate _ (width_from_half_maps ht ht' hz)
    rw [←disk_far_exact hd ht ht' hBw]
    rfl

/-- The actual k-fold positive-parameter normalized parent return
is exactly its joint rational regularization, for every upper-half-plane
input. Thus the checked analytic extension is the true return. -/
theorem actual_parent_regularized {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) :
    (normalizedReturn d ξ t)^[k] z=parentReg d k ξ (t:ℂ) z := by
  have hξn : ‖ξ‖=1 := hξ.norm'_eq_one (by omega)
  let T : ℂ:=t
  let w := rotWalk d ξ (k-1) T z
  let u := start d T z
  let E := err d ξ (k-1) T z
  have hW : w=(diskPhase d ξ t)^[k] (fromHalfPlane t z) := by
    dsimp [w,T];rw [actual_rotWalk hd hξn ht ht' hz,show k-1+1=k by omega]
  have hwB : w∈ball (0:ℂ) 1 := by rw [hW];exact (diskPhase_maps hd hξn ht ht').iterate _ (width_from_half_maps ht ht' hz)
  have huB : u∈ball (0:ℂ) 1 := by
    dsimp [u,T];rw [←first_disk_step hd ht ht' hz]
    exact complexDiskReturn_maps hd ht ht' (width_from_half_maps ht ht' hz)
  have hwEq : w=u+(1-T)^2*E := by
    dsimp only [w,rotWalk,u,E];rw [show k-1+1=k by omega,hξ.pow_eq_one,one_mul]
  have huH : positiveReg d T z∈Hp := by
    dsimp only [u,T] at huB
    have hh := width_to_half_maps ht ht' huB
    rw [←first_disk_step hd ht ht' hz] at hh
    have he : normalizedReturn d 1 t z=toHalfPlane t (complexDiskReturn d t (fromHalfPlane t z)) := by simp [normalizedReturn]
    have hDen : 1-(t:ℂ)^d*(chi z)^d≠0 := by
      intro h;have hn:=congrArg norm (sub_eq_zero.mp h)
      rw [norm_one,norm_mul,norm_pow,norm_pow] at hn
      have hP := pow_lt_one₀ (norm_nonneg (t:ℂ)) (show ‖(t:ℂ)‖<1 by simpa [norm_real,Real.norm_of_nonneg ht] using ht') hd.ne'
      have hQ := pow_lt_one₀ (norm_nonneg (chi z)) (mem_ball_zero_iff.mp (chi_mem hz)) hd.ne'
      nlinarith [pow_nonneg (norm_nonneg (t:ℂ)) d,pow_nonneg (norm_nonneg (chi z)) d]
    have hz' : (scaleWidth t:ℂ)*z∈Hp := by change 0<((scaleWidth t:ℂ)*z).im;simpa [mul_im] using mul_pos (scaleWidth_pos ht ht') hz
    rw [←he,positive_normalized_model hd ht ht' (add_I_ne hz) (add_I_ne hz') (modelDen_ne_on_Hp hd hz) hDen,←positiveReg_real] at hh
    exact hh
  have huTo : toHalfPlane t u=positiveReg d T z := by dsimp [u,T];rw [start_real,width_to_from ht ht' huH]
  have hq : (scaleWidth t:ℂ)≠0 := by exact_mod_cast (scaleWidth_pos ht ht').ne'
  have hwDen : 1+w≠0 := by
    intro h;have he : w=-1 := by linear_combination h
    rw [he,mem_ball_zero_iff,norm_neg,norm_one] at hwB;exact (lt_irrefl _) hwB
  have huDen : 1+u≠0 := by
    intro h;have he : u=-1 := by linear_combination h
    rw [he,mem_ball_zero_iff,norm_neg,norm_one] at huB;exact (lt_irrefl _) huB
  have hDiff : toHalfPlane t w-toHalfPlane t u= -2*I*(w-u)/((1+w)*(1+u)*(scaleWidth t:ℂ)) := by
    unfold toHalfPlane cay
    rw [←sub_eq_add_neg,sub_neg_eq_add,←sub_eq_add_neg,sub_neg_eq_add]
    field_simp [hq,huDen,hwDen]
    ring
  have hT : (1+T)≠0 := by dsimp [T];exact_mod_cast (show 1+t≠0 by linarith)
  have hq1 : (scaleWidth t:ℂ)*(1+T)=1-T := by
    dsimp [T];unfold scaleWidth;push_cast;exact div_mul_cancel₀ _ hT
  have hscaled : (1-T)^2/(scaleWidth t:ℂ)=(1-T)*(1+T) := by
    apply (div_eq_iff hq).2;linear_combination -(1-T)*hq1
  rw [normalized_iter_disk hd hξn ht ht' hz,←hW]
  calc
    toHalfPlane t w = toHalfPlane t u + (toHalfPlane t w-toHalfPlane t u) := by ring
    _ = positiveReg d T z-2*I*(1-T)*(1+T)*E/((1+w)*(1+u)) := by
      rw [hDiff,huTo,show w-u=(1-T)^2*E by rw [hwEq];ring]
      have hterm : -2*I*((1-T)^2*E)/(((1+w)*(1+u))*(scaleWidth t:ℂ))=
          -2*I*((1-T)^2/(scaleWidth t:ℂ))*E/((1+w)*(1+u)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv];ring
      rw [hterm,hscaled]
      ring
    _ = parentReg d k ξ (t:ℂ) z := rfl

end
end GeneralMultibrot.SatelliteActualParentReturn
