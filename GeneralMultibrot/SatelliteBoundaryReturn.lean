/- SPDX-License-Identifier: Apache-2.0
True finite real boundary marks of the physical normalized disk
returns. The entire parent k-return is evaluated in the disk before
taking the real boundary chart (no invalid evaluation at infinity). -/
module
public import GeneralMultibrot.SatelliteActualParentReturn
public import GeneralMultibrot.SatelliteHalfPlaneAccessDistinct

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteDiskReturnFarAnalytic
open GeneralMultibrot.SatelliteRotatedReturnRegularization GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteHalfPlaneAccessDistinct GeneralMultibrot.SatelliteRealOrbitCompactness
namespace GeneralMultibrot.SatelliteBoundaryReturn
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000

lemma real_add_I_ne {z : ℂ} (hz : z.im=0) : z+I≠0 := chi_den_nonzero hz.ge

lemma fromHP_real_sphere (t : ℝ) {z : ℂ} (hz : z.im=0) :
    ‖fromHalfPlane t z‖=1 := by
  have hreal : (((scaleWidth t:ℝ):ℂ)*z).im=0 := by simp [mul_im,hz]
  simpa [fromHalfPlane,mem_sphere_zero_iff_norm] using chi_real_sphere hreal

lemma fromHP_real_den {t : ℝ} {z : ℂ} (hz : z.im=0) : (scaleWidth t:ℂ)*z+I≠0 :=
  real_add_I_ne (by simp [mul_im,hz])

lemma norm_ne_prod_one {a b : ℂ} (ha : ‖a‖<1) (hb : ‖b‖≤1) : 1-a*b≠0 := by
  intro h
  have hN := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul] at hN
  nlinarith [norm_nonneg a,norm_nonneg b]

lemma ratio_unit {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : ‖w‖=1) :
    ‖ratio (t:ℂ) w‖=1 := by
  have htn : ‖(t:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hden := norm_ne_prod_one htn hw.le
  have hwS : normSq w=1 := by rw [←Complex.sq_norm,hw];norm_num
  have hnorm : normSq ((t:ℂ)-w)=normSq (1-(t:ℂ)*w) := by
    simp [Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im] at hwS ⊢
    nlinarith [congrArg (fun x:ℝ=>t^2*x) hwS]
  have he : ‖(t:ℂ)-w‖=‖1-(t:ℂ)*w‖ := by rw [Complex.norm_def,Complex.norm_def,hnorm]
  rw [ratio,norm_div,he,div_self (norm_ne_zero_iff.mpr hden)]

lemma diskReturn_unit {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    {w : ℂ} (hw : ‖w‖=1) : ‖complexDiskReturn d t w‖=1 := by
  have hT : 0≤t^d := pow_nonneg ht _
  have hT' : t^d<1 := pow_lt_one₀ ht ht' hd.ne'
  have hr := ratio_unit ht ht' hw
  have hr' : ‖(ratio (t:ℂ) w)^d‖=1 := by rw [norm_pow,hr,one_pow]
  have h:=ratio_unit hT hT' hr'
  rw [Complex.ofReal_pow] at h
  exact h

lemma diskPhase_unit {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξn : ‖ξ‖=1)
    {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : ‖w‖=1) :
    ‖diskPhase d ξ t w‖=1 := by rw [diskPhase,norm_mul,hξn,diskReturn_unit hd ht ht' hw,one_mul]

lemma diskPhase_iter_unit {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξn : ‖ξ‖=1)
    {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : ‖w‖=1) (j : ℕ) :
    ‖(diskPhase d ξ t)^[j] w‖=1 := by
  induction j with
  | zero=>exact hw
  | succ j ih=>rw [Function.iterate_succ_apply'];exact diskPhase_unit hd hξn ht ht' ih

lemma cay_im_unit {w : ℂ} (hw : ‖w‖=1) : (cay w).im=0 := by
  by_cases hw' : w=1
  · simp [hw',cay]
  · have hwS : normSq w=1 := by rw [←Complex.sq_norm,hw];norm_num
    have hden : normSq (1-w)≠0 := by simp [sub_ne_zero.mpr (Ne.symm hw')]
    rw [cay,div_im,←sub_div]
    apply div_eq_zero_iff.mpr
    left
    simp [normSq_apply] at hwS ⊢
    nlinarith

lemma toHP_unit_real (t : ℝ) {w : ℂ} (hw : ‖w‖=1) : (toHalfPlane t w).im=0 := by
  unfold toHalfPlane
  rw [div_ofReal_im,cay_im_unit (by simpa using hw),zero_div]

lemma chi_nonone {z : ℂ} (hz : z+I≠0) : chi z≠1 := by
  intro he
  have h:= (div_eq_iff hz).mp he
  have hi:=congrArg im h
  simp at hi
  linarith

lemma cay_chi_finite {z : ℂ} (hz : z+I≠0) : cay (chi z)=z := by
  have h : 1-chi z≠0 := sub_ne_zero.mpr (chi_nonone hz).symm
  rw [cay,div_eq_iff h,chi]
  field_simp [hz];ring

lemma chi_cay_finite {w : ℂ} (hw : 1-w≠0) : chi (cay w)=w := by
  have h : cay w+I=2*I/(1-w) := by unfold cay;field_simp [hw];ring
  have h' : cay w+I≠0 := by rw [h];exact div_ne_zero (by simp) hw
  rw [chi,div_eq_iff h',cay]
  field_simp [hw]
  ring

lemma fromHP_real_ne_negone (t : ℝ) {z : ℂ} (hz : z.im=0) : fromHalfPlane t z≠-1 := by
  unfold fromHalfPlane
  intro he
  exact chi_nonone (fromHP_real_den hz) (neg_injective he)

lemma to_from_real {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z.im=0) :
    toHalfPlane t (fromHalfPlane t z)=z := by
  unfold toHalfPlane fromHalfPlane
  rw [neg_neg,cay_chi_finite (fromHP_real_den hz),mul_div_cancel_left₀ _ (by exact_mod_cast (scaleWidth_pos ht ht').ne')]

lemma from_to_finite_unit {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : w≠-1) :
    fromHalfPlane t (toHalfPlane t w)=w := by
  have hq : (scaleWidth t:ℂ)≠0 := by exact_mod_cast (scaleWidth_pos ht ht').ne'
  have hw' : 1-(-w)≠0 := by intro he;apply hw;linear_combination he
  unfold fromHalfPlane toHalfPlane
  rw [mul_div_left_comm,div_self hq,mul_one,chi_cay_finite hw',neg_neg]

lemma chi_pow_ne_one {d : ℕ} {z : ℂ} (hz : z+I≠0) (hPole : (modelDen d).eval z≠0) :
    (chi z)^d≠1 := by
  intro he
  unfold chi at he
  rw [div_pow] at he
  have hh := (div_eq_iff (pow_ne_zero d hz)).mp he
  apply hPole
  rw [modelDen_eval]
  linear_combination -hh

/-- The finite real nonpole model sends a genuine boundary mark to a
finite boundary mark. For a pole the disk image is exactly -1. -/
theorem positive_disk_pole_iff {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    {z : ℂ} (hz : z.im=0) :
    complexDiskReturn d t (fromHalfPlane t z)=-1 ↔ (modelDen d).eval z=0 := by
  let T : ℂ:=t
  let r : ℂ:=(chi z)^d
  have hχ : ‖chi z‖=1 := mem_sphere_zero_iff_norm.mp (chi_real_sphere hz)
  have hr : ‖r‖=1 := by dsimp [r];rw [norm_pow,hχ,one_pow]
  have hT : ‖T‖<1 := by dsimp [T];simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hTd : ‖T^d‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hT hd.ne'
  have hDen := norm_ne_prod_one hTd hr.le
  have hPlus : 1+T^d≠0 := by
    dsimp [T]
    exact_mod_cast (show 1+t^d≠0 by positivity)
  unfold complexDiskReturn
  rw [critical_ratio_fromHalfPlane ht ht' (real_add_I_ne hz) (fromHP_real_den hz)]
  change (T^d-r)/(1-T^d*r)=-1 ↔ _
  rw [div_eq_iff hDen]
  have he : T^d-r= -1*(1-T^d*r) ↔ (1+T^d)*(1-r)=0 := by
    constructor <;> intro h <;> linear_combination h
  rw [he,mul_eq_zero,or_iff_right hPlus,sub_eq_zero,eq_comm,show r=(chi z)^d from rfl,chi,div_pow,
    div_eq_iff (pow_ne_zero d (real_add_I_ne hz)),modelDen_eval]
  constructor <;> intro h <;> linear_combination -h

theorem positive_finite_real_return {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    {z : ℂ} (hz : z.im=0) (hPole : (modelDen d).eval z≠0) :
    complexDiskReturn d t (fromHalfPlane t z)=fromHalfPlane t (positiveReg d (t:ℂ) z) := by
  have htN : ‖(t:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hT : ‖(t:ℂ)^d‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) htN hd.ne'
  have hR : ‖(chi z)^d‖=1 := by rw [norm_pow,mem_sphere_zero_iff_norm.mp (chi_real_sphere hz),one_pow]
  have h := positive_normalized_model hd ht ht' (real_add_I_ne hz) (fromHP_real_den hz) hPole (norm_ne_prod_one hT hR.le)
  rw [←positiveReg_real,normalizedReturn,one_mul] at h
  rw [←h,from_to_finite_unit ht ht' (fun e=>
    hPole ((positive_disk_pole_iff hd ht ht' hz).mp e))]

/-- Exact far regularization holds on finite disk boundary marks too. -/
lemma disk_far_exact_unit {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : ‖w‖=1) :
    complexDiskReturn d t w=w+(1-(t:ℂ))^2*farCorrection d (t:ℂ) w := by
  have hT : ‖(t:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hM := norm_ne_prod_one hT hw.le
  have hr := ratio_unit ht ht' hw
  have hTd : ‖(t:ℂ)^d‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hT hd.ne'
  have hrd : ‖(ratio (t:ℂ) w)^d‖=1 := by rw [norm_pow,hr,one_pow]
  have hD := norm_ne_prod_one hTd hrd.le
  have hC : den d (t:ℂ) (ratio (t:ℂ) w)≠0 := by
    intro h;apply hD;rw [den_factor,h,mul_zero]
  exact disk_return_regularized hM hC hD

lemma actual_rotWalk_real {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1) {t : ℝ}
    (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z.im=0) (hPole : (modelDen d).eval z≠0) (j : ℕ) :
    rotWalk d ξ j (t:ℂ) z=(diskPhase d ξ t)^[j+1] (fromHalfPlane t z) := by
  induction j with
  | zero=>rw [rotWalk_zero,start_real,←positive_finite_real_return hd ht ht' hz hPole,Function.iterate_one,diskPhase]
  | succ j ih=>
    rw [rotWalk_succ,ih]
    let w := (diskPhase d ξ t)^[j+1] (fromHalfPlane t z)
    rw [show (diskPhase d ξ t)^[j+1+1] (fromHalfPlane t z)=diskPhase d ξ t w from Function.iterate_succ_apply' _ _ _]
    change ξ*(w+(1-(t:ℂ))^2*farCorrection d (t:ℂ) w)=diskPhase d ξ t w
    have hw : ‖w‖=1 := diskPhase_iter_unit hd hξ ht ht' (fromHP_real_sphere t hz) _
    rw [←disk_far_exact_unit hd ht ht' hw]
    rfl

/-- The regularized analytic parent k-return agrees with the actual
finite boundary model whenever its final disk mark is not infinity. -/
theorem parent_regularized_real {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ k) {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z.im=0)
    (hPole : (modelDen d).eval z≠0) (hFin : rotWalk d ξ (k-1) (t:ℂ) z≠-1) :
    (parentReg d k ξ (t:ℂ) z).im=0 := by
  have hξn : ‖ξ‖=1 := hξ.norm'_eq_one (by omega)
  let T : ℂ:=t
  let w := rotWalk d ξ (k-1) T z
  let u := start d T z
  let E := err d ξ (k-1) T z
  have hwN : ‖w‖=1 := by
    dsimp [w,T];rw [actual_rotWalk_real hd hξn ht ht' hz hPole]
    exact diskPhase_iter_unit hd hξn ht ht' (fromHP_real_sphere t hz) _
  have hwEq : w=u+(1-T)^2*E := by
    dsimp only [w,rotWalk,u,E];rw [show k-1+1=k by omega,hξ.pow_eq_one,one_mul]
  have huR : (positiveReg d T z).im=0 := by dsimp [T];rw [positiveReg_real];exact scaledRoot_real d _ hz
  have huTo : toHalfPlane t u=positiveReg d T z := by dsimp [u,T];rw [start_real,to_from_real ht ht' huR]
  have hq : (scaleWidth t:ℂ)≠0 := by exact_mod_cast (scaleWidth_pos ht ht').ne'
  have hwDen : 1+w≠0 := by intro h;apply hFin;change w=-1;linear_combination h
  have huDen : 1+u≠0 := by
    intro h
    apply fromHP_real_ne_negone t huR
    rw [←start_real]
    change u=-1
    linear_combination h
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
  have he : toHalfPlane t w=parentReg d k ξ T z := by
    calc
      toHalfPlane t w=toHalfPlane t u+(toHalfPlane t w-toHalfPlane t u) := by ring
      _=positiveReg d T z-2*I*(1-T)*(1+T)*E/((1+w)*(1+u)) := by
        rw [hDiff,huTo,show w-u=(1-T)^2*E by rw [hwEq];ring]
        have hterm : -2*I*((1-T)^2*E)/(((1+w)*(1+u))*(scaleWidth t:ℂ))=
            -2*I*((1-T)^2/(scaleWidth t:ℂ))*E/((1+w)*(1+u)) := by
          rw [div_mul_eq_div_div,div_eq_mul_inv,div_eq_mul_inv];ring
        rw [hterm,hscaled];ring
      _=parentReg d k ξ T z:=rfl
  rw [←he]
  exact toHP_unit_real t hwN

end
end GeneralMultibrot.SatelliteBoundaryReturn
