/- SPDX-License-Identifier: Apache-2.0
Exact degree-d positive-side normalized half-plane return and the
unit-circle-preserving parent return coordinates, including scalar
limit at t=1. No asymptotic model is substituted for a finite map. -/
module
public import GeneralMultibrot.SatelliteComplexDiskNormalization
public import GeneralMultibrot.SatelliteRealOrbitLimit

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteComplexDiskNormalization
open GeneralMultibrot.SatelliteRealOrbitCompactness GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def scaleWidth (t : ℝ) : ℝ := (1-t)/(1+t)

def positiveScale (d : ℕ) (t : ℝ) : ℝ := (1+t)*(∑ j∈range d,t^j)/((d:ℝ)*(1+t^d))

def fromHalfPlane (t : ℝ) (z : ℂ) : ℂ := -chi ((scaleWidth t:ℂ)*z)

def toHalfPlane (t : ℝ) (w : ℂ) : ℂ := cay (-w)/(scaleWidth t:ℂ)

def normalizedReturn (d : ℕ) (ξ : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  toHalfPlane t (ξ*complexDiskReturn d t (fromHalfPlane t z))

lemma scaleWidth_pos {t : ℝ} (ht : 0≤t) (ht' : t<1) : 0<scaleWidth t := by
  unfold scaleWidth;positivity

lemma positiveScale_one {d : ℕ} (hd : 0<d) : positiveScale d 1=1 := by
  unfold positiveScale
  simp
  field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne']

lemma positiveScale_continuousAt_one {d : ℕ} (hd : 0<d) : ContinuousAt (positiveScale d) 1 := by
  unfold positiveScale
  have h : (d:ℝ)*(1+(1:ℝ)^d)≠0 := by positivity
  fun_prop (disch := assumption)

lemma positiveScale_le_one {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t≤1) : positiveScale d t≤1 := by
  have hDen : 0<(d:ℝ)*(1+t^d) := by positivity
  unfold positiveScale;rw [div_le_iff₀ hDen,one_mul]
  have hsum : (∑ j∈range d,t^(d-j))=∑ j∈range d,t^(j+1) := by
    rw [←sum_range_reflect (f:=fun j:ℕ => t^(j+1)) d]
    apply sum_congr rfl;intro j hj
    congr 1;have := mem_range.mp hj;omega
  have hpair : (∑ j∈range d,(t^j+t^(d-j)))≤∑ j∈range d,((1:ℝ)+t^d) := by
    apply sum_le_sum;intro j hj
    have hj' := (mem_range.mp hj).le
    -- the exponents pair to d, preserving every term
    have h : 0≤(1-t^j)*(1-t^(d-j)) := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht ht')) (sub_nonneg.mpr (pow_le_one₀ ht ht'))
    have hp : t^j*t^(d-j)=t^d := by rw [←pow_add,Nat.add_sub_of_le hj']
    nlinarith
  rw [sum_add_distrib,hsum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hpair
  rw [add_mul,one_mul,mul_sum]
  have he : (∑ j∈range d,t*t^j)=∑ j∈range d,t^(j+1) := by
    apply sum_congr rfl;intro j hj;rw [pow_succ,mul_comm]
  rw [he]
  exact hpair

lemma scale_identity {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) :
    scaleWidth t*positiveScale d t=(1-t^d)/((d:ℝ)*(1+t^d)) := by
  have hT : 1+t≠0 := by linarith
  have hG := geom_sum_mul_neg t d
  unfold scaleWidth positiveScale
  rw [←hG]
  field_simp [hT,show (d:ℝ)≠0 by exact_mod_cast hd.ne',show 1+t^d≠0 by positivity]

lemma width_from_half_maps {t : ℝ} (ht : 0≤t) (ht' : t<1) : MapsTo (fromHalfPlane t) Hp (ball (0:ℂ) 1) := by
  intro z hz
  have h : (scaleWidth t:ℂ)*z∈Hp := by
    change 0<((scaleWidth t:ℂ)*z).im
    simpa [mul_im] using mul_pos (scaleWidth_pos ht ht') hz
  simpa [fromHalfPlane,mem_ball_zero_iff] using chi_mem h

lemma width_to_half_maps {t : ℝ} (ht : 0≤t) (ht' : t<1) : MapsTo (toHalfPlane t) (ball (0:ℂ) 1) Hp := by
  intro w hw
  have hn : -w∈ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff] using hw
  have h := cay_mem hn
  change 0<(cay (-w)/(scaleWidth t:ℂ)).im
  rw [div_ofReal_im]
  exact div_pos h (scaleWidth_pos ht ht')

lemma width_to_from {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) : toHalfPlane t (fromHalfPlane t z)=z := by
  have h : (scaleWidth t:ℂ)*z∈Hp := by change 0<((scaleWidth t:ℂ)*z).im;simpa [mul_im] using mul_pos (scaleWidth_pos ht ht') hz
  unfold toHalfPlane fromHalfPlane
  rw [neg_neg,cay_chi h,mul_div_cancel_left₀ _ (by exact_mod_cast (scaleWidth_pos ht ht').ne')]

lemma width_from_to {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : w∈ball (0:ℂ) 1) : fromHalfPlane t (toHalfPlane t w)=w := by
  have hn : -w∈ball (0:ℂ) 1 := by simpa [mem_ball_zero_iff] using hw
  have hq : (scaleWidth t:ℂ)≠0 := by exact_mod_cast (scaleWidth_pos ht ht').ne'
  unfold fromHalfPlane toHalfPlane
  rw [mul_div_left_comm,div_self hq,mul_one,chi_cay hn,neg_neg]

lemma fromHalfPlane_I {t : ℝ} (ht : 0≤t) : fromHalfPlane t I=(t:ℂ) := by
  have hT : (1:ℂ)+(t:ℂ)≠0 := by exact_mod_cast (show 1+t≠0 by linarith)
  unfold fromHalfPlane scaleWidth chi
  push_cast
  field_simp [hT,I_ne_zero]
  ring

/-- The normalized disk return is genuinely a disk self-map. -/
lemma complexDiskReturn_maps {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    MapsTo (complexDiskReturn d t) (ball 0 1) (ball 0 1) := by
  intro w hw
  have hT : ‖(t:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  let r : ℂ := ((t:ℂ)-w)/(1-(t:ℂ)*w)
  have hr : r∈ball (0:ℂ) 1 := by
    have h := m_maps hT hw
    have he : r= -m (t:ℂ) w := by unfold r m;rw [show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp];ring
    rw [he];simpa [mem_ball_zero_iff] using h
  have hTd : ‖((t:ℂ)^d)‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hT hd.ne'
  have hrd : r^d∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hr) hd.ne')
  have h := m_maps hTd hrd
  have he : complexDiskReturn d t w= -m ((t:ℂ)^d) (r^d) := by
    change ((t:ℂ)^d-r^d)/(1-(t:ℂ)^d*r^d)= -m ((t:ℂ)^d) (r^d)
    unfold m;rw [map_pow,show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp];ring
  rw [he];simpa [mem_ball_zero_iff] using h

lemma normalizedReturn_maps {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    MapsTo (normalizedReturn d ξ t) Hp Hp := by
  intro z hz
  apply width_to_half_maps ht ht'
  rw [mem_ball_zero_iff,norm_mul,hξ,one_mul]
  exact mem_ball_zero_iff.mp (complexDiskReturn_maps hd ht ht' (width_from_half_maps ht ht' hz))

/-- Exact rational critical-coordinate identity at every upper
half-plane point (and later every finite nonpole real boundary mark). -/
theorem critical_ratio_fromHalfPlane {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ}
    (hz : z+I≠0) (hM : (scaleWidth t:ℂ)*z+I≠0) :
    ((t:ℂ)-fromHalfPlane t z)/(1-(t:ℂ)*fromHalfPlane t z)=chi z := by
  let T : ℂ:=t
  let q : ℂ:=scaleWidth t
  have hT : 1+T≠0 := by dsimp [T];exact_mod_cast (show 1+t≠0 by linarith)
  have hT' : 1-T≠0 := by dsimp [T];exact_mod_cast (show 1-t≠0 by linarith)
  have hq : q*(1+T)=1-T := by
    change ((scaleWidth t:ℝ):ℂ)*(1+(t:ℂ))=1-(t:ℂ)
    unfold scaleWidth;push_cast;exact div_mul_cancel₀ _ hT
  have hM' : q*z+I≠0 := hM
  have hW : fromHalfPlane t z=(I-q*z)/(q*z+I) := by unfold fromHalfPlane chi;change -((q*z-I)/(q*z+I))=_;ring
  have hNum : T-fromHalfPlane t z=(1-T)*(z-I)/(q*z+I) := by
    rw [hW];field_simp [hM']
    linear_combination z*hq
  have hDen : 1-T*fromHalfPlane t z=(1-T)*(z+I)/(q*z+I) := by
    rw [hW];field_simp [hM']
    linear_combination z*hq
  change (T-fromHalfPlane t z)/(1-T*fromHalfPlane t z)=chi z
  rw [hNum,hDen]
  unfold chi
  rw [div_div_div_cancel_right₀ hM',mul_div_mul_left _ _ hT']

/-- Exact Cayley transform of the d-th power in the finite nonpole
root model. -/
lemma cay_pow_chi {d : ℕ} (hd : 0<d) {z : ℂ} (hz : z+I≠0) (hPole : (modelDen d).eval z≠0) :
    (d:ℂ)*cay ((chi z)^d)=rootHalfPlaneModel d z := by
  unfold cay chi rootHalfPlaneModel
  rw [div_pow]
  have hP : (z+I)^d≠0 := pow_ne_zero _ hz
  have hD : (z+I)^d-(z-I)^d≠0 := by rwa [modelDen_eval] at hPole
  have he₁ : 1+(z-I)^d/(z+I)^d=((z+I)^d+(z-I)^d)/(z+I)^d := by field_simp [hP]
  have he₂ : 1-(z-I)^d/(z+I)^d=((z+I)^d-(z-I)^d)/(z+I)^d := by field_simp [hP]
  rw [he₁,he₂]
  have hQ : ((z+I)^d-(z-I)^d)/(z+I)^d≠0 := div_ne_zero hD hP
  field_simp [hP,hD,hQ]
  <;> ring

/-- At every finite nonpole mark on the positive side the normalized
return is exactly the scalar degree-d parabolic model. This equality
is not only a limiting approximation. -/
theorem positive_normalized_model {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ}
    (hz : z+I≠0) (hM : (scaleWidth t:ℂ)*z+I≠0) (hPole : (modelDen d).eval z≠0)
    (hDen : 1-(t:ℂ)^d*(chi z)^d≠0) : normalizedReturn d 1 t z=scaledRoot d (positiveScale d t) z := by
  let T : ℂ:=t
  let r : ℂ:=(chi z)^d
  let a : ℂ:=T^d
  have hq : (scaleWidth t:ℂ)≠0 := by exact_mod_cast (scaleWidth_pos ht ht').ne'
  have ha : 1+a≠0 := by dsimp [a,T];exact_mod_cast (show 1+t^d≠0 by positivity)
  have hr : 1-r≠0 := by
    change 1-(chi z)^d≠0
    unfold chi;rw [div_pow]
    intro he
    have hP : (z+I)^d≠0 := pow_ne_zero _ hz
    field_simp [hP] at he
    exact hPole (by rw [modelDen_eval];linear_combination he)
  have hStep : complexDiskReturn d t (fromHalfPlane t z)=(a-r)/(1-a*r) := by
    unfold complexDiskReturn
    rw [critical_ratio_fromHalfPlane ht ht' hz hM]
  have hDen' : 1-a*r≠0 := hDen
  have hPsum : 1+(a-r)/(1-a*r)=(1+a)*(1-r)/(1-a*r) := by field_simp [hDen'];ring
  have hPdiff : 1-(a-r)/(1-a*r)=(1-a)*(1+r)/(1-a*r) := by field_simp [hDen'];ring
  rw [normalizedReturn,one_mul,hStep,toHalfPlane,cay,←sub_eq_add_neg,sub_neg_eq_add,hPdiff,hPsum,←mul_div_assoc,div_div_div_cancel_right₀ hDen']
  have he : I*((1-a)*(1+r))/((1+a)*(1-r))=((1-a)/(1+a))*(cay r) := by
    unfold cay;field_simp [ha,hr] <;> ring
  rw [he]
  have hsd : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hsc : (scaleWidth t:ℂ)*(positiveScale d t:ℂ)= (1-a)/((d:ℂ)*(1+a)) := by
    have h := congrArg Complex.ofReal (scale_identity hd ht)
    push_cast at h;simpa [a,T] using h
  have hC := cay_pow_chi hd hz hPole
  change (d:ℂ)*cay r=rootHalfPlaneModel d z at hC
  rw [scaledRoot,←hC]
  apply (div_eq_iff hq).2
  rw [show (1-a)/(1+a)=((scaleWidth t:ℂ)*(positiveScale d t:ℂ))*(d:ℂ) by rw [hsc];field_simp [ha,hsd]]
  ring

end
end GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
