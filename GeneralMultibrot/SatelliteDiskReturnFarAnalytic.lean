/- SPDX-License-Identifier: Apache-2.0
Exact second-order regularization away from the near-critical unit
mark. For the true fixed-center degree-d disk return F_t, F_t(w)-w is
(1-t)^2 times a rational function analytic near t=1,w≠1. This is the
key nontrivial higher-degree replacement for the quadratic formula. -/
module
public import GeneralMultibrot.SatelliteComplexDiskNormalization

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.SatelliteComplexDiskNormalization
namespace GeneralMultibrot.SatelliteDiskReturnFarAnalytic
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def geom (T : ℂ) (n : ℕ) : ℂ := ∑ j∈range n,T^j

def ratio (T w : ℂ) : ℂ := (T-w)/(1-T*w)

def num (d : ℕ) (T r : ℂ) : ℂ := ∑ j∈range d,T^(d-1-j)*r^j

def den (d : ℕ) (T r : ℂ) : ℂ := geom (T*r) d

def coeffSum (d : ℕ) (T r : ℂ) : ℂ :=
  ∑ j∈range d,(geom T (d-1-j)-geom T j)*geom r j

def farCorrection (d : ℕ) (T w : ℂ) : ℂ :=
  w*(1+w)/(1-T*w)*coeffSum d T (ratio T w)/den d T (ratio T w)

lemma geom_pow_sub (T : ℂ) (n : ℕ) : T^n-1=(T-1)*geom T n := by
  rw [geom,mul_comm,geom_sum_mul]

lemma num_den_diff (d : ℕ) (T r : ℂ) : num d T r-den d T r=(T-1)*(r-1)*coeffSum d T r := by
  have hcancel : ∑ j∈range d,(T^(d-1-j)-T^j)=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_range_reflect (f:=fun j:ℕ => T^j),sub_self]
  have h1 : num d T r-den d T r=∑ j∈range d,(T^(d-1-j)-T^j)*r^j := by
    unfold num den geom
    rw [←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j hj;rw [mul_pow];ring
  have h2 : (∑ j∈range d,(T^(d-1-j)-T^j)*r^j)=∑ j∈range d,(T^(d-1-j)-T^j)*(r^j-1) := by
    have he : (∑ j∈range d,(T^(d-1-j)-T^j)*(r^j-1))=
        (∑ j∈range d,(T^(d-1-j)-T^j)*r^j)-(∑ j∈range d,(T^(d-1-j)-T^j)) := by
      rw [←sum_sub_distrib];apply sum_congr rfl;intro j hj;ring
    rw [he,hcancel,sub_zero]
  rw [h1,h2,coeffSum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have he : T^(d-1-j)-T^j=(T-1)*(geom T (d-1-j)-geom T j) := by
    linear_combination geom_pow_sub T (d-1-j)-geom_pow_sub T j
  rw [he,geom_pow_sub r j]
  ring

lemma ratio_sub_one {T w : ℂ} (h : 1-T*w≠0) : ratio T w-1=(T-1)*(1+w)/(1-T*w) := by
  unfold ratio;field_simp [h];ring

lemma ratio_cancel {T w : ℂ} (h : 1-T*w≠0) : T-ratio T w=w*(1-T*ratio T w) := by
  unfold ratio;field_simp [h];ring

lemma num_factor (d : ℕ) (T r : ℂ) : T^d-r^d=(T-r)*num d T r := by
  have h := geom_sum₂_mul r T d
  unfold num
  have he : (∑ j∈range d,r^j*T^(d-1-j))=∑ j∈range d,T^(d-1-j)*r^j := by
    apply sum_congr rfl;intro j hj;ring
  rw [he] at h
  linear_combination h

lemma den_factor (d : ℕ) (T r : ℂ) : 1-T^d*r^d=(1-T*r)*den d T r := by
  unfold den geom
  rw [←mul_pow]
  exact (geom_sum_mul_neg (T*r) d).symm.trans (mul_comm _ _)

/-- Exact far-field subtraction identity for the actual complex disk
return at every nondegenerate point. -/
theorem disk_return_regularized {d : ℕ} {t : ℝ} {w : ℂ}
    (hM : 1-(t:ℂ)*w≠0) (hD : den d (t:ℂ) (ratio t w)≠0)
    (hF : 1-(t:ℂ)^d*(ratio t w)^d≠0) :
    complexDiskReturn d t w=w+(1-(t:ℂ))^2*farCorrection d (t:ℂ) w := by
  let T : ℂ := t
  let r := ratio T w
  have hN := num_factor d T r
  have hDen := den_factor d T r
  have hden : (1-T*r)*den d T r≠0 := hDen ▸ hF
  have hTr : 1-T*r≠0 := fun h => hden (by simp [h])
  have hD' : den d T r≠0 := hD
  have hM' : 1-T*w≠0 := hM
  have hrc : T-r=w*(1-T*r) := ratio_cancel hM'
  have hC : complexDiskReturn d t w=w*num d T r/den d T r := by
    change (T^d-r^d)/(1-T^d*r^d)=w*num d T r/den d T r
    rw [hN,hDen,hrc]
    calc _ = (w*num d T r)*(1-T*r)/((den d T r)*(1-T*r)) := by ring
      _ = _ := mul_div_mul_right _ _ hTr
  rw [hC]
  change w*num d T r/den d T r=w+(1-T)^2*(w*(1+w)/(1-T*w)*coeffSum d T r/den d T r)
  have he := num_den_diff d T r
  have hr : r-1=(T-1)*(1+w)/(1-T*w) := ratio_sub_one hM
  rw [hr] at he
  have hN' : num d T r=den d T r+(T-1)^2*(1+w)*coeffSum d T r/(1-T*w) := by
    linear_combination he
  rw [hN',mul_add,add_div,mul_div_cancel_right₀ _ hD']
  ring

/-- At t=1 the apparent far-field quotient has a nonzero denominator
for every unit mark w≠1, including w=-1. -/
theorem far_den_at_one {d : ℕ} (hd : 0<d) {w : ℂ} (hw : w≠1) :
    den d 1 (ratio 1 w)≠0 := by
  have h : ratio 1 w=1 := by unfold ratio;simp [sub_ne_zero.mpr hw.symm]
  rw [h,den,geom];simp
  exact_mod_cast hd.ne'

theorem correction_cont {d : ℕ} {T w : ℂ} (h₁ : 1-T*w≠0)
    (h₂ : den d T (ratio T w)≠0) : ContinuousAt (fun p : ℂ × ℂ => farCorrection d p.1 p.2) (T,w) := by
  unfold farCorrection coeffSum den geom ratio
  fun_prop (disch := assumption)

theorem correction_holo {d : ℕ} {T w : ℂ} (h₁ : 1-T*w≠0)
    (h₂ : den d T (ratio T w)≠0) : AnalyticAt ℂ (farCorrection d T) w := by
  unfold farCorrection coeffSum den geom ratio
  fun_prop (disch := assumption)

/-- Joint continuity and analytic dependence on the disk variable
near every noncritical limiting rotation. -/
theorem correction_near_rotation {d : ℕ} (hd : 0<d) {w : ℂ} (hw : w≠1) :
    ContinuousAt (fun p:ℂ × ℂ => farCorrection d p.1 p.2) (1,w) ∧
    ∀ᶠ p:ℂ × ℂ in 𝓝 (1,w),AnalyticAt ℂ (farCorrection d p.1) p.2 := by
  have h₁ : 1-(1:ℂ)*w≠0 := by simpa using sub_ne_zero.mpr hw.symm
  have h₂ := far_den_at_one hd hw
  refine ⟨correction_cont h₁ h₂,?_⟩
  have hdenC : ContinuousAt (fun p:ℂ × ℂ => den d p.1 (ratio p.1 p.2)) (1,w) := by
    unfold den geom ratio;fun_prop (disch := assumption)
  have ha : ∀ᶠ p:ℂ × ℂ in 𝓝 (1,w),1-p.1*p.2≠0 :=
    (show Continuous (fun p:ℂ × ℂ => 1-p.1*p.2) by fun_prop).continuousAt.eventually (isOpen_ne.mem_nhds h₁)
  have hb := hdenC.eventually (isOpen_ne.mem_nhds h₂)
  filter_upwards [ha,hb] with p h1 h2
  exact correction_holo h1 h2

end
end GeneralMultibrot.SatelliteDiskReturnFarAnalytic
