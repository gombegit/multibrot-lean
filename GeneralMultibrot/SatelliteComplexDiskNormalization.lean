/- SPDX-License-Identifier: Apache-2.0
Normalize the genuine degree-d attracting return about its fixed
point for arbitrary multiplier phase. This retains the full complex
return ξF_t, needed on the parent side of a satellite root. -/
module
public import GeneralMultibrot.BasinBlaschkeReal

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.BasinBlaschkeReal
namespace GeneralMultibrot.SatelliteComplexDiskNormalization
noncomputable section
set_option maxHeartbeats 1800000
open scoped Classical

/-- For unit multiplier phase ξ, the critical value has exactly ξ
times the phase of the critical mark. -/
theorem critical_mark_phase {d : ℕ} (hd : 2≤d) {u v χ ξ : ℂ} {B : ℂ→ℂ} {ρ : ℝ}
    (hu : ‖u‖<1) (hv : ‖v‖<1) (hχ : ‖χ‖=1) (hξ : ‖ξ‖=1) (hV : -v=χ*(-u)^d)
    (hBh : DifferentiableOn ℂ B (ball 0 1)) (hB0 : B 0=0)
    (hRel : ∀ z∈ball (0:ℂ) 1,m v (B z)=χ*(m u z)^d)
    (hρ : 0<ρ) (hμ : deriv B 0=ξ*(ρ:ℂ)) :
    ∃ η : ℂ,‖η‖=1 ∧ 0<‖u‖ ∧ u=η*(‖u‖:ℂ) ∧ v=ξ*η*(‖u‖^d:ℝ) ∧ χ*(-η)^d=-(ξ*η) ∧
      (1-‖u‖^(2*d))*ρ=(d:ℝ)*‖u‖^(d-1)*(1-‖u‖^2) := by
  have h := blaschke_multiplier hu hv hBh hB0 hRel
  have hN := blaschke_multiplier_norm hd hu hv hχ hV hBh hB0 hRel
  rw [hμ,norm_mul,hξ,one_mul,norm_real,Real.norm_of_nonneg hρ.le] at hN
  have hu0 : 0<‖u‖ := by
    by_contra! hh
    have hz := le_antisymm hh (norm_nonneg u)
    rw [hz,zero_pow (by omega:2*d≠0),zero_pow (by omega:d-1≠0)] at hN
    norm_num at hN
    linarith
  have hvEq : ‖v‖=‖u‖^d := by simpa [norm_mul,norm_pow,hχ] using congrArg norm hV
  have huSq : 0<1-‖u‖^2 := by nlinarith [norm_nonneg u]
  have hvSq : 0<1-‖v‖^2 := by nlinarith [norm_nonneg v]
  let η := u/(‖u‖:ℂ)
  have hrC : (‖u‖:ℂ)≠0 := by exact_mod_cast hu0.ne'
  have hη : ‖η‖=1 := by dsimp [η];rw [norm_div,norm_real,Real.norm_of_nonneg hu0.le,div_self hu0.ne']
  have hU : u=η*(‖u‖:ℂ) := by dsimp [η];rw [div_mul_cancel₀ _ hrC]
  have hD2 : ((d:ℂ)*(1-((‖u‖^2:ℝ):ℂ)))≠0 := mul_ne_zero (by exact_mod_cast (by omega:d≠0))
    (by exact_mod_cast huSq.ne')
  let K : ℝ := ((1-‖v‖^2)*ρ)/(d*(1-‖u‖^2))
  have hEq : v=ξ*(K:ℂ)*u := by
    have hh := congrArg (fun w:ℂ=>w*(-u)) h
    rw [hμ] at hh
    have hPow : (-u)^d=(-u)^(d-1)*(-u) := by nth_rw 1 [show d=d-1+1 by omega];rw [pow_succ]
    have hh' : (1-((‖v‖^2:ℝ):ℂ))*ξ*(ρ:ℂ)*u=(d:ℂ)*(1-((‖u‖^2:ℝ):ℂ))*v := by
      rw [hPow] at hV
      linear_combination -hh+(d:ℂ)*(1-((‖u‖^2:ℝ):ℂ))*hV
    dsimp [K]
    push_cast at hD2 hh' ⊢
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    apply (eq_div_iff hD2).mpr
    linear_combination -hh'
  have hK : 0<K := by dsimp [K];positivity
  have hNormEq := congrArg norm hEq
  rw [norm_mul,norm_mul,hξ,one_mul,norm_real,Real.norm_of_nonneg hK.le] at hNormEq
  have hV' : v=ξ*η*(‖u‖^d:ℝ) := by
    calc
      v=ξ*(K:ℂ)*u := hEq
      _=ξ*(K:ℂ)*(η*(‖u‖:ℂ)) := congrArg (fun z=>ξ*(K:ℂ)*z) hU
      _=ξ*η*((K*‖u‖:ℝ):ℂ) := by push_cast;ring
      _=ξ*η*(‖u‖^d:ℝ) := by rw [←hNormEq,hvEq]
  have hχη : χ*(-η)^d=-(ξ*η) := by
    apply mul_right_cancel₀ (pow_ne_zero d hrC)
    have he : (-u)^d=(-η)^d*(‖u‖:ℂ)^d := by
      calc
        (-u)^d=(- (η*(‖u‖:ℂ)))^d := congrArg (fun z:ℂ=>(-z)^d) hU
        _=(-η)^d*(‖u‖:ℂ)^d := by rw [←neg_mul,mul_pow]
    rw [he,hV'] at hV
    push_cast at hV
    linear_combination -hV
  exact ⟨η,hη,hu0,hU,hV',hχη,hN⟩

/-- The concrete complex extension of the degree-d real disk return,
critical mark t, fixed mark 0, multiplier positive real. -/
def complexDiskReturn (d : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  let r : ℂ := ((t:ℂ)-w)/(1-(t:ℂ)*w)
  ((t:ℂ)^d-r^d)/(1-(t:ℂ)^d*r^d)

/-- Exact rotation of the actual disk chart, throughout the full disk,
not only a real radius. -/
theorem phase_return_conjugacy {d : ℕ} {u v χ η ξ : ℂ} {B : ℂ→ℂ}
    (hη : ‖η‖=1) (hξ : ‖ξ‖=1) (hU : u=η*(‖u‖:ℂ))
    (hV : v=ξ*η*(‖u‖^d:ℝ)) (hχ : χ*(-η)^d=-(ξ*η))
    (hEq : ∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d)) :
    ∀ w∈ball (0:ℂ) 1,B (η*w)=η*ξ*complexDiskReturn d ‖u‖ w := by
  intro w hw
  let t := ‖u‖
  have hη' : (starRingEnd ℂ) η*η=1 := by rw [conj_mul_norm_sq,hη];norm_num
  have hξ' : (starRingEnd ℂ) ξ*ξ=1 := by rw [conj_mul_norm_sq,hξ];norm_num
  have hW : η*w∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul];exact mem_ball_zero_iff.mp hw
  let r : ℂ := ((t:ℂ)-w)/(1-(t:ℂ)*w)
  have hIn : m u (η*w)=(-η)*r := by
    unfold m
    rw [show u=η*(t:ℂ) from hU,map_mul,show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp]
    have hden : (starRingEnd ℂ) η*(t:ℂ)*(η*w)=(t:ℂ)*w := by linear_combination ((t:ℂ)*w)*hη'
    rw [hden,←mul_div_assoc]
    congr 1
    ring
  have hInPow : χ*(m u (η*w))^d=-(ξ*η)*r^d := by rw [hIn,mul_pow,←mul_assoc,hχ]
  rw [hEq _ hW,hInPow]
  unfold m
  rw [show v=ξ*η*(t^d:ℝ) from hV,map_neg,map_mul,map_mul,show (starRingEnd ℂ) ((t^d:ℝ):ℂ)=((t^d:ℝ):ℂ) by simp]
  have he : -((starRingEnd ℂ) ξ*(starRingEnd ℂ) η*(t^d:ℝ))*(-(ξ*η)*r^d)=(t^d:ℝ)*r^d := by
    calc
      _ = ((starRingEnd ℂ) ξ*ξ)*((starRingEnd ℂ) η*η)*((t^d:ℝ):ℂ)*r^d := by ring
      _ = _ := by rw [hξ',hη'];ring
  rw [he]
  change (-(ξ*η)*r^d- -(ξ*η*(t^d:ℝ)))/(1-(t^d:ℝ)*r^d)=η*ξ*(((t:ℂ)^d-r^d)/(1-(t:ℂ)^d*r^d))
  push_cast
  rw [←mul_div_assoc]
  congr 1
  ring

end
end GeneralMultibrot.SatelliteComplexDiskNormalization
