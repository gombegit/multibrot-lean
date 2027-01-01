/-
Actual unbroken periodic dynamical external-ray profile on a complex wedge,
below the critical height for escaping parameters whose phase avoids the
finite forward orbit. Uses the existing precritical-free pullback extension.
-/
module

public import GeneralMultibrot.PrecriticalFreeProfiles
public import GeneralMultibrot.RationalRayLanding

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.PeriodicParameterExclusion

namespace GeneralMultibrot.UnbrokenPeriodicProfile

set_option maxHeartbeats 1000000

def rayWedge (η : ℝ) : Set ℂ := {w | 0<w.re ∧ -η*w.re<w.im ∧ w.im<η*w.re}

theorem rayWedge_open (η : ℝ) : IsOpen (rayWedge η) := by
  exact (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt (continuous_const.mul continuous_re) continuous_im).inter
      (isOpen_lt continuous_im (continuous_const.mul continuous_re)))

theorem rayWedge_convex (η : ℝ) : Convex ℝ (rayWedge η) := by
  intro x hx y hy a b ha hb hab
  change 0<(a • x+b • y).re ∧ -η*(a • x+b • y).re<(a • x+b • y).im ∧
    (a • x+b • y).im<η*(a • x+b • y).re
  simp only [add_re,add_im,real_smul,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero]
  have hxa := hx.1
  have hya := hy.1
  have hxb := hx.2.1
  have hyb := hy.2.1
  have hxc := hx.2.2
  have hyc := hy.2.2
  change 0<x.re at hxa
  change 0<y.re at hya
  change -η*x.re<x.im at hxb
  change -η*y.re<y.im at hyb
  change x.im<η*x.re at hxc
  change y.im<η*y.re at hyc
  rcases (lt_or_eq_of_le ha) with ha|ha
  · exact ⟨by nlinarith [mul_pos ha hxa,mul_nonneg hb hya.le],
      by nlinarith [mul_lt_mul_of_pos_left hxb ha,mul_le_mul_of_nonneg_left hyb.le hb],
      by nlinarith [mul_lt_mul_of_pos_left hxc ha,mul_le_mul_of_nonneg_left hyc.le hb]⟩
  · have hb1 : b=1 := by linarith
    simp [ha.symm,hb1,hya,hyc];simpa only [neg_mul] using hyb

theorem rayWedge_real {η t : ℝ} (hη : 0<η) (ht : 0<t) : (t:ℂ)∈rayWedge η := by
  change 0<t ∧ -η*t<0 ∧ 0<η*t
  exact ⟨ht,by nlinarith [mul_pos hη ht],mul_pos hη ht⟩

theorem rayWedge_scale {η k : ℝ} (hk : 0<k) {w : ℂ} (hw : w∈rayWedge η) :
    (k:ℂ)*w∈rayWedge η := by
  change 0<w.re ∧ -η*w.re<w.im ∧ w.im<η*w.re at hw
  change 0<((k:ℂ)*w).re ∧ -η*((k:ℂ)*w).re<((k:ℂ)*w).im ∧ ((k:ℂ)*w).im<η*((k:ℂ)*w).re
  rw [re_ofReal_mul,im_ofReal_mul]
  exact ⟨mul_pos hk hw.1,by nlinarith [mul_lt_mul_of_pos_left hw.2.1 hk],
    by nlinarith [mul_lt_mul_of_pos_left hw.2.2 hk]⟩

def rayWedgeCut (d : ℕ) (η : ℝ) (k : ℕ) : Set ℂ :=
  rayWedge η ∩ {w | 1/(d:ℝ)^(k+1)<w.re}

theorem rayWedgeCut_open (d : ℕ) (η : ℝ) (k : ℕ) : IsOpen (rayWedgeCut d η k) :=
  (rayWedge_open η).inter (isOpen_lt continuous_const continuous_re)

theorem rayWedgeCut_convex (d : ℕ) (η : ℝ) (k : ℕ) : Convex ℝ (rayWedgeCut d η k) :=
  (rayWedge_convex η).inter ((convex_Ioi _).linear_preimage Complex.reLm)

theorem rayWedgeCut_one {d : ℕ} (hd : 2≤d) {η : ℝ} (hη : 0<η) (k : ℕ) :
    (1:ℂ)∈rayWedgeCut d η k := by
  have hpow : (1:ℝ)<(d:ℝ)^(k+1) := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega)
  exact ⟨by simpa using rayWedge_real hη (by norm_num : (0:ℝ)<1),
    by change 1/(d:ℝ)^(k+1)<1;exact (div_lt_one (lt_trans zero_lt_one hpow)).2 hpow⟩

theorem exists_rayWedgeCut {d : ℕ} (hd : 2≤d) {η : ℝ} {w : ℂ} (hw : w∈rayWedge η) :
    ∃ k,w∈rayWedgeCut d η k := by
  have hw0 : 0<w.re := hw.1
  have H : Tendsto (fun n : ℕ=>(d:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1<d by omega))
  obtain ⟨k,hk⟩ := (H.eventually_gt_atTop (1/w.re)).exists
  refine ⟨k,hw,?_⟩
  change 1/(d:ℝ)^(k+1)<w.re
  have hdR : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hle : (d:ℝ)^k≤(d:ℝ)^(k+1) := by rw [pow_succ];exact le_mul_of_one_le_right (by positivity) hdR
  have hh := hk.trans_le hle
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<(d:ℝ)^(k+1))).2
  have he := (div_lt_iff₀ hw0).1 hh
  rwa [mul_comm] at he

section
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
include hd C

/-- Exact holomorphic continuation on the entire positive wedge, once its actual
high critical-value obstructions are excluded. -/
theorem exists_unbroken_wedge_profile {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    {η : ℝ} (hη : 0<η)
    (hAvoid : ∀ i : ℕ,0 < i → ∀ w∈rayWedge η,profileCoordinate d c u i w≠φ (c,c)) :
    ∃ R : ℂ→ℂ,DifferentiableOn ℂ R (rayWedge η) ∧
      (∀ w∈rayWedge η,greenPotential d c (R w)=profileHeight d c 0*w.re) ∧
      EqOn R (profile d χ c u 0) (rayWedge η∩profileHigh d c 0) := by
  classical
  have hGc := greenPotential_pos_of_not_mem hd hc
  have hExt (k : ℕ) :
      ∃ R : ℂ→ℂ,DifferentiableOn ℂ R (rayWedgeCut d η k) ∧
        (∀ w∈rayWedgeCut d η k,greenPotential d c (R w)=profileHeight d c 0*w.re) ∧
        EqOn R (profile d χ c u 0) (rayWedgeCut d η k∩profileHigh d c 0) := by
    have hTop : rayWedgeCut d η k⊆profileHigh d c (0+k) := by
      intro w hw
      change greenPotential d c 0<profileHeight d c (0+k)*w.re
      have hdpos : (0:ℝ)<(d:ℝ)^(k+1) := by positivity
      have hv := (div_lt_iff₀ hdpos).1 hw.2
      simp only [profileHeight,zero_add]
      nlinarith [mul_lt_mul_of_pos_right hv hGc]
    obtain ⟨R,hR,hG,hEq,_⟩ := exists_extended_profile hd C hc hu (rayWedgeCut_open d η k)
      (rayWedgeCut_convex d η k) (rayWedgeCut_one hd hη k) 0 k hTop
      (fun i hi _ w hw=>hAvoid i hi w hw.1)
    exact ⟨R,hR,hG,hEq⟩
  choose R hR hG hEq using hExt
  have hCompat (k l : ℕ) : EqOn (R k) (R l) (rayWedgeCut d η k∩rayWedgeCut d η l) := by
    have hOpen := (rayWedgeCut_open d η k).inter (rayWedgeCut_open d η l)
    have hHigh1 : (1:ℂ)∈profileHigh d c 0 := by
      change greenPotential d c 0<((d:ℝ)^1*greenPotential d c 0)*(1:ℂ).re
      rw [pow_one,one_re,mul_one]
      exact lt_mul_of_one_lt_left hGc (by exact_mod_cast (show 1<d by omega))
    have he : R k =ᶠ[𝓝 (1:ℂ)] R l := by
      filter_upwards [(rayWedgeCut_open d η k).mem_nhds (rayWedgeCut_one hd hη k),
        (rayWedgeCut_open d η l).mem_nhds (rayWedgeCut_one hd hη l),
        (profileHigh_open d c 0).mem_nhds hHigh1] with w hw hw' hh
      exact (hEq k ⟨hw,hh⟩).trans (hEq l ⟨hw',hh⟩).symm
    exact ((hR k).mono inter_subset_left |>.analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
      ((hR l).mono inter_subset_right |>.analyticOnNhd hOpen)
      ((rayWedgeCut_convex d η k).inter (rayWedgeCut_convex d η l)).isPreconnected
      ⟨rayWedgeCut_one hd hη k,rayWedgeCut_one hd hη l⟩ he
  let F : ℂ→ℂ := fun w=>if h : w∈rayWedge η then R (Classical.choose (exists_rayWedgeCut hd h)) w else 0
  have hF (k : ℕ) : EqOn F (R k) (rayWedgeCut d η k) := by
    intro w hw
    unfold F
    rw [dite_eq_left hw.1]
    exact hCompat _ _ ⟨Classical.choose_spec (exists_rayWedgeCut hd hw.1),hw⟩
  refine ⟨F,?_,?_,?_⟩
  · intro w hw
    obtain ⟨k,hkw⟩ := exists_rayWedgeCut hd hw
    have hloc : F =ᶠ[𝓝 w] R k := by
      filter_upwards [(rayWedgeCut_open d η k).mem_nhds hkw] with v hv
      exact hF k hv
    exact (((hR k).differentiableAt ((rayWedgeCut_open d η k).mem_nhds hkw)).congr_of_eventuallyEq hloc).differentiableWithinAt
  · intro w hw
    obtain ⟨k,hkw⟩ := exists_rayWedgeCut hd hw
    rw [hF k hkw,hG k w hkw]
  · intro w hw
    obtain ⟨k,hkw⟩ := exists_rayWedgeCut hd hw.1
    exact (hF k hkw).trans (hEq k ⟨hkw,hw.2⟩)


omit hd C in
theorem iterate_phase_power (d n : ℕ) (u : ℂ) :
    (fun z : ℂ=>z^d)^[n] u=u^(d^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,← pow_mul,pow_succ]

omit C in
theorem periodic_phase_mod {u : ℂ} {m : ℕ} (hper : u^(d^m)=u) (i : ℕ) :
    u^(d^i)=u^(d^(i%m)) := by
  have h : IsPeriodicPt (fun z : ℂ=>z^d) m u := by
    change (fun z : ℂ=>z^d)^[m] u=u
    rw [iterate_phase_power,hper]
  have he := h.iterate_mod_apply i
  simpa only [iterate_phase_power] using he.symm

/-- A finite actual forward phase orbit avoiding the critical-value phase admits a
uniform wedge in which no higher pullback encounters the critical value. -/
theorem periodic_phase_wedge_avoids {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    (hphase : ∀ i : ℕ,(Real.exp (greenPotential d c c):ℂ)*u^(d^i)≠φ (c,c)) :
    ∃ η>0,∀ i : ℕ,∀ w∈rayWedge η,profileCoordinate d c u i w≠φ (c,c) := by
  let G := greenPotential d c c
  have hGc : 0<greenPotential d c 0 := greenPotential_pos_of_not_mem hd hc
  have hG : G=(d:ℝ)*greenPotential d c 0 := by
    unfold G
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
  have hGpos : 0<G := by rw [hG];positivity
  have hphiDom : (c,c)∈dynamicalDomain d := by
    change greenPotential d c 0<G
    rw [hG]
    exact lt_mul_of_one_lt_left hGc (by exact_mod_cast (show 1<d by omega))
  have hφ := C.phi_norm (c,c) hphiDom
  have hsmall : ∀ᶠ y : ℝ in 𝓝 0,∀ i : Fin m,
      (Real.exp G:ℂ)*Complex.exp ((y:ℂ)*I)*u^(d^i.val)≠φ (c,c) := by
    refine Filter.eventually_all.2 ?_
    intro i
    have hcont : Continuous (fun y : ℝ=>(Real.exp G:ℂ)*Complex.exp ((y:ℂ)*I)*u^(d^i.val)) := by fun_prop
    have h0 : (Real.exp G:ℂ)*Complex.exp (((0:ℝ):ℂ)*I)*u^(d^i.val)≠φ (c,c) := by
      simpa only [ofReal_zero,zero_mul,exp_zero,mul_one,G] using hphase i.val
    exact hcont.continuousAt.tendsto.eventually_ne h0
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  let η := δ/G
  have hη : 0<η := div_pos hδ hGpos
  refine ⟨η,hη,?_⟩
  intro i w hw he
  have hH : 0<profileHeight d c i := by unfold profileHeight;positivity
  have hNorm := congrArg norm he
  rw [profileCoordinate,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,
    re_ofReal_mul,hφ] at hNorm
  have heRe : profileHeight d c i*w.re=G := Real.exp_injective hNorm
  have hy : |profileHeight d c i*w.im|<δ := by
    change 0<w.re ∧ -η*w.re<w.im ∧ w.im<η*w.re at hw
    rw [abs_mul,abs_of_nonneg hH.le]
    have hiabs : |w.im|<η*w.re := abs_lt.2 ⟨by linarith [hw.2.1],hw.2.2⟩
    have hmul := mul_lt_mul_of_pos_left hiabs hH
    rw [← mul_assoc,mul_comm (profileHeight d c i) η,mul_assoc,heRe] at hmul
    simpa [η,div_mul_cancel₀ _ hGpos.ne'] using hmul
  let y := profileHeight d c i*w.im
  have hyBall : y∈ball (0:ℝ) δ := by rw [mem_ball_zero_iff,Real.norm_eq_abs];exact hy
  have hsmall' := hball y hyBall ⟨i%m,Nat.mod_lt i hm⟩
  have hϕ : ((profileHeight d c i:ℂ)*w)=(G:ℂ)+(y:ℂ)*I := by
    apply Complex.ext
    · simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      exact heRe
    · simp [y]
  apply hsmall'
  rw [← periodic_phase_mod hd hper i]
  change profileCoordinate d c u i w=φ (c,c) at he
  unfold profileCoordinate at he
  rw [hϕ,Complex.exp_add,← Complex.ofReal_exp] at he
  exact he

/-- Complete holomorphic periodic profile on a nonzero wedge, including the exact
scaling relation of the actual periodic dynamical ray. -/
theorem exists_unbroken_periodic_wedge {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    (hphase : ∀ i : ℕ,(Real.exp (greenPotential d c c):ℂ)*u^(d^i)≠φ (c,c)) :
    ∃ η>0,∃ R : ℂ→ℂ,DifferentiableOn ℂ R (rayWedge η) ∧
      (∀ w∈rayWedge η,greenPotential d c (R w)=profileHeight d c 0*w.re) ∧
      EqOn R (profile d χ c u 0) (rayWedge η∩profileHigh d c 0) ∧
      (∀ w∈rayWedge η,(criticalIter d c)^[m] (R w)=R ((d:ℂ)^m*w)) := by
  obtain ⟨η,hη,havoid⟩ := periodic_phase_wedge_avoids hd C hc hu hm hper hphase
  obtain ⟨R,hR,hGreen,hEq⟩ := exists_unbroken_wedge_profile hd C hc hu hη
    (fun i _=>havoid i)
  refine ⟨η,hη,R,hR,hGreen,hEq,?_⟩
  let U := rayWedge η
  let f := fun w : ℂ=>(criticalIter d c)^[m] (R w)
  let g := fun w : ℂ=>R ((d:ℂ)^m*w)
  have hfp : Differentiable ℂ (criticalIter d c)^[m] := differentiable_iterate d c m
  have hf : DifferentiableOn ℂ f U := hfp.differentiableOn.comp hR (fun _ _=>mem_univ _)
  have hdR : (0:ℝ)<(d:ℝ)^m := by positivity
  have hscale (w : ℂ) (hw : w∈U) : (d:ℂ)^m*w∈U := by
    simpa only [ofReal_pow,ofReal_natCast] using rayWedge_scale hdR hw
  have hg : DifferentiableOn ℂ g U := hR.comp (by fun_prop) hscale
  have hgEq : ∀ w∈U,w∈profileDomain→f w=g w := by
    intro w hw hwp
    have hH0 : w∈profileHigh d c 0 := by
      change (greenPotential d c 0)<profileHeight d c 0*w.re
      have hGc := greenPotential_pos_of_not_mem hd hc
      have hdR2 : (2:ℝ)≤d := by exact_mod_cast hd
      change (1:ℝ)/2<w.re at hwp
      simp only [profileHeight,zero_add,pow_one]
      nlinarith [mul_lt_mul_of_pos_right (show 1<(d:ℝ)*w.re by nlinarith) hGc]
    have hHscale : (d:ℂ)^m*w∈profileHigh d c 0 := by
      change greenPotential d c 0<profileHeight d c 0*((d:ℂ)^m*w).re
      rw [← ofReal_natCast,← ofReal_pow,re_ofReal_mul]
      have hGc := greenPotential_pos_of_not_mem hd hc
      have hdR1 : (1:ℝ)≤(d:ℝ)^m := one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
      have hp : 0<profileHeight d c 0 := by unfold profileHeight;positivity
      have hw0 : 0<w.re := hw.1
      exact hH0.trans_le (by nlinarith [mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr hdR1) hw0.le)])
    have hIter (j : ℕ) :
        (criticalIter d c)^[j] (profile d χ c u 0 w)=profile d χ c u j w := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih,profile_step hd C hc hu j hwp]
    have hphase0 : u^(d^(0+m))=u^(d^0) := by simp [hper]
    change (criticalIter d c)^[m] (R w)=R ((d:ℂ)^m*w)
    rw [hEq ⟨hw,hH0⟩,hEq ⟨hscale w hw,hHscale⟩,hIter]
    simpa only [zero_add] using (profile_scale (χ:=χ) (c:=c) 0 m hphase0 w)
  have hUo := rayWedge_open η
  have hone : (1:ℂ)∈U := by simpa using rayWedge_real hη (by norm_num : 0<(1:ℝ))
  have hEvent : f =ᶠ[𝓝 (1:ℂ)] g := by
    filter_upwards [hUo.mem_nhds hone,isOpen_profileDomain.mem_nhds one_mem_profileDomain] with w hw hwp
    exact hgEq w hw hwp
  exact (hf.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hUo) (rayWedge_convex η).isPreconnected hone hEvent

end
end GeneralMultibrot.UnbrokenPeriodicProfile
