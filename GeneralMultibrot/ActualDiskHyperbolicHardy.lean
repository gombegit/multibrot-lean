/- A genuine analytic Hardy inequality in the actual intrinsic
hyperbolic metric of the disk, using only curvature and Stokes.
Drach's hyperbolic superlevel estimate needs only this weaker
constant and elementary canonical annular-strip energy. -/
module
public import GeneralMultibrot.ActualDiskPunctureCurvature

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.ActualDiskHyperbolicHardy
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 3000000

theorem W_lam_disk {z:ℂ}(hz:z∈D):
    W (fun y=>Real.log (lam D y)) z=2*conj z/(1-(‖z‖^2:ℝ)):=by
  have hden:0<1-‖z‖^2:=by
    have h:=mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have he:(fun y=>Real.log (lam D y))=ᶠ[𝓝 z]
      fun y=>Real.log 2-Real.log (1-‖y‖^2):=by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    have hden':0<1-‖y‖^2:=by
      have h:=mem_ball_zero_iff.1 hy
      nlinarith [norm_nonneg y]
    rw [lam_disk hy,Real.log_div two_ne_zero hden'.ne']
  obtain ⟨hn,hd⟩:=W_norm_sq (hasDerivAt_id' z)
  have hK:HasDerivAt (fun x:ℝ=>Real.log 2-Real.log (1-x))
      (1/(1-‖z‖^2)) (‖z‖^2):=by
    convert (((hasDerivAt_id' (‖z‖^2)).const_sub 1).log hden.ne').const_sub (Real.log 2) using 1
    ring
  rw [W_congr he,W_real hd hK,hn]
  push_cast
  ring

theorem W_lam_disk_norm {z:ℂ}(hz:z∈D):
    ‖W (fun y=>Real.log (lam D y)) z‖≤lam D z:=by
  have hr:=mem_ball_zero_iff.1 hz
  have hden:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
  rw [W_lam_disk hz,lam_disk hz,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_conj,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hden.le]
  apply (div_le_div_iff_of_pos_right hden).2
  nlinarith

theorem W_tsupport_subset (v:ℂ→ℝ):tsupport (W v)⊆tsupport v:=by
  apply closure_minimal _ (isClosed_tsupport v)
  intro z hz
  by_contra h
  have hEq:v=ᶠ[𝓝 z] fun _=>0:=by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hz (by rw [W_congr hEq,W_const])

theorem W_integrable_product {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)(hc:HasCompactSupport v)
    (hD:tsupport v⊆D):
    Integrable (fun z=>conj (W v z)*W (fun y=>Real.log (lam D y)) z):=by
  have hw:Continuous (fun z=>conj (W v z)):=Complex.continuous_conj.comp (cont_W hv)
  have hs:tsupport (fun z=>conj (W v z))⊆tsupport v:=by
    apply closure_minimal _ (isClosed_tsupport v)
    intro z hz
    exact W_tsupport_subset v (subset_closure (show z∈Function.support (W v) from fun h=>hz (by simp [h])))
  have hF:ContinuousOn (W fun y=>Real.log (lam D y)) D:=fun z hz=>
    (disk_facts hz).2.1.continuousAt.continuousWithinAt
  exact int_mul isOpen_ball hw hF (hc.mono' (subset_closure.trans hs)) (hs.trans hD)

theorem compact_real_mul_disk_density {v:ℂ→ℝ}(hv:Continuous v)(hc:HasCompactSupport v)
    (hD:tsupport v⊆D):Integrable (fun z=>v z*lam D z^2):=by
  let A:ℂ→ℂ:=fun z=>v z
  let B:ℂ→ℂ:=fun z=>((lam D z^2:ℝ):ℂ)
  have hA:Continuous A:=Complex.continuous_ofReal.comp hv
  have hB:ContinuousOn B D:=by
    intro z hz
    have he:B=ᶠ[𝓝 z] fun y=>(((2/(1-‖y‖^2))^2:ℝ):ℂ):=by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      dsimp [B];rw [lam_disk hy]
    have hden:1-‖z‖^2≠0:=by
      have h:=mem_ball_zero_iff.1 hz
      nlinarith [norm_nonneg z]
    have hC:ContinuousAt (fun y:ℂ=>(((2/(1-‖y‖^2))^2:ℝ):ℂ)) z:=Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.div (continuousAt_const.sub (continuous_norm.continuousAt.pow 2)) hden).pow 2)
    exact (hC.congr he.symm).continuousWithinAt
  have hs:tsupport A=tsupport v:=by
    have hE:Function.support A=Function.support v:=by ext z;simp [A]
    rw [tsupport,tsupport,hE]
  have hcA:HasCompactSupport A:=by rw [HasCompactSupport,hs];exact hc
  have hAD:tsupport A⊆D:=by rwa [hs]
  have hh:=int_mul isOpen_ball hA hB hcA hAD
  have hEq:(fun z=>(A z*B z).re)=fun z=>v z*lam D z^2:=by
    funext z
    change (((v z:ℝ):ℂ)*((lam D z^2:ℝ):ℂ)).re=_
    rw [←Complex.ofReal_mul,Complex.ofReal_re]
  have hR:=hh.re
  change Integrable (fun z=>(A z*B z).re) at hR
  rwa [hEq] at hR

/-- Actual compact-support Poincaré/Hardy inequality with the
sharp elementary constant four. Pairing against the disk curvature
potential uses a pointwise Young inequality rather than a separate
Cauchy-Schwarz integration theorem. -/
theorem actual_disk_hyperbolic_hardy {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hc:HasCompactSupport v)(hD:tsupport v⊆D):
    (∫z,v z^2*lam D z^2)≤4*∫z,‖W v z‖^2:=by
  let phi:ℂ→ℝ:=fun z=>v z^2
  have hp:ContDiff ℝ 1 phi:=hv.pow 2
  have hphi:tsupport phi⊆tsupport v:=by
    apply closure_mono
    intro z hz
    exact fun h=>hz (by simp [phi,h])
  have hpc:HasCompactSupport phi:=hc.mono' (subset_closure.trans hphi)
  have hDphi:tsupport phi⊆D:=hphi.trans hD
  let F:ℂ→ℂ:=W fun y=>Real.log (lam D y)
  have hF:∀z∈D,ContDiffAt ℝ 1 F z:=fun z hz=>(disk_facts hz).2.1
  have hSt:=by_parts isOpen_ball hp hpc hDphi hF
  have hIntA:Integrable (fun z=>phi z*lam D z^2):=compact_real_mul_disk_density hp.continuous hpc hDphi
  have hA:∀z,(phi z:ℂ)*(fderiv ℝ F z 1+I*fderiv ℝ F z I)=((phi z*lam D z^2:ℝ):ℂ):=by
    intro z
    by_cases hz:z∈D
    · have he: fderiv ℝ F z 1+I*fderiv ℝ F z I=((lam D z^2:ℝ):ℂ):=(disk_facts hz).2.2.2
      rw [he]
      exact (Complex.ofReal_mul _ _).symm
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hDphi h))]
      simp
  simp_rw [hA] at hSt
  rw [integral_complex_ofReal] at hSt
  have hR:=congrArg Complex.re hSt
  rw [Complex.ofReal_re,Complex.neg_re] at hR
  have hRe:(∫z,conj (W phi z)*F z).re=∫z,(conj (W phi z)*F z).re:=(integral_re (W_integrable_product hp hpc hDphi)).symm
  rw [hRe] at hR
  have hIntB:Integrable (fun z=>‖W v z‖^2):=by
    have hC:HasCompactSupport (W v):=hc.mono' (subset_closure.trans (W_tsupport_subset v))
    have hpC:HasCompactSupport (fun z=>‖W v z‖^2):=
      hC.norm.comp_left (g:=fun x:ℝ=>x^2) (by simp)
    have hCB:Continuous (fun z=>‖W v z‖^2):=(continuous_pow 2).comp (cont_W hv).norm
    exact hCB.integrable_of_hasCompactSupport hpC
  have hEqW(z:ℂ):W phi z=(2*v z:ℝ)*W v z:=by
    unfold phi
    rw [W_real (hv.differentiable one_ne_zero z) (hasDerivAt_pow 2 (v z))]
    norm_num
  have hLe:∀z,-(conj (W phi z)*F z).re≤phi z*lam D z^2/2+2*‖W v z‖^2:=by
    intro z
    by_cases hz:z∈D
    · have hn:=W_lam_disk_norm hz
      have hA:-(conj (W phi z)*F z).re≤‖conj (W phi z)*F z‖:=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      rw [norm_mul,Complex.norm_conj,hEqW,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul] at hA
      simp only [abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] at hA
      have hnF:‖F z‖≤lam D z:=hn
      have hP:=mul_le_mul_of_nonneg_left hnF (show 0≤2 * |v z| * ‖W v z‖ by positivity)
      have hY:0≤(|v z| * lam D z-2*‖W v z‖)^2:=sq_nonneg _
      have hAbs:|v z|^2=v z^2:=sq_abs _
      have hYY:0≤v z^2*lam D z^2-4*|v z| * lam D z*‖W v z‖+4*‖W v z‖^2:=by
        rw [←hAbs]
        nlinarith [hY]
      have hAA:-(conj (W phi z)*F z).re≤2 * |v z| * ‖W v z‖ * lam D z:=by
        rw [hEqW]
        exact hA.trans hP
      refine hAA.trans ?_
      dsimp [phi]
      nlinarith [hYY]
    · have hV:v z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hD h))
      have hφ:phi z=0:=by simp [phi,hV]
      rw [hEqW,hV,hφ]
      norm_num
  have hRInt:Integrable (fun z=>-(conj (W phi z)*F z).re):=
    ((W_integrable_product hp hpc hDphi).re).neg
  have hM:=integral_mono hRInt ((hIntA.div_const 2).add (hIntB.const_mul 2)) hLe
  rw [integral_neg] at hM
  change -∫z,(conj (W phi z)*F z).re≤∫z,phi z*lam D z^2/2+2*‖W v z‖^2 at hM
  rw [integral_add (hIntA.div_const 2) (hIntB.const_mul 2),
    integral_div,integral_const_mul,←hR] at hM
  dsimp [phi] at hM ⊢
  linarith

end GeneralMultibrot.ActualDiskHyperbolicHardy
