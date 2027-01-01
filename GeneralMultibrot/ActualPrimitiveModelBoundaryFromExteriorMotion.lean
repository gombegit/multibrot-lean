/- A connected unicritical model with empty filled-set interior
and no invariant supported coefficient lies on the actual parameter
frontier. The proof is a genuine exterior holomorphic motion on a
hypothetical interior disk, not an assumption of J-stability,
a general NILF theorem, or local connectivity. -/
module
public import GeneralMultibrot.ActualLogRayAnalytic
public import GeneralMultibrot.ActualAKLSMotionAnalyticQC
public import GeneralMultibrot.RigidityExteriorNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory Bornology
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.ActualAKLSMotionAnalyticQC
namespace GeneralMultibrot.ActualPrimitiveModelBoundaryFromExteriorMotion
set_option maxHeartbeats 3000000

theorem actual_empty_interior_no_invariant_model_frontier {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d)(hEmpty:interior (filledJuliaSet d a)=∅)
    (hNone:∀β:NoWanderingDomains.BeltramiCoeff,
      (∀z∉filledJuliaSet d a,β.μ z=0) → 
      (∀ᵐ z:ℂ,β.μ (criticalIter d a z)*conj ((d:ℂ)*z^(d-1))=β.μ z*((d:ℂ)*z^(d-1))) → 
      ∀ᵐ z:ℂ,β.μ z=0):
    a∈frontier (multibrotSet d):=by
  by_contra hn
  have haI:a∈interior (multibrotSet d):=by
    by_contra h
    exact hn ⟨subset_closure ha,h⟩
  obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.mp isOpen_interior a haI
  let c:ℂ → ℂ:=fun s=>a+(r:ℂ)*s
  have hcM:∀s∈ball (0:ℂ) 1,c s∈multibrotSet d:=by
    intro s hs
    apply interior_subset (hR ?_)
    rw [mem_ball,dist_eq_norm]
    dsimp [c];rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hs) hr).trans_eq (mul_one r)
  have hc0:c 0=a:=by simp [c]
  let U:=(filledJuliaSet d a)ᶜ
  have hUo:IsOpen U:=(isClosed_filledJuliaSet hd a).isOpen_compl
  let m:ℂ → ℂ → ℂ:=fun s z=>globalChi d hd (c s) (globalPhi d hd a z)
  have hDom(z:ℂ)(hz:z∈U):(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z
    rw [greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hMotion:Slod.IsMot U m:=by
    refine ⟨fun z hz=>?_,fun z hz=>?_,fun s hs=>?_⟩
    · change globalChi d hd (c 0) (globalPhi d hd a z)=z
      rw [hc0];exact (globalChart d hd).chi_phi _ (hDom z hz)
    · let w:=globalPhi d hd a z
      let ζ:=Complex.log w
      have hw:1<‖w‖:=by
        change 1<‖globalPhi d hd a z‖
        rw [(globalChart d hd).phi_norm _ (hDom z hz),←Real.exp_zero]
        exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
      have hw0:w≠0:=norm_pos_iff.1 (by linarith)
      have hζ:0<ζ.re:=by change 0<(Complex.log w).re;rw [Complex.log_re];exact Real.log_pos hw
      have hEq:(fun s=>m s z)=(fun s=>logRay d hd (c s) ζ):=by
        funext s
        change globalChi d hd (c s) w=globalChi d hd (c s) (Complex.exp ζ)
        rw [show Complex.exp ζ=w from Complex.exp_log hw0]
      rw [hEq]
      exact logRay_differentiableOn hd isOpen_ball (by unfold c;fun_prop)
        (differentiableOn_const ζ) (fun s hs=>by
          rw [greenPotential_zero_of_mem hd (hcM s hs)];exact hζ)
    · exact (actual_exterior_conjugacy d hd ha (hcM s hs)).1
  obtain ⟨M,hM⟩:=Slod.exists_motion hMotion
  let s:ℂ:=1/2
  have hs:‖s‖<1:=by norm_num [s,norm_div]
  have hsB:s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hs
  let H:=M.H s
  let a':ℂ:=c s
  have ha':a'∈multibrotSet d:=hcM s hsB
  have hNe:a'≠a:=by
    intro he
    have hh:(r:ℂ)*s=0:=by dsimp [a',c] at he;linear_combination he
    exact (mul_ne_zero (by exact_mod_cast hr.ne') (by norm_num [s])) hh
  have hMatch:∀z∈U,H z=globalChi d hd a' (globalPhi d hd a z):=hM s hsB
  have hCross:=actual_exterior_conjugacy d hd ha ha'
  have hHol:DifferentiableOn ℂ H U:=hCross.2.1.congr hMatch
  have hConj:∀z:ℂ,H (criticalIter d a z)=criticalIter d a' (H z):=by
    apply global_conjugacy_from_dense_exterior H.continuous hEmpty
    intro z hz
    have hF:criticalIter d a z∉filledJuliaSet d a:=fun he=>hz (by rw [←preimage_filledJuliaSet hd a];exact he)
    rw [hMatch z hz,hMatch _ hF]
    exact hCross.2.2.2 z hz
  obtain ⟨β,hβ,_⟩:=actual_slod_motion_analytic_QC M hs
  have hQC:NoWanderingDomains.IsQCAnalytic H β:=hβ
  have hGood:=GeneralMultibrot.RigidityMRMT.qc_good_differential hQC
  have hInv:=ae_supportedBeltrami_invariant hd
    (hGood.mono fun z hz=>⟨hz.1,hz.2.2.1⟩) hConj
  let μ:=supportedBeltrami d a (⇑H)
  have hRat:∀ᵐ z:ℂ,beltrami (⇑H) z=β.μ z:=by
    filter_upwards [hGood] with z hz
    unfold beltrami
    have he:dzbar (⇑H) z=β.μ z*dz (⇑H) z:=hz.2.2.2.2
    rw [he,mul_div_cancel_right₀ _ hz.2.2.1]
  have hμB:∀ᵐ z:ℂ,‖μ z‖≤β.normInf:=by
    filter_upwards [hRat,GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf β] with z hz hB
    by_cases he:z∈filledJuliaSet d a
    · change ‖(filledJuliaSet d a).indicator (beltrami (⇑H)) z‖≤β.normInf
      rw [indicator_of_mem he,hz];exact hB
    · rw [show μ z=0 from supportedBeltrami_eq_zero he,norm_zero];exact β.normInf_nonneg
  obtain ⟨γ,hγ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff
    (measurable_supportedBeltrami hd a (⇑H)) β.normInf_lt_one hμB
  have hγoff:∀z∉filledJuliaSet d a,γ.μ z=0:=fun z hz=>by rw [hγ];exact supportedBeltrami_eq_zero hz
  have hγInv:∀ᵐ z:ℂ,γ.μ (criticalIter d a z)*conj ((d:ℂ)*z^(d-1))=γ.μ z*((d:ℂ)*z^(d-1)):=
    hγ.symm ▸ hInv
  have hZero:=hNone γ hγoff hγInv
  have hAe:∀ᵐ z:ℂ,DifferentiableAt ℂ H z:=by
    filter_upwards [hZero,hRat,hGood] with z hz hzr hD
    by_cases he:z∈filledJuliaSet d a
    · have hβZ:β.μ z=0:=by
        rw [hγ] at hz
        change μ z=0 at hz
        rwa [show μ z=beltrami (⇑H) z from indicator_of_mem he _,hzr] at hz
      have hWir:dzbar (⇑H) z=β.μ z*dz (⇑H) z:=hD.2.2.2.2
      exact differentiableAt_complex_of_dzbar_zero hD.1 (by rw [hWir,hβZ,zero_mul])
    · exact hHol.differentiableAt (hUo.mem_nhds he)
  have hWeak:WeakActualGradientOn (⇑H) univ:=fun φ hφ hcs hsub v=>qc_weakActualGradient hQC φ hφ hcs hsub v
  have hEntire:Differentiable ℂ H:=differentiableOn_univ.1
    (holomorphicOn_of_weakGradient_ae_complex isOpen_univ H.continuous.continuousOn hWeak
      (hAe.mono fun z hz _=>hz))
  obtain ⟨u,v,hu,hAff⟩:=NoWanderingDomains.eq_affine_of_differentiable_of_injective hEntire H.injective
  have hFar:∀ᶠ z:ℂ in cobounded ℂ,z∈U:=Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd a).isBounded
  have hT:Tendsto (fun z:ℂ=>(u-1)*z+v) (cobounded ℂ) (𝓝 0):=by
    apply hCross.2.2.1.congr'
    filter_upwards [hFar] with z hz
    rw [←hMatch z hz,show H z=u*z+v from congrFun hAff z]
    ring
  have hu1:u=1:=by
    by_contra he
    have hLim:Tendsto (fun z:ℂ=>(u-1)*z) (cobounded ℂ) (𝓝 (-v)):=by
      simpa only [add_sub_cancel_right,zero_sub] using hT.sub (tendsto_const_nhds (x:=v))
    have hInf:=tendsto_norm_atTop_iff_cobounded.mpr (tendsto_mul_left_cobounded (sub_ne_zero.mpr he))
    exact not_tendsto_atTop_of_tendsto_nhds hLim.norm hInf
  have hv:v=0:=by
    rw [hu1] at hT
    have ht:Tendsto (fun _ :ℂ=>v) (cobounded ℂ) (𝓝 0):=by simpa using hT
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hId:∀z:ℂ,H z=z:=by intro z;rw [show H z=u*z+v from congrFun hAff z,hu1,hv,one_mul,add_zero]
  have h:=hConj 0
  rw [hId,hId] at h
  have e:a=a':=by simpa [criticalIter,zero_pow (show d≠0 by omega)] using h
  exact hNe e.symm

end GeneralMultibrot.ActualPrimitiveModelBoundaryFromExteriorMotion
