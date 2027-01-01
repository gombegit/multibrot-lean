module
public import GeneralMultibrot.ActualPrimitiveBoundaryMatingLimit
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import GeneralMultibrot.ActualPrimitiveMatingBoundaryAffine
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPrimitiveExteriorMating GeneralMultibrot.ActualPrimitiveNormalizedMating
open GeneralMultibrot.ActualPrimitiveMatingBoundaryAffine GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualPrimitiveBoundaryMatingLimit
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
namespace GeneralMultibrot.ActualPrimitiveBoundaryMatingAnchoredExternal
set_option maxHeartbeats 3200000

theorem actual_boundary_mating_subsequence_anchored_external {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈frontier (multibrotSet d))
    {K:Set ℂ}(hK:IsCompact K){H:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)(hH0:H 0=0)
    (hImg:H '' K=filledJuliaSet d a)(hHybrid:∀ᵐ z:ℂ,z∈K  →  DifferentiableAt ℂ H z)
    {O:Set ℂ}(hO:IsOpen O)(hKO:K⊆O){g:ℂ  →  ℂ}(hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a (H z))
    {ξ:ℝ}(hξ:0<ξ)(hCollar:{w|greenPotential d a w<ξ}⊆H '' O)
    {c:ℕ  →  ℂ}(hc:∀j,c j∈multibrotSet d)(hcLim:Tendsto c atTop (𝓝 a)):
    ∃φ:ℕ → ℕ,∃D:ℕ → ℂ≃ₜℂ,∃E:ℂ≃ₜℂ,∃u v:ℂ,∃O₀:Set ℂ,
      StrictMono φ∧u≠0∧IsOpen O₀∧K⊆O₀∧O₀⊆O∧
      O₀=O∩H⁻¹'{z|greenPotential d a z<ξ}∧
      (fun z:ℂ=>u*z+v) ''K=E '' filledJuliaSet d a∧
      (∀z,Joint (fun j=>D j) E z)∧(∀z,Joint (fun j=>(D j).symm) E.symm z)∧
      (∀j,NoWanderingDomains.IsQCGeometric (D j) β.K)∧
      (∀j,DifferentiableOn ℂ (conjugateIter d (c (φ j)) (D j))
        (D j '' {z|greenPotential d (c (φ j)) z<ξ}))∧
      (∀z∉K,E (H z)=u*z+v)∧
      EqOn (fun z=>conjugateIter d a E (u*z+v)) (fun z=>u*g z+v) O₀∧
      TendstoLocallyUniformlyOn (fun j z=>conjugateIter d (c (φ j)) (D j) (u*z+v))
        (fun z=>u*g z+v) atTop O₀∧v=0∧
      (∀j,∃γ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (D j) γ∧
        D j 0=0∧∀ᵐ z:ℂ,z∈filledJuliaSet d (c (φ j))→DifferentiableAt ℂ (D j) z)∧
      (∀C:Set ℂ,IsCompact C→C⊆O₀→∀ᶠ j in atTop,
        (fun z:ℂ=>u*z+v) '' C⊆D j '' {z|greenPotential d (c (φ j)) z<ξ})∧
      (∀j,DifferentiableOn ℂ (D j∘cross d hd a (c (φ j))∘H) Kᶜ):=by
  have haM: a∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset ha
  choose D δ hD hDK hD0 hD1 hDhyb hDext hDret using fun j=>actual_normalized_mating hd haM (hc j) hH hO hg hConj hξ hCollar
  have hGeo(j:ℕ):NoWanderingDomains.IsQCGeometric (D j) β.K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic β.one_le_K
      (normInf_bound_of_K_le β.one_le_K (hDK j)) (hD j)
  obtain ⟨φ,E,hφ,hE,hJ,hJI⟩:=actual_normalized_QC_subseq_pair hGeo hD0 hD1
  obtain ⟨γ,_,hEQ⟩:=NoWanderingDomains.isQCAnalytic_of_isQCGeometric hE.1 hE
  let F:ℕ → ℂ → ℂ:=fun j=>conjugateIter d (c (φ j)) (D (φ j))
  let G:=conjugateIter d a E
  have hFJ:∀z,Joint F G z:=by
    intro z
    have h1:Tendsto (fun w:ℕ × ℂ=>(D (φ w.1)).symm w.2) (atTop ×ˢ 𝓝 z) (𝓝 (E.symm z)):=hJI z
    have h2:Tendsto (fun w:ℕ × ℂ=>c (φ w.1)) (atTop ×ˢ 𝓝 z) (𝓝 a):=
      (hcLim.comp hφ.tendsto_atTop).comp tendsto_fst
    have h3:Tendsto (fun w:ℕ × ℂ=>criticalIter d (c (φ w.1)) ((D (φ w.1)).symm w.2))
      (atTop ×ˢ 𝓝 z) (𝓝 (criticalIter d a (E.symm z))):=by simpa only [criticalIter] using (h1.pow d).add h2
    exact (hJ _).at tendsto_fst h3
  have hGc:Continuous G:=E.continuous.comp ((by unfold criticalIter;fun_prop:Continuous (criticalIter d a)).comp E.symm.continuous)
  let W:=E '' {z:ℂ|greenPotential d a z<ξ}
  have hGo:IsOpen W:=E.isOpenMap _ (isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hGhol:DifferentiableOn ℂ G W:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    have h1:Tendsto (fun v:ℕ × ℂ=>(D (φ v.1)).symm v.2) (atTop ×ˢ 𝓝 (E w)) (𝓝 w):=by
      have hh:=hJI (E w)
      unfold Joint at hh
      rwa [E.symm_apply_apply] at hh
    have h2:Tendsto (fun v:ℕ × ℂ=>c (φ v.1)) (atTop ×ˢ 𝓝 (E w)) (𝓝 a):=(hcLim.comp hφ.tendsto_atTop).comp tendsto_fst
    have hGlim:=((continuous_greenPotential d hd).tendsto (a,w)).comp (h2.prodMk_nhds h1)
    have hEv:∀ᶠ v:ℕ × ℂ in atTop ×ˢ 𝓝 (E w),DifferentiableAt ℂ (F v.1) v.2:=by
      filter_upwards [hGlim.eventually (Iio_mem_nhds hw)] with v hv
      have hV:IsOpen (D (φ v.1) '' {z:ℂ|greenPotential d (c (φ v.1)) z<ξ}):=
        (D (φ v.1)).isOpenMap _ (isOpen_lt
          ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
      exact (hDret (φ v.1)).differentiableAt (hV.mem_nhds ⟨_,hv,(D (φ v.1)).apply_symm_apply _⟩)
    exact (actual_joint_holomorphic_near hGc hFJ hEv).differentiableWithinAt
  let I:ℕ → ℂ → ℂ:=fun j=>D (φ j)∘cross d hd a (c (φ j))∘H
  have hPre:Kᶜ=H⁻¹'(filledJuliaSet d a)ᶜ:=by
    ext z
    constructor
    · intro hz he
      obtain ⟨v,hv,e⟩:=hImg.symm ▸ he
      exact hz (H.injective e ▸ hv)
    · intro hz hKz
      exact hz (hImg ▸ mem_image_of_mem H hKz)
  have hIJ:∀z∈Kᶜ,Joint I (E∘H) z:=by
    intro z hz
    have hHz:H z∉filledJuliaSet d a:=by
      change z∈H⁻¹'(filledJuliaSet d a)ᶜ
      rwa [←hPre]
    have hCross:=actual_cross_joint_limit hd haM (hcLim.comp hφ.tendsto_atTop) hHz
    have hC:Tendsto (fun v:ℕ × ℂ=>(v.1,H v.2)) (atTop ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (H z)):=
      tendsto_fst.prodMk (H.continuous.continuousAt.tendsto.comp tendsto_snd)
    exact (hJ (H z)).at tendsto_fst (hCross.comp hC)
  have hIhol:DifferentiableOn ℂ (E∘H) Kᶜ:=
    (actual_joint_local_on (E.continuous.comp H.continuous).continuousOn hIJ).differentiableOn
      (Filter.Eventually.of_forall fun j=>by rw [hPre];exact hDext (φ j)) hK.isClosed.isOpen_compl
  have hKW:E '' filledJuliaSet d a⊆W:=image_mono (fun z hz=>by
    change greenPotential d a z<ξ
    rw [greenPotential_zero_of_mem_filled hd hz];exact hξ)
  obtain ⟨u,v,hu,hAff⟩:=actual_boundary_mating_limit_affine_exterior hd ha hH hEQ hImg hHybrid hGo hKW hGhol hK.isClosed.isOpen_compl hIhol
  let A:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ u hu).trans (Homeomorph.addRight v)
  have hA(z:ℂ):A z=u*z+v:=rfl
  have hAD:Differentiable ℂ A:=by have he:(⇑A:ℂ → ℂ)=fun z=>u*z+v:=funext hA;rw [he];fun_prop
  have hImage:A '' K=E '' filledJuliaSet d a:=by
    rw [←hImg,image_image]
    have he:A '' Kᶜ=(H.trans E) '' Kᶜ:=image_congr (fun z hz=> (hAff z hz).symm)
    rw [A.image_compl,(H.trans E).image_compl] at he
    have he':A '' K=(H.trans E) '' K:=compl_injective he
    exact he'
  let O₀:=O∩A⁻¹'W
  have hO₀:IsOpen O₀:=hO.inter (hGo.preimage A.continuous)
  have hKO₀:K⊆O₀:=fun z hz=>⟨hKO hz,hKW (hImage ▸ mem_image_of_mem A hz)⟩
  have hP:DifferentiableOn ℂ (G∘A) O₀:=hGhol.comp hAD.differentiableOn (fun _ hz=>hz.2)
  have hQ:DifferentiableOn ℂ (fun z=>u*g z+v) O₀:=((hg.mono inter_subset_left).const_mul u).add_const v
  have hEq:EqOn (G∘A) (fun z=>u*g z+v) O₀:=actual_holomorphic_eq_across_compact hK hO₀ hKO₀ hP hQ (by
    intro z hz he
    have hF:g z∉K:=by
      intro h
      have hB:H (g z)∈filledJuliaSet d a:=hImg ▸ mem_image_of_mem H h
      rw [hConj z hz.1] at hB
      have he':H z∈filledJuliaSet d a:=by
        rw [←preimage_filledJuliaSet hd a];exact hB
      obtain ⟨w,hw,hw'⟩:=hImg.symm ▸ he'
      exact he (H.injective hw' ▸ hw)
    change G (A z)=u*g z+v
    rw [hA,←hAff z he]
    unfold G conjugateIter
    rw [E.symm_apply_apply,←hConj z hz.1,hAff _ hF])
  have hJ':∀z∈O₀,Joint (fun j z=>F j (A z)) (fun z=>u*g z+v) z:=by
    intro z hz
    have hC:Tendsto (fun w:ℕ × ℂ=>A w.2) (atTop ×ˢ 𝓝 z) (𝓝 (A z)):=A.continuous.continuousAt.tendsto.comp tendsto_snd
    have hT:Joint (fun j z=>F j (A z)) (G∘A) z:=(hFJ (A z)).at tendsto_fst hC
    change Tendsto _ _ (𝓝 (G (A z))) at hT
    have he:G (A z)=u*g z+v:=hEq hz
    rwa [he] at hT
  have hOFixed:O₀=O∩H⁻¹'{z|greenPotential d a z<ξ}:=by
    ext z
    by_cases hz:z∈K
    · have hZO:z∈O₀:=hKO₀ hz
      have hH: H z∈filledJuliaSet d a:=hImg ▸ mem_image_of_mem H hz
      have hG0:greenPotential d a (H z)=0:=greenPotential_zero_of_mem_filled hd hH
      exact ⟨fun _=>⟨hKO hz,by change greenPotential d a (H z)<ξ;rw[hG0];exact hξ⟩,fun _=>hZO⟩
    · change z∈O∩A⁻¹'W↔z∈O∩H⁻¹'{z|greenPotential d a z<ξ}
      constructor
      · rintro ⟨hzO,hzW⟩
        refine ⟨hzO,?_⟩
        obtain ⟨q,hq,hqEq⟩:=hzW
        have he:q=H z:=E.injective (hqEq.trans (hAff z hz).symm)
        change H z ∈ {w | greenPotential d a w < ξ}
        exact he ▸ hq
      · rintro ⟨hzO,hzH⟩
        exact ⟨hzO,⟨H z,hzH,hAff z hz⟩⟩
  have hE0:E 0=0:=tendsto_nhds_unique (hJ 0).pt
    (tendsto_const_nhds.congr (fun j=>(hD0 (φ j)).symm))
  have hKy0:(0:ℂ)∈filledJuliaSet d a:=(mem_multibrotSet_iff_zero_mem_filled d a).1 haM
  have hApre : (0:ℂ) ∈ A '' K := hImage.symm ▸
    (show (0:ℂ)∈E '' filledJuliaSet d a from ⟨0,hKy0,hE0⟩)
  obtain ⟨z₀,hzK,hAz⟩:=hApre
  have hzO:z₀∈O₀:=hKO₀ hzK
  have hzZero:z₀=0:=by
    by_contra hzNe
    have hHzNe:H z₀≠0:=fun he=>hzNe (H.injective (he.trans hH0.symm))
    have hPd:deriv (criticalIter d a) (H z₀)≠0:=by
      rw[(hasDerivAt_criticalIter d a (H z₀)).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hHzNe)
    have hPa:AnalyticAt ℂ (criticalIter d a) (H z₀):=by
      exact (analyticAt_id.pow d).add analyticAt_const
    have hPInv:=hPa.hasStrictDerivAt.eventually_left_inverse hPd
    obtain ⟨N,hNinv,hNo,hNz⟩:=_root_.mem_nhds_iff.1 hPInv
    let W':=O₀∩H⁻¹'N
    have hW'o:IsOpen W':=hO₀.inter (hNo.preimage H.continuous)
    have hzW:z₀∈W':=⟨hzO,hNz⟩
    have hgi:InjOn g W':=by
      intro x hx y hy he
      apply H.injective
      have e:criticalIter d a (H x)=criticalIter d a (H y):=by
        rw[←hConj x hx.1.1,←hConj y hy.1.1,he]
      have hxInv:=hNinv hx.2
      have hyInv:=hNinv hy.2
      simp only [mem_setOf_eq] at hxInv hyInv
      rw[e,hyInv] at hxInv
      exact hxInv.symm
    have hAW:IsOpen (A '' W'):=A.isOpenMap _ hW'o
    have hAWsub:A ''W'⊆W:=by
      rintro _ ⟨z,hz,rfl⟩;exact hz.1.2
    have hGi:InjOn G (A ''W'):=by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
      have ex:G (A x)=u*g x+v:=hEq hx.1
      have ey:G (A y)=u*g y+v:=hEq hy.1
      apply congrArg A
      apply hgi hx hy
      apply mul_left_cancel₀ hu
      exact add_right_cancel (ex.symm.trans (he.trans ey))
    have hzeroAW:(0:ℂ)∈A ''W':=⟨z₀,hzW,hAz⟩
    have hDer:deriv G 0≠0:=ProperExterior.deriv_ne_zero_of_injOn hAW
      (hGhol.mono hAWsub) hGi hzeroAW
    have hGAn:AnalyticAt ℂ G 0:=(hGhol.mono hAWsub).analyticAt (hAW.mem_nhds hzeroAW)
    have hGZero:deriv G 0=0:=by
      simpa only[iteratedDeriv_one] using (actual_mated_critical_derivatives hd E hE0 hGAn).1 1 (by omega) (by omega)
    exact hDer hGZero
  have hv:v=0:=by simpa[hA,hzZero] using hAz
  have hRoom:∀C:Set ℂ,IsCompact C→C⊆O₀→∀ᶠ j in atTop,
      A ''C⊆D (φ j) '' {z|greenPotential d (c (φ j)) z<ξ}:=by
    classical
    intro C hC hCO
    have hLocal:∀z∈O₀,∃V:Set ℂ,IsOpen V∧z∈V∧
        ∀ᶠ j in atTop,∀w∈V,A w∈D (φ j) '' {z|greenPotential d (c (φ j)) z<ξ}:=by
      intro z hz
      have hAin:A z∈W:=hz.2
      obtain ⟨q,hq,hEq⟩:=hAin
      have hArg:Tendsto (fun p:ℕ × ℂ=>A p.2) (atTop×ˢ𝓝 z) (𝓝 (A z)):=
        A.continuous.continuousAt.tendsto.comp tendsto_snd
      have hI:Tendsto (fun p:ℕ × ℂ=>(D (φ p.1)).symm (A p.2)) (atTop×ˢ𝓝 z)
        (𝓝 (E.symm (A z))):=(hJI (A z)).at tendsto_fst hArg
      have hAq:greenPotential d a (E.symm (A z))<ξ:=by rw[←hEq,E.symm_apply_apply];exact hq
      have hP:=((continuous_greenPotential d hd).tendsto (a,E.symm (A z))).comp
        (((hcLim.comp hφ.tendsto_atTop).comp tendsto_fst).prodMk_nhds hI)
      obtain ⟨s,hs,t,ht,hst⟩:=eventually_prod_iff.1 (hP.eventually (Iio_mem_nhds hAq))
      obtain ⟨V,hVt,hVo,hzV⟩:=_root_.mem_nhds_iff.1 ht
      refine ⟨V,hVo,hzV,hs.mono ?_⟩
      intro j hj w hw
      exact ⟨(D (φ j)).symm (A w),hst hj (hVt hw),(D (φ j)).apply_symm_apply _⟩
    choose V hVo hVz hV using fun z:C=>hLocal z (hCO z.2)
    have hCover:C⊆⋃z:C,V z:=fun z hz=>mem_iUnion.2 ⟨⟨z,hz⟩,hVz ⟨z,hz⟩⟩
    obtain ⟨S,hS⟩:=hC.elim_finite_subcover V hVo hCover
    filter_upwards[(Finset.eventually_all S).2 (fun z _=>hV z)] with j hj
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hwS,hw⟩:=mem_iUnion₂.1 (hS hz)
    exact hj w hwS z hw
  exact ⟨φ,D∘φ,E,u,v,O₀,hφ,hu,hO₀,hKO₀,inter_subset_left,hOFixed,hImage,hJ,hJI,fun j=>hGeo (φ j),
    fun j=>hDret (φ j),hAff,hEq,
    actual_joint_local_on hQ.continuousOn hJ',hv,
    (fun j=>⟨δ (φ j),hD (φ j),hD0 (φ j),hDhyb (φ j)⟩),hRoom,
    fun j=>by rw[hPre];exact hDext (φ j)⟩

end GeneralMultibrot.ActualPrimitiveBoundaryMatingAnchoredExternal
