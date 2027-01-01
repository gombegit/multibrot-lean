/- Actual compact limit of normalized mates at nearby model
parameters. The common fixed Green collar supplies actual
holomorphic convergence; exterior boundary rigidity (not absence
of limit internal line fields) makes the limiting map affine on
the exterior, so the conjugate returns converge locally to the
original normalized germ up to an affine correction. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedMating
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
namespace GeneralMultibrot.ActualPrimitiveBoundaryMatingLimit
set_option maxHeartbeats 3200000

theorem actual_cross_joint_limit {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {c:ℕ  →  ℂ}(hc:Tendsto c atTop (𝓝 a)){z:ℂ}(hz:z∉filledJuliaSet d a):
    Tendsto (fun u:ℕ × ℂ=>cross d hd a (c u.1) u.2) (atTop ×ˢ 𝓝 z) (𝓝 z):=by
  have hG:=greenPotential_zero_of_mem hd ha
  have hDom:(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z;rw [hG];exact greenPotential_pos_of_not_mem_filled hd hz
  have hΦ:ContinuousAt (globalPhi d hd a) z:=((differentiableOn_globalPhi d hd a).differentiableAt
    ((isOpen_lt continuous_const ((continuous_greenPotential d hd).comp
      (continuous_const.prodMk continuous_id))).mem_nhds (show greenPotential d a 0<greenPotential d a z from hDom))).continuousAt
  have hR:(a,globalPhi d hd a z)∈dynamicalRound d:=by
    change Real.exp (greenPotential d a 0)<‖globalPhi d hd a z‖
    rw [hG,(globalChart d hd).phi_norm _ hDom,Real.exp_lt_exp]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hOpen:IsOpen (dynamicalRound d):=by
    unfold dynamicalRound
    exact isOpen_lt ((continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const)).rexp continuous_snd.norm
  have hC:=((globalChart d hd).chi_cont.continuousAt (hOpen.mem_nhds hR)).tendsto.comp
    ((hc.comp tendsto_fst).prodMk_nhds (hΦ.tendsto.comp tendsto_snd))
  change Tendsto (fun u:ℕ × ℂ=>cross d hd a (c u.1) u.2) (atTop ×ˢ 𝓝 z)
    (𝓝 (globalChi d hd a (globalPhi d hd a z))) at hC
  rwa [(globalChart d hd).chi_phi _ hDom] at hC

/-- Holomorphic equalities outside a compact set extend through
its whole interior inside the same analytic neighborhood. -/
theorem actual_holomorphic_eq_across_compact {P Q:ℂ  →  ℂ}{N K:Set ℂ}
    (hK:IsCompact K)(hN:IsOpen N)(hKN:K⊆N)
    (hP:DifferentiableOn ℂ P N)(hQ:DifferentiableOn ℂ Q N)
    (hEq:∀z∈N,z∉K  →  P z=Q z):
    EqOn P Q N:=by
  have hF:∀z∈frontier K,P z=Q z:=by
    intro z hz
    have hzK:=hK.isClosed.frontier_subset hz
    haveI:NeBot (𝓝[Kᶜ] z):=by
      rw [←mem_closure_iff_nhdsWithin_neBot]
      rw [frontier_eq_closure_inter_closure] at hz
      exact hz.2
    have h1:=((hP.differentiableAt (hN.mem_nhds (hKN hzK))).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s:=Kᶜ))
    have h2:=((hQ.differentiableAt (hN.mem_nhds (hKN hzK))).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s:=Kᶜ))
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hN.mem_nhds (hKN hzK))] with u hu huN
    exact hEq u huN hu
  have hCl:closure (interior K)⊆N:=(closure_minimal interior_subset hK.isClosed).trans hKN
  have hI:EqOn P Q (interior K):=Complex.eqOn_of_eqOn_frontier
    (hK.isBounded.subset interior_subset) (hP.mono hCl).diffContOnCl (hQ.mono hCl).diffContOnCl
    (fun z hz=>hF z (frontier_interior_subset hz))
  intro z hz
  by_cases h:z∈K
  · by_cases hi:z∈interior K
    · exact hI hi
    · exact hF z ⟨subset_closure h,hi⟩
  · exact hEq z hz h

theorem actual_boundary_mating_subsequence {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈frontier (multibrotSet d))
    {K:Set ℂ}(hK:IsCompact K){H:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)
    (hImg:H '' K=filledJuliaSet d a)(hHybrid:∀ᵐ z:ℂ,z∈K  →  DifferentiableAt ℂ H z)
    {O:Set ℂ}(hO:IsOpen O)(hKO:K⊆O){g:ℂ  →  ℂ}(hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a (H z))
    {ξ:ℝ}(hξ:0<ξ)(hCollar:{w|greenPotential d a w<ξ}⊆H '' O)
    {c:ℕ  →  ℂ}(hc:∀j,c j∈multibrotSet d)(hcLim:Tendsto c atTop (𝓝 a)):
    ∃φ:ℕ → ℕ,∃D:ℕ → ℂ≃ₜℂ,∃E:ℂ≃ₜℂ,∃u v:ℂ,∃O₀:Set ℂ,
      StrictMono φ∧u≠0∧IsOpen O₀∧K⊆O₀∧O₀⊆O∧
      (∀j,NoWanderingDomains.IsQCGeometric (D j) β.K)∧
      (∀j,DifferentiableOn ℂ (conjugateIter d (c (φ j)) (D j))
        (D j '' {z|greenPotential d (c (φ j)) z<ξ}))∧
      (∀z∉K,E (H z)=u*z+v)∧
      EqOn (fun z=>conjugateIter d a E (u*z+v)) (fun z=>u*g z+v) O₀∧
      TendstoLocallyUniformlyOn (fun j z=>conjugateIter d (c (φ j)) (D j) (u*z+v))
        (fun z=>u*g z+v) atTop O₀:=by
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
  exact ⟨φ,D∘φ,E,u,v,O₀,hφ,hu,hO₀,hKO₀,inter_subset_left,fun j=>hGeo (φ j),
    fun j=>hDret (φ j),hAff,hEq,
    by exact actual_joint_local_on hQ.continuousOn hJ'⟩

end GeneralMultibrot.ActualPrimitiveBoundaryMatingLimit
