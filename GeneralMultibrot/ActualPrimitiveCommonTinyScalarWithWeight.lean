/- Construct the tiny canonical scalar at the exact common recovered
weak limit, inside both old target regions and the fixed inner source
disc of the genuine compact larger frame. Its zero germ produces the
uniform re-sewn class on the same common Tan domain. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
public import GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom
public import GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
public import GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
public import GeneralMultibrot.ActualPrimitiveOriginalNormalizedReturnJet
public import GeneralMultibrot.ActualPrimitiveSameCoreScalarUnitCommon
public import GeneralMultibrot.ActualReturnAnalyticCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
open GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
open GeneralMultibrot.ActualPrimitiveOriginalNormalizedReturnJet
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveSameCoreScalarUnitCommon
open GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom
open GeneralMultibrot.ActualReturnAnalyticCollars
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
namespace GeneralMultibrot.ActualPrimitiveCommonTinyScalarWithWeight
set_option autoImplicit false
set_option maxHeartbeats 7000000

private theorem actual_projection_base_transport_proj
    {d:ℕ}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{p q:Tan d X}
    (hp:p=q){a' a h b c e:ℝ}{χ:ℂ→ℝ}
    (P:Projection d y H X p a' a h b c e χ):
    (hp ▸ P : Projection d y H X q a' a h b c e χ).proj=P.proj:=by
  subst q
  rfl

theorem actual_common_tiny_scalar_with_weight
    {d:ℕ}(hd:2≤d){X:Set ℂ}(hX:IsOpen X)(hXb:Bornology.IsBounded X)(hX0:(0:ℂ)∈X)
    {q₀:Tan d X}(L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    {r₀ ρ₀ σ b₀ M₀:ℝ}(hr₀:0<r₀)(hr₀1:r₀<1)
    (hρ0:0≤ρ₀)(hσ0:(1:ℝ)/2<σ)(hσ1:σ<1)(hσρ:ρ₀<σ^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    (hBound:∀z∈closure L.U,‖L.target.ψ z‖≤ρ₀)
    (hSource:b₀≤‖deriv L.source.φ 0‖)
    (hTarget:∀α∈closedBall (0:ℂ) (1/2),‖deriv L.target.φ α‖≤M₀)
    (hKsmall:fill L⊆L.source.φ ''ball (0:ℂ) r₀)
    {y:ℂ}(hy:y∈frontier (multibrotSet d))(hy0:y≠0)
    (J:ℂ≃ₜℂ)(β:BeltramiCoeff)(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''fill L=filledJuliaSet d y)
    (hAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z)
    {O Q₁ Q₂:Set ℂ}(hO:IsOpen O)(hQ₁:IsOpen Q₁)(hQ₂:IsOpen Q₂)
    (hKO:fill L⊆O)(hKQ₁:fill L⊆Q₁)(hKQ₂:fill L⊆Q₂)(hOX:O⊆X)
    (hConj:∀z∈O,J (fn q₀ z)=criticalIter d y (J z))
    {Δ ξ:ℝ}(hUniform:∀{F:ℂ→ℂ}(M:Frame d F)(hZero:(0:ℂ)∈fill M)
      (hCut:∀z∈closure M.U,‖M.target.ψ z‖≤(1+ρ₀/σ^d)/2)
      (hRat:‖deriv M.target.φ 0‖≤(4*M₀/b₀)*‖deriv M.source.φ 0‖)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill M=filledJuliaSet d y)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill M⊆O)
      (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J₀ z),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill M=filledJuliaSet d y∧
        (∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z))):
    ∃B:BoundaryScalar d y X q₀,B.H=J.symm∧AnalyticAt ℂ B.eval q₀∧B.eval q₀=0∧fderiv ℂ B.eval q₀≠0∧
      (∀ᶠ q in 𝓝 q₀,B.eval q=0→
        ∃K:Set ℂ,IsPreconnected K∧(0:ℂ)∈K∧K⊆Q₁∧K⊆Q₂∧MapsTo (fn q) K K∧
          ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
            J ''K=filledJuliaSet d y∧(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)∧
            (∀z,greenPotential d y (J z)<ξ→J (fn q z)=criticalIter d y (J z))):=by
  let H:=J.symm
  obtain ⟨γ,hH,hHAE⟩:=actual_inverse_hybrid_AE_full_core hJ hMap hAE
  have hH0:H 0=0:=J.injective (by rw[J.apply_symm_apply,hJ0])
  have hHMap:H ''filledJuliaSet d y=fill L:=by
    rw[←hMap,image_image];simp[H]
  let Wsmall:=L.source.φ ''ball (0:ℂ) r₀
  have hWsmall:IsOpen Wsmall:=(actual_analytic_subdisk L.source ⟨hr₀,hr₀1⟩).1
  let S:=O∩Q₁∩Q₂∩Wsmall
  have hS:IsOpen S:=((hO.inter hQ₁).inter hQ₂).inter hWsmall
  have hKS:fill L⊆S:=subset_inter (subset_inter (subset_inter hKO hKQ₁) hKQ₂) hKsmall
  have hKS':H ''filledJuliaSet d y⊆S:=by rw[hHMap];exact hKS
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨t,ht,ht1,hCap⟩:=actual_positive_mated_cap_inside_core_neighborhood hd hyM H hS hKS'
    (E:=1) zero_lt_one
  let U:=cap d y H (t/2)
  obtain ⟨hUo,hUs,hUb,hUc,hUcl,hU0'⟩:=actual_mated_open_cap hd hyM H (half_pos ht)
  have hU0:(0:ℂ)∈U:=hH0 ▸ hU0'
  have hUcap:closure U⊆cap d y H (3*t/4):=fun z hz=>(hUcl hz).trans_lt (show t/2<3*t/4 by linarith only [ht])
  have hCapS:cap d y H (3*t/4)⊆S:=fun z hz=>hCap (subset_closure
    (show z∈cap d y H t from hz.trans (show 3*t/4<t by linarith only [ht])))
  have hSO:S⊆O:=fun z hz=>hz.1.1.1
  have hUO:closure U⊆O:=hUcap.trans (hCapS.trans hSO)
  have hU:U⊆X:=subset_closure.trans (hUO.trans hOX)
  let qU:=tanRestrict hU q₀
  have hBase:EqOn (fn q₀) (conjugateIter d y H) O:=by
    intro z hz
    apply J.injective
    change J (fn q₀ z)=J (J.symm (criticalIter d y (H.symm z)))
    rw[hConj z hz,J.apply_symm_apply]
    rfl
  have hBaseU:EqOn (fn qU) (conjugateIter d y H) (closure U):=by
    intro z hz
    rw[fn_tanRestrict_eq hU q₀ hz]
    exact hBase (hUO hz)
  have hHol:DifferentiableOn ℂ (conjugateIter d y H) (cap d y H (3*t/4)):=
    ((fn_diff q₀).1.mono (hCapS.trans (hSO.trans hOX))).congr
      (fun z hz=>(hBase (hSO (hCapS hz))).symm)
  have hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ):=by
    have hFnA:AnalyticAt ℂ (fn q₀) 0:=((fn_diff q₀).1.analyticOnNhd hX) _ hX0
    have hN:=fn_nrm (by omega:0<d) hX hX0 q₀
    have hD:=actual_nrm_jet_public (by omega:0<d) hFnA hN
    have h0O:(0:ℂ)∈O:=hUO (subset_closure hU0)
    have hEq:(fn q₀)=ᶠ[𝓝 (0:ℂ)] conjugateIter d y H:=
      Filter.eventually_of_mem (hO.mem_nhds h0O) fun z hz=>hBase hz
    rw[hH0,←hEq.iteratedDeriv_eq d]
    exact hD
  obtain ⟨e,h,b,c,a',a,χ,he,he21,he10,he0,ha',haa,hOrd,hc0,hc1,hc2,hχ,A,B,C,Γ,
    hComp₀,hRet₀,hComp₁,hRet₁,Ψ,hΨ,hΨ0,hΨD,hΨPull,hα,hAny,hClass⟩:=
    actual_boundary_nondegenerate_any_common_scalar_literal hd hy hH hH0 hHAE
      hUo hUb hU0 (ξ:=t/4) (ξext:=3*t/4) (by positivity) (by linarith only [ht])
      (fun z hz=>hz.trans (show t/4<t/2 by linarith only [ht])) hUcap hHol qU hBaseU hJet
  let V:=cap d y H (e 0)
  let hVX:V⊆X:=A.sub.trans hU
  let ρ:=tanRestrict (d:=d) hVX
  let p:=tanRestrict A.sub qU
  have hp:p=ρ q₀:=congrFun (congrArg DFunLike.coe (tanRestrict_comp A.sub hU)) q₀
  let P:Projection d y H V (ρ q₀) a' a (h 1) (b 1) (c 1) (e 1) (χ 1):=hp ▸ B
  have hPproj:P.proj=B.proj:=actual_projection_base_transport_proj hp B
  have hPsub:P.sub=B.sub:=Subsingleton.elim _ _
  have hClass':∀ᶠ q in 𝓝 (ρ q₀),Ψ q=0↔P.proj q=tanRestrict P.sub q:=by
    rw[hPproj,hPsub,←hp]
    exact hClass
  have hSmall:cap d y H (e 1)⊆S:=fun z hz=>
    hCapS (hz.trans (he10.trans (he0.trans (show t/4<3*t/4 by linarith only [ht]))))
  have hWcap:cap d y H (e 1)⊆L.source.φ ''closedBall (0:ℂ) r₀:=
    (show cap d y H (e 1)⊆Wsmall from fun z hz=>(hSmall hz).2).trans (image_mono ball_subset_closedBall)
  have hRoom:=actual_tiny_fixed_larger_frame_room hd hX hX0 hVX L hUX hr₀ hr₀1 hρ0 hσ0 hσ1 hσρ
    hb₀ hM₀ hBound hSource hTarget hyM hy0 (he 1)
    ((he 1).trans ((hOrd 1).2.1.trans ((hOrd 1).2.2.1.trans (hOrd 1).2.2.2.1))) P hWcap hUniform
  let f:=Ψ∘ρ
  have hΨ':AnalyticAt ℂ Ψ (ρ q₀):=hp ▸ hΨ
  have hf:AnalyticAt ℂ f q₀:=hΨ'.comp (ρ.analyticAt q₀)
  have hf0:f q₀=0:=by change Ψ (ρ q₀)=0;rw[←hp];exact hΨ0
  have hfD:fderiv ℂ f q₀≠0:=by
    rw[fderiv_comp q₀ hΨ'.differentiableAt ρ.differentiableAt,ρ.fderiv,←hp]
    exact hAny hXb hVX
  let B':BoundaryScalar d y X q₀:={
    H:=H,β:=γ,qc:=hH,zero:=hH0,ae:=hHAE,O:=O,Oopen:=hO,Osub:=hOX,
    core:=hHMap.symm ▸ hKO,conj:=hBase,s:=e 0,e:=e 1,a':=a',a:=a,
    h:=h 1,b:=b 1,c:=c 1,epos:=he 1,χ:=χ 1,sub:=hVX,P:=P,Ψ:=Ψ,
    ana:=hΨ',atZero:=hf0,
    transv:=by
      intro Z hZ hVZ
      exact hAny hZ hVZ,
    fixed:=hClass'}
  refine ⟨B',rfl,hf,hf0,hfD,?_⟩
  filter_upwards[hRoom,ρ.continuous.continuousAt.tendsto.eventually hClass'] with q hq hqClass
  intro hz
  obtain ⟨K,hK,hKc,hK0,hKW,hInv,J',β',hJ',hJ'K,hJ'0,hMap',hAE',hConj'⟩:=hq (hqClass.1 hz)
  exact ⟨K,hKc,hK0,(fun z hz=>(hSmall (hKW hz)).1.1.2),
    (fun z hz=>(hSmall (hKW hz)).1.2),hInv,J',β',hJ',hJ'K,hJ'0,hMap',hAE',hConj'⟩
end GeneralMultibrot.ActualPrimitiveCommonTinyScalarWithWeight
