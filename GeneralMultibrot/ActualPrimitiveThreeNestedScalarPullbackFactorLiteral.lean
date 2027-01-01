/- Three actual compatible adjacent projector restrictions imply
a transverse scalar defining equation on the MIDDLE input slice.
No density of analytic restriction, no rank away from base, and
no assumption of full residual vanishing on a scalar graph.
Independent mathematical inputs: actual outer nontrivial residual,
and rank≤1 of the innermost residual derivative (e.g. by true
noncenter approximation on this same fixed slice). SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
public import GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
public import GeneralMultibrot.ActualPrimitiveNestedScalarGraphRestrictedChord
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
open GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
open GeneralMultibrot.ActualPrimitiveNestedScalarGraphRestrictedChord
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveThreeNestedScalarPullbackFactorLiteral
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E₀ E₁ E₂ E₃:Type*}
  [NormedAddCommGroup E₀][NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁][NormedSpace ℂ E₁][CompleteSpace E₁]
  [NormedAddCommGroup E₂][NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃][NormedSpace ℂ E₃]

theorem actual_three_nested_scalar_pullback_factor_literal [CompleteSpace E₂]
    (ρ₀:E₀→L[ℂ]E₁)(ρ₁:E₁→L[ℂ]E₂)(ρ₂:E₂→L[ℂ]E₃)
    (hρ₁:Injective ρ₁)(hρ₂:Injective ρ₂)
    {p₀:E₀}
    (P₀:E₀→E₁)(P₁:E₁→E₂)(P₂:E₂→E₃)
    (hP₀:AnalyticAt ℂ P₀ p₀)
    (hP₁:AnalyticAt ℂ P₁ (ρ₀ p₀))
    (hP₂:AnalyticAt ℂ P₂ (ρ₁ (ρ₀ p₀)))
    (hBase₀:P₀ p₀=ρ₀ p₀)
    (hBase₁:P₁ (ρ₀ p₀)=ρ₁ (ρ₀ p₀))
    (hBase₂:P₂ (ρ₁ (ρ₀ p₀))=ρ₂ (ρ₁ (ρ₀ p₀)))
    (hComp₀:∀ᶠ q in 𝓝 p₀,P₁ (ρ₀ q)=ρ₁ (P₀ q))
    (hRet₀:∀ᶠ q in 𝓝 p₀,P₁ (P₀ q)=ρ₁ (P₀ q))
    (hComp₁:∀ᶠ q in 𝓝 (ρ₀ p₀),P₂ (ρ₁ q)=ρ₂ (P₁ q))
    (hRet₁:∀ᶠ q in 𝓝 (ρ₀ p₀),P₂ (P₁ q)=ρ₂ (P₁ q))
    (hNon:¬∀ᶠ q in 𝓝 p₀,ρ₀ q-P₀ q=0)
    (hClosure:∀v:E₁,ρ₁ v∈closure (range (ρ₁.comp ρ₀)))
    (hRank:∀v:E₁,(fderiv ℂ (fun q=>ρ₂ q-P₂ q) (ρ₁ (ρ₀ p₀))) (ρ₁ v)≠0→
      ∃ℓ:E₃→L[ℂ]ℂ,ℓ ((fderiv ℂ (fun q=>ρ₂ q-P₂ q) (ρ₁ (ρ₀ p₀))) (ρ₁ v))≠0∧
        ∀ᶠ q in 𝓝 (ρ₀ p₀),
          ℓ ((fderiv ℂ (fun z=>ρ₂ z-P₂ z) (ρ₁ (ρ₀ p₀))) (ρ₁ q-P₁ q))=0→
          (fderiv ℂ (fun z=>ρ₂ z-P₂ z) (ρ₁ (ρ₀ p₀))) (ρ₁ q-P₁ q)=0):
    ∃Ψ:E₁→ℂ,AnalyticAt ℂ Ψ (ρ₀ p₀)∧Ψ (ρ₀ p₀)=0∧
      fderiv ℂ Ψ (ρ₀ p₀)≠0∧(fderiv ℂ Ψ (ρ₀ p₀)).comp ρ₀≠0∧
      (∃α:E₂→L[ℂ]ℂ,(∀q,Ψ q=α (ρ₁ q-P₁ q))∧fderiv ℂ Ψ (ρ₀ p₀)=α.comp ρ₁)∧
      ∀ᶠ q in 𝓝 (ρ₀ p₀),Ψ q=0↔P₁ q=ρ₁ q:=by
  let p₁:=ρ₀ p₀
  let p₂:=ρ₁ p₁
  let B₀:E₀→E₁:=fun q=>ρ₀ q-P₀ q
  let B₁:E₁→E₂:=fun q=>ρ₁ q-P₁ q
  let B₂:E₂→E₃:=fun q=>ρ₂ q-P₂ q
  have hB₀:AnalyticAt ℂ B₀ p₀:=(ρ₀.analyticAt _).sub hP₀
  have hB₁:AnalyticAt ℂ B₁ p₁:=(ρ₁.analyticAt _).sub hP₁
  have hB₂:AnalyticAt ℂ B₂ p₂:=(ρ₂.analyticAt _).sub hP₂
  have hB₁0:B₁ p₁=0:=sub_eq_zero.2 hBase₁.symm
  have hC₀:∀ᶠ q in 𝓝 p₀,B₁ (ρ₀ q)=ρ₁ (B₀ q):=by
    filter_upwards[hComp₀] with q hq
    simp[B₁,B₀,hq,map_sub]
  have hR₀:∀ᶠ q in 𝓝 p₀,B₁ (P₀ q)=0:=by
    filter_upwards[hRet₀] with q hq
    simp[B₁,hq]
  have hC₁:∀ᶠ q in 𝓝 p₁,B₂ (ρ₁ q)=ρ₂ (B₁ q):=by
    filter_upwards[hComp₁] with q hq
    simp[B₂,B₁,hq,map_sub]
  have hR₁:∀ᶠ q in 𝓝 p₁,B₂ (P₁ q)=0:=by
    filter_upwards[hRet₁] with q hq
    simp[B₂,hq]
  obtain ⟨v₀,hv₀,hvN⟩:=actual_analytic_nontrivial_germ_has_line hB₀ hNon
  let q:ℂ→E₀:=fun t=>p₀+t•v₀
  have hq:Tendsto q (𝓝 0) (𝓝 p₀):=by
    have h:Continuous q:=continuous_const.add (continuous_id.smul continuous_const)
    simpa [q] using h.continuousAt.tendsto (x:=(0:ℂ))
  have hU:Tendsto (fun t=>ρ₀ (q t)) (𝓝 0) (𝓝 p₁):=ρ₀.continuous.continuousAt.tendsto.comp hq
  have hV:Tendsto (fun t=>P₀ (q t)) (𝓝 0) (𝓝 p₁):=by
    change Tendsto (fun t=>P₀ (q t)) (𝓝 0) (𝓝 (ρ₀ p₀))
    rw [←hBase₀]
    exact hP₀.continuousAt.tendsto.comp hq
  have hD₁:fderiv ℂ B₁ p₁≠0:=actual_nested_residual_derivative_nonzero_of_curve ρ₁ hρ₁
    hB₁ hU hV hv₀ hvN (hq.eventually hC₀) (hq.eventually hR₀)
  let D₁:=fderiv ℂ B₁ p₁
  let D₂:=fderiv ℂ B₂ p₂
  have hChain:D₂.comp ρ₁=ρ₂.comp D₁:=by
    have hL:HasFDerivAt (B₂∘ρ₁) (D₂.comp ρ₁) p₁:=
      hB₂.differentiableAt.hasFDerivAt.comp _ ρ₁.hasFDerivAt
    have hR:HasFDerivAt (ρ₂∘B₁) (ρ₂.comp D₁) p₁:=
      ρ₂.hasFDerivAt.comp _ hB₁.differentiableAt.hasFDerivAt
    exact hL.unique (hR.congr_of_eventuallyEq hC₁)
  have hD₂:D₂≠0:=by
    intro he
    apply hD₁
    ext v
    apply hρ₂
    have hh:=congrFun (congrArg DFunLike.coe hChain) v
    change D₂ (ρ₁ v)=ρ₂ (D₁ v) at hh
    rw[he] at hh
    simpa using hh.symm
  have hDcomp:D₂.comp ρ₁≠0:=by
    intro he;apply hD₁
    rw[hChain] at he
    ext v;apply hρ₂
    have hh:=congrFun (congrArg DFunLike.coe he) v
    simpa using hh
  obtain ⟨v,hv⟩:∃v:E₁,D₂ (ρ₁ v)≠0:=by
    by_contra! hn;apply hDcomp;ext v;exact hn v
  obtain ⟨ℓ,hℓ,hWeak⟩:=hRank v hv
  let α:=ℓ.comp D₂
  have hDP:D₂.comp (fderiv ℂ P₁ p₁)=0:=by
    have h₂:HasFDerivAt B₂ D₂ (P₁ p₁):=hBase₁.symm ▸ hB₂.differentiableAt.hasFDerivAt
    have h:=h₂.comp p₁ hP₁.differentiableAt.hasFDerivAt
    exact h.unique ((hasFDerivAt_const (0:E₃) p₁).congr_of_eventuallyEq hR₁)
  have hαP:α.comp (fderiv ℂ P₁ p₁)=0:=by
    ext v
    have he:=congrFun (congrArg DFunLike.coe hDP) v
    change D₂ ((fderiv ℂ P₁ p₁) v)=0 at he
    change ℓ (D₂ ((fderiv ℂ P₁ p₁) v))=0
    rw[he,map_zero]
  have hαρ:α.comp ρ₁≠0:=by
    intro he
    exact hℓ (congrFun (congrArg DFunLike.coe he) v)
  let Ψ:E₁→ℂ:=α∘B₁
  have hΨ:AnalyticAt ℂ Ψ p₁:=(α.analyticAt _).comp hB₁
  have hΨ0:Ψ p₁=0:=by simp[Ψ,hB₁0]
  have hDΨ:fderiv ℂ Ψ p₁=α.comp ρ₁:=by
    have he:D₁=ρ₁-fderiv ℂ P₁ p₁:=(ρ₁.hasFDerivAt.sub hP₁.differentiableAt.hasFDerivAt).fderiv
    rw[(α.hasFDerivAt.comp _ hB₁.differentiableAt.hasFDerivAt).fderiv]
    change α.comp D₁=_
    rw[he]
    ext v
    have hPv:=congrFun (congrArg DFunLike.coe hαP) v
    change α ((fderiv ℂ P₁ p₁) v)=0 at hPv
    simp[hPv]
  have hΨN:fderiv ℂ Ψ p₁≠0:=by rw[hDΨ];exact hαρ
  have hPull:(fderiv ℂ Ψ p₁).comp ρ₀≠0:=by
    intro hz
    apply hΨN
    have hIn:closure (range (ρ₁.comp ρ₀))⊆{x:E₂|α x=0}:=by
      apply closure_minimal
      · rintro _ ⟨u,rfl⟩
        have he:=congrFun (congrArg DFunLike.coe hz) u
        rw[hDΨ] at he
        change α (ρ₁ (ρ₀ u))=0
        exact he
      · exact isClosed_eq α.continuous continuous_const
    ext u
    rw[hDΨ]
    exact hIn (hClosure u)
  obtain ⟨v,hv⟩:∃v:E₁,fderiv ℂ Ψ p₁ v≠0:=by
    by_contra! hn
    apply hΨN
    ext v
    exact hn v
  let A:(E₁ × ℂ) →L[ℂ] E₁:=
    ContinuousLinearMap.fst ℂ E₁ ℂ+(ContinuousLinearMap.snd ℂ E₁ ℂ).smulRight v
  have hA(x:E₁ × ℂ):A x=x.1+x.2•v:=by simp[A]
  have hA0:A (p₁,0)=p₁:=by rw[hA,zero_smul,add_zero]
  let G:=Ψ∘A
  have hG:AnalyticAt ℂ G (p₁,0):=
    (hA0.symm ▸ hΨ).comp (A.analyticAt _)
  have hG0:G (p₁,0)=0:=by simp[G,hA0,hΨ0]
  have hGv:fderiv ℂ G (p₁,0) (0,1)≠0:=by
    have hDer:HasFDerivAt Ψ (fderiv ℂ Ψ p₁) (A (p₁,0)):=
      hA0.symm ▸ hΨ.differentiableAt.hasFDerivAt
    rw[(hDer.comp _ A.hasFDerivAt).fderiv]
    simpa [hA] using hv
  obtain ⟨σ,hσ,hσ0,hσEq⟩:=impl hG hG0 hGv
  let C:E₁→E₁:=fun x=>A (p₁+x,σ (p₁+x))
  have hC0:C 0=p₁:=by simp[C,hA,hσ0]
  have hσA:AnalyticAt ℂ (fun x:E₁=>σ (p₁+x)) 0:=
    (show AnalyticAt ℂ σ ((fun x:E₁=>p₁+x) 0) from by simpa using hσ).comp
      (analyticAt_const.add analyticAt_id)
  have hC:AnalyticAt ℂ C 0:=
    (A.analyticAt _).comp ((analyticAt_const.add analyticAt_id).prod hσA)
  have hCont:Tendsto C (𝓝 0) (𝓝 p₁):=hC0 ▸ hC.continuousAt.tendsto
  have hParam:Tendsto (fun x:E₁=>(p₁+x,σ (p₁+x))) (𝓝 0) (𝓝 (p₁,(0:ℂ))):=by
    have ht:Tendsto (fun x:E₁=>p₁+x) (𝓝 0) (𝓝 p₁):=by
      have hShift:Continuous (fun x:E₁=>p₁+x):=by fun_prop
      have hlim:Tendsto (fun x:E₁=>p₁+x) (𝓝 0) (𝓝 (p₁+0)):=
        hShift.continuousAt.tendsto
      rwa[add_zero] at hlim
    have hσT:Tendsto (fun x:E₁=>σ (p₁+x)) (𝓝 0) (𝓝 (σ p₁)):=by
      change Tendsto (σ∘(fun x:E₁=>p₁+x)) (𝓝 0) (𝓝 (σ p₁))
      exact hσ.continuousAt.tendsto.comp ht
    rw[hσ0] at hσT
    exact ht.prodMk_nhds hσT
  have hSc:∀ᶠ x in 𝓝 (0:E₁),Ψ (C x)=0:=by
    filter_upwards[hParam.eventually hσEq] with x hx
    exact hx.2 rfl
  let U:E₁→E₂:=ρ₁∘C
  let V:E₁→E₂:=P₁∘C
  have hUA:AnalyticAt ℂ U 0:=(ρ₁.analyticAt _).comp hC
  have hVA:AnalyticAt ℂ V 0:=by
    have hPC:AnalyticAt ℂ P₁ (C 0):=by
      rw[hC0]
      exact hP₁
    exact hPC.comp hC
  have hU0:U 0=p₂:=by simp[U,hC0,p₂]
  have hV0:V 0=p₂:=by simp[V,hC0,hBase₁,p₁,p₂]
  have hEv:∀ᶠ x:E₁ in 𝓝 0,AnalyticAt ℂ U x∧AnalyticAt ℂ V x∧Ψ (C x)=0:=
    hUA.eventually_analyticAt.and (hVA.eventually_analyticAt.and hSc)
  obtain ⟨a,ha,hBall⟩:=Metric.mem_nhds_iff.1 hEv
  have hChord:∀ᶠ x in 𝓝 (0:E₁),B₂ (U x)-B₂ (V x)=ρ₂ (U x-V x):=by
    filter_upwards[hCont.eventually hC₁,hCont.eventually hR₁] with x hx hy
    rw[show B₂ (U x)=ρ₂ (B₁ (C x)) from hx,show B₂ (V x)=0 from hy,sub_zero]
    rfl
  have hKer:∀ᶠ x in 𝓝 (0:E₁),D₂ (U x-V x)=0:=by
    filter_upwards[hCont.eventually hWeak,hSc] with x hx hxc
    exact hx hxc
  have hZero:=actual_nested_scalar_residual_graph_restricted_chord ha U V B₂ ρ₂ hρ₂ hB₂ hKer
    hU0 hV0 (fun x hx=>(hBall hx).1) (fun x hx=>(hBall hx).2.1) hChord
  have hSig:∀ᶠ x in 𝓝 p₁,Ψ x=0↔σ x=0:=by
    have ht:Tendsto (fun x:E₁=>(x,(0:ℂ))) (𝓝 p₁) (𝓝 (p₁,0)):=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards[ht.eventually hσEq] with x hx
    simpa [G,hA,zero_smul,add_zero] using hx
  refine ⟨Ψ,hΨ,hΨ0,hΨN,hPull,⟨α,fun _=>rfl,hDΨ⟩,?_⟩
  filter_upwards[hSig,ball_mem_nhds p₁ ha] with x hx hxB
  constructor
  · intro h
    have hσx:σ x=0:=hx.1 h
    have hxBall:x-p₁∈ball (0:E₁) a:=by
      simpa [mem_ball,dist_eq_norm] using hxB
    have hCx:C (x-p₁)=x:=by
      have he:p₁+(x-p₁)=x:=by abel
      simp[C,hA,he,hσx]
    have he:=hZero (x-p₁) hxBall
    simpa [U,V,hCx] using he.symm
  · intro h
    simp[Ψ,B₁,h]
end GeneralMultibrot.ActualPrimitiveThreeNestedScalarPullbackFactorLiteral
