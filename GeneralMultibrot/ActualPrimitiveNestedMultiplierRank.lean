/- Noncenter scalar residual on literally different nested Banach
slices. Input E and output F are not identified; the true linear
restriction rho is retained. Product equality on actual
multiplier leaf and fixed projected multiplier yield a nonzero
rank-one residual derivative, without assuming a same-slice
retraction. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveNestedMultiplierRank
set_option maxHeartbeats 2400000
variable {E F:Type*}
variable [NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][NormedSpace ℂ F]

theorem actual_nested_multiplier_level_kernel
    {p:E}{m:E→ℂ}{B:E→F}
    (hm:AnalyticAt ℂ m p)(hB:AnalyticAt ℂ B p)
    (hZ:∀ᶠ q in 𝓝 p,m q=m p→B q=0)
    {v:E}(hv:fderiv ℂ m p v≠0)
    {a:E}(ha:fderiv ℂ m p a=0):
    fderiv ℂ B p a=0:=by
  let L:ℂ × ℂ →L[ℂ] E:=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight a+
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  have hL(q:ℂ × ℂ):L q=q.1•a+q.2•v:=by simp[L]
  have hL0:L (0,0)=0:=by simp[hL]
  let fLocal(q:ℂ × ℂ):ℂ:=m (p+L q)-m p
  have hP0:p+L (0,0)=p:=by rw[hL0,add_zero]
  have hLin:AnalyticAt ℂ (fun q : ℂ × ℂ => p+L q) (0,0):=
    (analyticAt_const (v:=p) (x:=((0:ℂ),(0:ℂ)))).add (L.analyticAt _)
  have hFA:AnalyticAt ℂ fLocal (0,0):=by
    exact (hm.comp_of_eq hLin hP0).sub analyticAt_const
  have hFD:HasFDerivAt fLocal ((fderiv ℂ m p).comp L) (0,0):=by
    have hMD:HasFDerivAt m (fderiv ℂ m p) (p+L (0,0)):=hP0.symm ▸ hm.differentiableAt.hasFDerivAt
    exact (hMD.comp (0,0) (L.hasFDerivAt.const_add p)).sub_const _
  have hFv:fderiv ℂ fLocal (0,0) (0,1)≠0:=by
    rw[hFD.fderiv]
    simpa[hL] using hv
  obtain ⟨ξ,hξ,hξ0,hEq⟩:=impl hFA (by simp[fLocal,hP0]) hFv
  let c(t:ℂ):E:=p+L (t,ξ t)
  have hc0:c 0=p:=by simp[c,hξ0,hL0]
  have hNear:Tendsto (fun t:ℂ=>(t,ξ t)) (𝓝 0) (𝓝 ((0:ℂ),(0:ℂ))):=by
    simpa[hξ0] using continuousAt_id.tendsto.prodMk_nhds hξ.continuousAt.tendsto
  have hcCont:Tendsto c (𝓝 0) (𝓝 p):=by
    rw [← hP0]
    exact hLin.continuousAt.tendsto.comp hNear
  have hM:∀ᶠ t in 𝓝 (0:ℂ),m (c t)=m p:=by
    filter_upwards[hNear.eventually hEq] with t ht
    exact sub_eq_zero.1 (ht.2 rfl)
  have hCurve:HasDerivAt c (L (1,deriv ξ 0)) 0:=
    (L.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℂ)).prodMk
      hξ.differentiableAt.hasDerivAt)).const_add p
  have hmCurve:HasDerivAt (m∘c) (fderiv ℂ m p (L (1,deriv ξ 0))) 0:=by
    have hAt:HasFDerivAt m (fderiv ℂ m p) (c 0):=by rw[hc0];exact hm.differentiableAt.hasFDerivAt
    exact hAt.comp_hasDerivAt 0 hCurve
  have hmZero:=hmCurve.unique ((hasDerivAt_const 0 (m p)).congr_of_eventuallyEq hM)
  have hξD:deriv ξ 0=0:=by
    have he:deriv ξ 0*fderiv ℂ m p v=0:=by
      rw[hL,map_add,map_smul,map_smul,ha,smul_zero,zero_add,smul_eq_mul] at hmZero
      exact hmZero
    exact (mul_eq_zero.1 he).resolve_right hv
  have hBzero:∀ᶠ t in 𝓝 (0:ℂ),B (c t)=0:=by
    filter_upwards[hcCont.eventually hZ,hM] with t ht hm'
    exact ht hm'
  have hBCurve:HasDerivAt (B∘c) (fderiv ℂ B p (L (1,deriv ξ 0))) 0:=by
    have hAt:HasFDerivAt B (fderiv ℂ B p) (c 0):=by rw[hc0];exact hB.differentiableAt.hasFDerivAt
    exact hAt.comp_hasDerivAt 0 hCurve
  have hBZ:=hBCurve.unique ((hasDerivAt_const (0:ℂ) (0:F)).congr_of_eventuallyEq hBzero)
  simpa only[hL,hξD,one_smul,zero_smul,add_zero] using hBZ


theorem actual_nested_rank_one_multiplier_residual
    {p:E}{ρ:E →L[ℂ] F}{P:E→F}{Lambda:F→ℂ}
    (hP:AnalyticAt ℂ P p)(hBase:P p=ρ p)
    (hLambda:AnalyticAt ℂ Lambda (ρ p))
    (hFixed:∀ᶠ q in 𝓝 p,Lambda (P q)=Lambda (ρ p))
    (hProd:∀ᶠ q in 𝓝 p,Lambda (ρ q)=Lambda (ρ p)→P q=ρ q)
    {v:E}(hv:(fderiv ℂ Lambda (ρ p)) (ρ v)≠0):
    ∃α:E →L[ℂ] ℂ,∃w:F,w≠0∧α v≠0∧
      fderiv ℂ (fun q=>ρ q-P q) p=α.smulRight w:=by
  let m:E→ℂ:=Lambda∘ρ
  let B:E→F:=fun q=>ρ q-P q
  let α:E →L[ℂ] ℂ:=(fderiv ℂ Lambda (ρ p)).comp ρ
  have hm:AnalyticAt ℂ m p:=hLambda.comp (ρ.analyticAt _)
  have hB:AnalyticAt ℂ B p:=(ρ.analyticAt _).sub hP
  have hdM:fderiv ℂ m p=α:=
    (hLambda.differentiableAt.hasFDerivAt.comp p ρ.hasFDerivAt).fderiv
  have hαv:α v≠0:=hv
  have hZ:∀ᶠ q in 𝓝 p,m q=m p→B q=0:=hProd.mono fun q hq he=>
    sub_eq_zero.2 (hq he).symm
  have hKer:∀a:E,α a=0→fderiv ℂ B p a=0:=by
    intro a ha
    exact actual_nested_multiplier_level_kernel hm hB hZ
      (by rw[hdM];exact hαv) (by rw[hdM];exact ha)
  have hLambdaP:HasFDerivAt (Lambda∘P) ((fderiv ℂ Lambda (ρ p)).comp (fderiv ℂ P p)) p:=by
    have hh:HasFDerivAt Lambda (fderiv ℂ Lambda (ρ p)) (P p):=hBase.symm ▸ hLambda.differentiableAt.hasFDerivAt
    exact hh.comp p hP.differentiableAt.hasFDerivAt
  have hLambdaP0:(fderiv ℂ Lambda (ρ p)).comp (fderiv ℂ P p)=0:=
    hLambdaP.unique ((hasFDerivAt_const (Lambda (ρ p)) p).congr_of_eventuallyEq hFixed)
  let A:=fderiv ℂ B p
  have hAeq:A=ρ-fderiv ℂ P p:=(ρ.hasFDerivAt.sub hP.differentiableAt.hasFDerivAt).fderiv
  have hAv:A v≠0:=by
    intro he
    have ht:(fderiv ℂ Lambda (ρ p)) (A v)=α v:=by
      rw[hAeq]
      change (fderiv ℂ Lambda (ρ p)) (ρ v - (fderiv ℂ P p) v) = α v
      rw[map_sub]
      have h0:=congrFun (congrArg DFunLike.coe hLambdaP0) v
      change (fderiv ℂ Lambda (ρ p)) ((fderiv ℂ P p) v)=0 at h0
      rw[h0,sub_zero];rfl
    exact hαv (by rw[←ht,he,map_zero])
  let w:F:=(α v)⁻¹•A v
  have hw:w≠0:=smul_ne_zero (inv_ne_zero hαv) hAv
  refine ⟨α,w,hw,hαv,?_⟩
  ext a
  let k:E:=a-(α a/α v)•v
  have hk:α k=0:=by
    dsimp[k];rw[map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hαv,sub_self]
  have h0:=hKer k hk
  change A (a-(α a/α v)•v)=0 at h0
  rw[map_sub,map_smul,sub_eq_zero] at h0
  change A a=α a•w
  unfold w
  rw[h0,smul_smul,div_eq_mul_inv]

end GeneralMultibrot.ActualPrimitiveNestedMultiplierRank
