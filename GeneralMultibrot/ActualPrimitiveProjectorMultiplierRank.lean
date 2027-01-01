/- Rank one of the residual at its OWN marked noncenter
multiplier patch. Actual local same-hybrid/external uniqueness
supplies the zero set; equality of external germs alone does not.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
public import GeneralMultibrot.ActualPrimitiveBanachSlice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveProjectorMultiplierRank
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

/-- The projector really fixes just the points with the specified
hybrid label, once the same-label and same-external uniqueness
has been established by actual marked gluing. -/
theorem actual_projector_residual_zero
    {U:Set E}{C:E→Prop}{Ext:E→E→Prop}{P:E→E}
    (hProj:∀q∈U,C (P q)∧Ext q (P q))
    (hUnique:∀q∈U,C q→C (P q)→Ext q (P q)→P q=q):
    ∀q∈U,((q-P q=0)↔C q):=by
  intro q hq
  constructor
  · intro he
    have h:=sub_eq_zero.1 he
    rw[h]
    exact (hProj q hq).1
  · intro hc
    rw[hUnique q hq hc (hProj q hq).1 (hProj q hq).2,sub_self]

/-- A holomorphic residual vanishing on the local multiplier
level has differential zero in every tangent direction of that
level. Proof uses the checked scalar implicit theorem in the
actual direction v of nonzero multiplier derivative. -/
theorem actual_multiplier_level_kernel
    {p:E}{m:E→ℂ}{B:E→E}
    (hm:AnalyticAt ℂ m p)(hB:AnalyticAt ℂ B p)
    (hZ:∀ᶠ q in 𝓝 p,m q=m p→B q=0)
    {v:E}(hv:fderiv ℂ m p v≠0)
    {a:E}(ha:fderiv ℂ m p a=0):
    fderiv ℂ B p a=0:=by
  let L : (ℂ × ℂ) →L[ℂ] E :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight a+
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  have hL(q:ℂ × ℂ):L q=q.1•a+q.2•v:=by simp[L]
  have hL0:L (0,0)=0:=by simp[hL]
  let F(q:ℂ × ℂ):ℂ:=m (p+L q)-m p
  have hP0:p+L (0,0)=p:=by rw[hL0,add_zero]
  have hInner : AnalyticAt ℂ (fun q : ℂ × ℂ => p + L q) (0,0) :=
    analyticAt_const.add (L.analyticAt _)
  have hOuter : AnalyticAt ℂ m (p + L (0,0)) := hP0.symm ▸ hm
  have hFA : AnalyticAt ℂ F (0,0) := (hOuter.comp (f := fun q : ℂ × ℂ => p + L q) (x := (0,0)) hInner).sub analyticAt_const
  have hFD:HasFDerivAt F ((fderiv ℂ m p).comp L) (0,0):=by
    have hMD:HasFDerivAt m (fderiv ℂ m p) (p+L (0,0)):=hP0.symm ▸ hm.differentiableAt.hasFDerivAt
    exact (hMD.comp (0,0) (L.hasFDerivAt.const_add p)).sub_const _
  have hFv:fderiv ℂ F (0,0) (0,1)≠0:=by
    rw[hFD.fderiv]
    simpa[hL] using hv
  obtain ⟨ξ,hξ,hξ0,hEq⟩:=impl hFA (by simp[F,hP0]) hFv
  let c(t:ℂ):E:=p+L (t,ξ t)
  have hc0:c 0=p:=by simp[c,hξ0,hL0]
  have hNear:Tendsto (fun t:ℂ=>(t,ξ t)) (𝓝 0) (𝓝 ((0:ℂ),(0:ℂ))):=by
    simpa[hξ0] using continuousAt_id.tendsto.prodMk_nhds hξ.continuousAt.tendsto
  have hcCont:Tendsto c (𝓝 0) (𝓝 p):=by
    simpa only [c, Function.comp_def, hP0] using hInner.continuousAt.tendsto.comp hNear
  have hM:∀ᶠ t in 𝓝 (0:ℂ),m (c t)=m p:=by
    filter_upwards[hNear.eventually hEq] with t ht
    exact sub_eq_zero.1 (ht.2 rfl)
  have hCurve:HasDerivAt c (L (1,deriv ξ 0)) 0:=
    (L.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℂ)).prodMk
      hξ.differentiableAt.hasDerivAt)).const_add p
  have hmCurve:HasDerivAt (m∘c) (fderiv ℂ m p (L (1,deriv ξ 0))) 0:=by
    have hmd:HasFDerivAt m (fderiv ℂ m p) (c 0):=by
      rw[hc0];exact hm.differentiableAt.hasFDerivAt
    exact hmd.comp_hasDerivAt 0 hCurve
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
    have hBd:HasFDerivAt B (fderiv ℂ B p) (c 0):=by
      rw[hc0];exact hB.differentiableAt.hasFDerivAt
    exact hBd.comp_hasDerivAt 0 hCurve
  have hBZ:=hBCurve.unique ((hasDerivAt_const (0:ℂ) (0:E)).congr_of_eventuallyEq hBzero)
  simpa only[hL,hξD,one_smul,zero_smul,add_zero] using hBZ

/-- The actual residual identity-minus-projector has rank exactly
one AT ITS FIXED noncenter patch when the projected multiplier
is constant and local fixed points are exactly that multiplier
level. The formula states an actual nonzero rank-one operator
rather than assuming its rank. -/
theorem actual_projector_multiplier_rank_one
    {p:E}{m:E→ℂ}{P:E→E}
    (hm:AnalyticAt ℂ m p)(hP:AnalyticAt ℂ P p)(hP0:P p=p)
    (hZ:∀ᶠ q in 𝓝 p,m q=m p→P q=q)
    (hConst:∀ᶠ q in 𝓝 p,m (P q)=m p)
    {v:E}(hv:fderiv ℂ m p v≠0):
    ∃w:E,fderiv ℂ m p w=1∧
      fderiv ℂ (fun q=>q-P q) p=(fderiv ℂ m p).smulRight w:=by
  let B(q:E):E:=q-P q
  let L:=fderiv ℂ m p
  let D:=fderiv ℂ B p
  have hB:AnalyticAt ℂ B p:=analyticAt_id.sub hP
  have hBZ:∀ᶠ q in 𝓝 p,m q=m p→B q=0:=hZ.mono fun q h hq=>sub_eq_zero.2 (h hq).symm
  let v₀:=(L v)⁻¹•v
  have hv₀:L v₀=1:=by
    dsimp[v₀]
    rw[map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  have hKer:∀a:E,L a=0→D a=0:=fun a ha=>
    actual_multiplier_level_kernel hm hB hBZ hv ha
  have hDP:HasFDerivAt P (fderiv ℂ P p) p:=hP.differentiableAt.hasFDerivAt
  have hComp:HasFDerivAt (m∘P) (L.comp (fderiv ℂ P p)) p:=by
    have hmAt:HasFDerivAt m L (P p):=by
      rw[hP0];exact hm.differentiableAt.hasFDerivAt
    exact hmAt.comp p hDP
  have hConstEq:(m∘P)=ᶠ[𝓝 p](fun _=>m p):=hConst
  have hC:L.comp (fderiv ℂ P p)=0:=hComp.unique
    ((hasFDerivAt_const (m p) p).congr_of_eventuallyEq hConstEq)
  have hD:D=ContinuousLinearMap.id ℂ E-fderiv ℂ P p:=
    ((hasFDerivAt_id p).sub hDP).fderiv
  let w:=D v₀
  have hw:L w=1:=by
    dsimp[w]
    rw[hD]
    change L (v₀-fderiv ℂ P p v₀)=1
    rw[map_sub,hv₀]
    have h0:=congrArg (fun A:E→L[ℂ]ℂ=>A v₀) hC
    change L (fderiv ℂ P p v₀)=0 at h0
    rw[h0,sub_zero]
  refine ⟨w,hw,?_⟩
  ext a
  have hK:L (a-L a•v₀)=0:=by rw[map_sub,map_smul,hv₀,smul_eq_mul,mul_one,sub_self]
  have he:=hKer _ hK
  rw[map_sub,map_smul] at he
  exact sub_eq_zero.1 he

/-- A genuine local analytic retraction onto a proper class has
nonzero residual derivative at its fixed point, provided every
neighborhood contains a point outside that class. This is not
a conclusion of rank-at-most-one or compactness alone. -/
theorem actual_projector_residual_nonzero
    {p:E}{P:E→E}(hP:AnalyticAt ℂ P p)(hP0:P p=p)
    (hRetract:∀ᶠ q in 𝓝 p,P (P q)=P q)
    (hFar:∃ᶠ q in 𝓝 p,P q≠q):
    fderiv ℂ (fun q=>q-P q) p≠0:=by
  intro hZero
  have hD:fderiv ℂ (fun q=>q-P q) p=
      ContinuousLinearMap.id ℂ E-fderiv ℂ P p:=
    ((hasFDerivAt_id p).sub hP.differentiableAt.hasFDerivAt).fderiv
  have hId:fderiv ℂ P p=ContinuousLinearMap.id ℂ E:=by
    rw[hD] at hZero
    exact (sub_eq_zero.1 hZero).symm
  let I: E≃L[ℂ]E:=ContinuousLinearEquiv.refl ℂ E
  have hSD:HasStrictFDerivAt P (I:E→L[ℂ]E) p:=by
    rw[←show fderiv ℂ P p=(I:E→L[ℂ]E) from hId]
    exact hP.hasStrictFDerivAt
  have hInv:=hSD.eventually_left_inverse
  have hNear:Tendsto P (𝓝 p) (𝓝 p):=by
    simpa only[hP0] using hP.continuousAt.tendsto
  have hEq:∀ᶠ q in 𝓝 p,P q=q:=by
    filter_upwards[hInv,hNear.eventually hInv,hRetract] with q hq hPq he
    rw[he,hq] at hPq
    exact hPq.symm
  exact hFar (hEq.mono fun q he hne=>hne he)

end GeneralMultibrot.ActualPrimitiveProjectorMultiplierRank
