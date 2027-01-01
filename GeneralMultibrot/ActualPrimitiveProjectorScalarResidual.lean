/- Convert the actual rank-one analytic retraction residual into
one exact scalar defining equation of its marked class. The
rank-one differential is used at the fixed point only; local
retraction gives the full zero-set equivalence.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectorRankLimit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveProjectorRankLimit
namespace GeneralMultibrot.ActualPrimitiveProjectorScalarResidual
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

/-- If D(id−P)=α⊗w is nonzero at the actual fixed point, choose
a genuine linear coordinate ℓ with ℓ w=1. The map
J(q)=P(q)+ℓ(q−P(q))w has derivative identity there and is
locally injective. Retraction then forces scalar residual zero
to coincide with the whole residual zero set. -/
theorem actual_scalar_residual_of_rank_one
    {p:E}{P:E→E}(hP:AnalyticAt ℂ P p)(hP0:P p=p)
    (hRet:∀ᶠ q in 𝓝 p,P (P q)=P q)
    {α ℓ:E→L[ℂ]ℂ}{w: E}
    (hRank:fderiv ℂ (fun q=>q-P q) p=α.smulRight w)
    (hℓ:ℓ w=1):
    let Ψ(q:E):ℂ:=ℓ (q-P q)
    AnalyticAt ℂ Ψ p∧Ψ p=0∧fderiv ℂ Ψ p=α∧
    (∀ᶠ q in 𝓝 p,Ψ q=0↔P q=q):=by
  dsimp only
  let B(q:E):E:=q-P q
  let Ψ(q:E):ℂ:=ℓ (B q)
  let J(q:E):E:=P q+Ψ q•w
  have hB:AnalyticAt ℂ B p:=analyticAt_id.sub hP
  have hΨ:AnalyticAt ℂ Ψ p:=(ℓ.analyticAt _).comp hB
  have hΨ0:Ψ p=0:=by simp[Ψ,B,hP0]
  have hΨD:fderiv ℂ Ψ p=α:=by
    have he:HasFDerivAt Ψ (ℓ.comp (α.smulRight w)) p:=by
      apply ℓ.hasFDerivAt.comp p
      exact hRank ▸ hB.differentiableAt.hasFDerivAt
    rw[he.fderiv]
    ext v
    simp[hℓ]
  have hJ:AnalyticAt ℂ J p:=hP.add (hΨ.smul analyticAt_const)
  have hDP:fderiv ℂ P p+(α.smulRight w)=ContinuousLinearMap.id ℂ E:=by
    have he:fderiv ℂ B p=ContinuousLinearMap.id ℂ E-fderiv ℂ P p:=
      ((hasFDerivAt_id p).sub hP.differentiableAt.hasFDerivAt).fderiv
    rw[hRank] at he
    rw[he]
    abel
  have hJD:fderiv ℂ J p=ContinuousLinearMap.id ℂ E:=by
    have hA:HasFDerivAt (fun q=>Ψ q•w) (α.smulRight w) p:=by
      have hx:=hΨ.differentiableAt.hasFDerivAt
      rw[hΨD] at hx
      exact hx.smul_const w
    have he:HasFDerivAt J (fderiv ℂ P p+α.smulRight w) p:=
      hP.differentiableAt.hasFDerivAt.add hA
    rw[he.fderiv,hDP]
  let I:E≃L[ℂ]E:=ContinuousLinearEquiv.refl ℂ E
  have hSD:HasStrictFDerivAt J (I:E→L[ℂ]E) p:=by
    rw[←show fderiv ℂ J p=(I:E→L[ℂ]E) from hJD]
    exact hJ.hasStrictFDerivAt
  have hInv:=hSD.eventually_left_inverse
  have hPnear : Tendsto P (𝓝 p) (𝓝 p) := by simpa only [hP0] using hP.continuousAt.tendsto
  refine ⟨hΨ,hΨ0,hΨD,?_⟩
  filter_upwards[hInv,hPnear.eventually hInv,hRet] with q hq hPq hR
  constructor
  · intro hZ
    have hqJ:J q=P q:=by
      change Ψ q=0 at hZ
      change P q+Ψ q•w=P q
      rw[hZ,zero_smul,add_zero]
    have hPJ:J (P q)=P q:=by simp[J,Ψ,B,hR]
    rw[hqJ] at hq
    rw[hPJ,hq] at hPq
    exact hPq.symm
  · intro hFix
    simp[Ψ,B,hFix]

/-- On the literal normalized Tan slice choose ℓ by evaluating
the nonzero rank-one vector at an actual point of closure W.
No Hahn–Banach choice or artificial normal direction. -/
theorem actual_tan_scalar_residual
    {d:ℕ}{W:Set ℂ}(hComplete:CompleteSpace (Tan d W))
    {p:Tan d W}{P:Tan d W→Tan d W}
    (hP:AnalyticAt ℂ P p)(hP0:P p=p)
    (hRet:∀ᶠ q in 𝓝 p,P (P q)=P q)
    {α:Tan d W→L[ℂ]ℂ}{v w:Tan d W}
    (hα:α v=1)(hw:w≠0)
    (hRank:fderiv ℂ (fun q=>q-P q) p=α.smulRight w):
    ∃Ψ:Tan d W→ℂ,AnalyticAt ℂ Ψ p∧Ψ p=0∧fderiv ℂ Ψ p v≠0∧
      (∀ᶠ q in 𝓝 p,Ψ q=0↔P q=q):=by
  letI:CompleteSpace (Tan d W):=hComplete
  have hZ:∃z:closure W,ev z w≠0:=by
    by_contra h
    push_neg at h
    apply hw
    apply Subtype.ext
    ext z
    exact h z
  obtain ⟨z,hz⟩:=hZ
  let ℓ:Tan d W→L[ℂ]ℂ:=(ev z w)⁻¹•ev z
  have hℓ:ℓ w=1:=by
    change (ev z w)⁻¹*ev z w=1
    exact inv_mul_cancel₀ hz
  obtain ⟨hΨ,hΨ0,hΨD,hEq⟩:=actual_scalar_residual_of_rank_one hP hP0 hRet hRank hℓ
  refine ⟨fun q=>ℓ (q-P q),hΨ,hΨ0,?_,hEq⟩
  rw[hΨD,hα]
  exact one_ne_zero
end GeneralMultibrot.ActualPrimitiveProjectorScalarResidual
