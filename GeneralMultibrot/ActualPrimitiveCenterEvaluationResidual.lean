/- At the exact zero model the normalized marked class has fixed
critical origin. Evaluation at that origin is the canonical scalar
normal coordinate. No noncenter multiplier derivative or arbitrary
choice of Hahn–Banach normal is needed. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import GeneralMultibrot.ActualPrimitiveProjectorScalarResidual
public import GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
public import GeneralMultibrot.ActualPrimitiveCenterRotationCensus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveProjectorRankLimit
open GeneralMultibrot.ActualPrimitiveProjectorScalarResidual
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRotationCensus
namespace GeneralMultibrot.ActualPrimitiveCenterEvaluationResidual
set_option autoImplicit false
set_option maxHeartbeats 6000000

def ev0 {d:ℕ}{W:Set ℂ}(h0:(0:ℂ)∈W):Tan d W→L[ℂ]ℂ:=
  ev ⟨0,subset_closure h0⟩

theorem ev0_fn {d:ℕ}(hd:0<d){W:Set ℂ}(h0:(0:ℂ)∈W)(q:Tan d W):
    ev0 h0 q=fn q 0:=by
  rw[fn_of q (subset_closure h0)]
  simp[ev0,zero_pow hd.ne']

theorem ev0_surj_one {d:ℕ}{W:Set ℂ}(h0:(0:ℂ)∈W):
    ∃v:Tan d W,ev0 h0 v=1:=by
  let v:Tan d W:=⟨BoundedContinuousFunction.const (closure W) (1:ℂ),
    ⟨fun _=>1,diffContOnCl_const,fun _=>rfl,by simpa using Asymptotics.isBigO_zero _ _⟩⟩
  exact ⟨v,rfl⟩

/-- Any actual normalized conjugated zero-model return is at zero
at the marked critical origin. In particular every true projector
whose output is the zero model has literal vanishing evaluation. -/
theorem actual_center_mated_ev0 {d:ℕ}(hd:0<d){W:Set ℂ}(h0:(0:ℂ)∈W)
    {q:Tan d W}(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hEq:∀z∈W,fn q z=J (criticalIter d 0 (J.symm z))):
    ev0 h0 q=0:=by
  have hInv:J.symm 0=0:=by apply J.injective;rw[J.apply_symm_apply,hJ0]
  rw[ev0_fn hd h0 q,hEq 0 h0,hInv,criticalIter,zero_pow hd.ne',zero_add,hJ0]

/-- Actual center rank: the identity-minus-projector residual
vanishes in the eval-zero hyperplane and its evaluation equals the
original evaluation. Its differential is therefore exactly rank one,
with the evaluation itself as transverse functional. -/
theorem actual_center_eval_rank_one {d:ℕ}{W:Set ℂ}(h0:(0:ℂ)∈W)
    {p:Tan d W}{P:Tan d W→Tan d W}(hP:AnalyticAt ℂ P p)
    (hP0:P p=p)(hp0:ev0 h0 p=0)
    (hProj:∀ᶠ q in 𝓝 p,ev0 h0 (P q)=0)
    (hFix:∀ᶠ q in 𝓝 p,ev0 h0 q=0→P q=q):
    ∃w:Tan d W,ev0 h0 w=1∧
      fderiv ℂ (fun q=>q-P q) p=(ev0 h0).smulRight w:=by
  let e:=ev0 (d:=d) h0
  let R:Tan d W→Tan d W:=fun q=>q-P q
  let D:=fderiv ℂ R p
  have hR:AnalyticAt ℂ R p:=analyticAt_id.sub hP
  have hE:∀ᶠ q in 𝓝 p,e (R q)=e q:=by
    filter_upwards[hProj] with q hq
    simp[R,e,map_sub,hq]
  have hED:e.comp D=e:=by
    have hA:HasFDerivAt (fun q=>e (R q)) (e.comp D) p:=
      e.hasFDerivAt.comp p hR.differentiableAt.hasFDerivAt
    exact hA.unique (e.hasFDerivAt.congr_of_eventuallyEq hE)
  have hKer:∀v:Tan d W,e v=0→D v=0:=by
    intro v hv
    let γ:ℂ→Tan d W:=fun t=>p+t•v
    have hγ:HasDerivAt γ v 0:=by simpa[γ] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
    have hγ0:γ 0=p:=by simp[γ]
    have hT:Tendsto γ (𝓝 (0:ℂ)) (𝓝 p):=hγ0 ▸ hγ.continuousAt.tendsto
    have hZ:∀ᶠ t:ℂ in 𝓝 0,R (γ t)=0:=by
      filter_upwards[hT.eventually hFix] with t ht
      have hγE:e (γ t)=0:=by
        change e (p+t•v)=0
        rw[map_add,map_smul,show e p=0 from hp0,hv,smul_zero,zero_add]
      exact sub_eq_zero.2 (ht hγE).symm
    have hDR' : HasFDerivAt R D (γ 0) := by
      rw [hγ0]
      exact hR.differentiableAt.hasFDerivAt
    have hDR : HasDerivAt (R ∘ γ) (D v) 0 := hDR'.comp_hasDerivAt 0 hγ
    exact hDR.unique ((hasDerivAt_const (0:ℂ) (0:Tan d W)).congr_of_eventuallyEq hZ)
  obtain ⟨v,hv⟩:=ev0_surj_one (d:=d) h0
  let w:=D v
  have hw:e w=1:=by
    change (e.comp D) v=1
    rw[hED];exact hv
  refine ⟨w,hw,?_⟩
  show D=e.smulRight w
  apply ContinuousLinearMap.ext
  intro z
  have hK:e (z-e z•v)=0:=by rw[map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  have hDz:=hKer (z-e z•v) hK
  rw[map_sub,map_smul,sub_eq_zero] at hDz
  exact hDz

/-- Exact scalar residual, with evaluation already normalized by
the computed center rank vector. It is literally the original
critical value, not merely a function sharing its zero set. -/
theorem actual_center_eval_scalar {d:ℕ}{W:Set ℂ}(hComplete:CompleteSpace (Tan d W))
    (h0:(0:ℂ)∈W){p:Tan d W}{P:Tan d W→Tan d W}
    (hP:AnalyticAt ℂ P p)(hP0:P p=p)(hp0:ev0 h0 p=0)
    (hProj:∀ᶠ q in 𝓝 p,ev0 h0 (P q)=0)
    (hFix:∀ᶠ q in 𝓝 p,ev0 h0 q=0→P q=q)
    (hRet:∀ᶠ q in 𝓝 p,P (P q)=P q):
    ∃w:Tan d W,ev0 h0 w=1∧
      fderiv ℂ (fun q=>q-P q) p=(ev0 h0).smulRight w∧
      AnalyticAt ℂ (ev0 h0) p∧
      (∀ᶠ q in 𝓝 p,ev0 h0 q=0↔P q=q):=by
  letI:CompleteSpace (Tan d W):=hComplete
  obtain ⟨w,hw,hRank⟩:=actual_center_eval_rank_one h0 hP hP0 hp0 hProj hFix
  obtain ⟨hPsi,hPsi0,hPsiD,hPsiEq⟩:=
    actual_scalar_residual_of_rank_one hP hP0 hRet hRank hw
  refine ⟨w,hw,hRank,(ev0 h0).analyticAt p,?_⟩
  filter_upwards[hPsiEq,hProj] with q hq hEq
  simpa[hEq] using hq

/-- Exact unit factor on the genuine coefficient-normalized parameter
return. This proof is valid for every n and the same holomorphic
scale polynomial, not merely asymptotically at the center. -/
theorem actual_center_eval_parameter_factor {d n:ℕ}(hd:2≤d){W:Set ℂ}(h0:(0:ℂ)∈W)
    {a σ:ℂ}{q:ℂ→Tan d W}
    (hRet:∀ᶠ c in 𝓝 a,∀z∈W,fn (q c) z=actualReturn d n σ c z)
    (hScale:(scalePolynomial d n σ).eval a≠0):
    ∃g:ℂ→ℂ,DifferentiableAt ℂ g a∧g a≠0∧
      (fun c=>ev0 h0 (q c))=ᶠ[𝓝 a] fun c=>g c*criticalOrbit d c (n+1):=by
  let g:ℂ→ℂ:=fun c=>(scalePolynomial d n σ).eval c
  refine ⟨g,((scalePolynomial d n σ).hasDerivAt a).differentiableAt,hScale,?_⟩
  filter_upwards[hRet] with c hc
  rw[ev0_fn (by omega : 0<d) h0 (q c),hc 0 h0,actual_return_at_zero,normalizedCriticalPolynomial_eval]

end GeneralMultibrot.ActualPrimitiveCenterEvaluationResidual
