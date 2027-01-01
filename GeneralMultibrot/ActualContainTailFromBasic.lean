/- Exact final physical capture to TailInput, using genuine Basic parameter,
periodic marks and L4.1. Joint holomorphic ray profile, finite-depth return,
finite prefix avoidance and parameter/depth continuity are all derived. -/
module
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.UnboundedActualCapturedTails
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCapturedTails GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.UnboundedActualCaptureBasic
set_option maxHeartbeats 1000000

/-- No continuity or holomorphy of a formal infinite ray is assumed:
its required finite initial portion is literally the actual logarithmic
Böttcher inverse, away from all critical values by L4.1. -/
theorem Basic.tail_input {d p k N:ℕ}{D S:Set ℂ}{Ψ Z B:ℂ → ℂ}
    (A:Basic d p k N D Ψ Z B)(hSD:S⊆D)
    {m j:ℕ}(hm₀:p*k ≤ m)(hm₁:m ≤ N*(p*k))(hj:j ≤ N)
    (θ:Bool → ℝ)(hθ:∀σ,phaseAngle (θ σ)^(d^(p*k))=phaseAngle (θ σ))
    {U:ℂ → Set ℂ}{g:ℂ → ℂ → ℂ}
    (hCap:∀μ∈S,Captures (criticalIter d (Ψ μ))^[p*k] (p*k) (B μ)
      (fun σ t=>A.Y θ σ t μ) (U μ) j (g μ))
    (hAvoid:∀μ∈S,∀i:ℕ,0 < i → i ≤ m → criticalOrbit d (Ψ μ) i∉U μ):
    TailInput d (p*k) N m j S Ψ B (fun σ t μ=>A.Y θ σ t μ) U g:=by
  have hd0:0<(d:ℝ):=(zero_lt_one.trans A.hnr)
  refine ⟨by have:=A.hd;omega,A.hn,hj,hm₀,A.ΨA.differentiableOn.mono hSD,
    fun μ hμ=>A.rayAt θ hθ (hSD hμ),hCap,
    fun σ t ht=>(A.y_diff θ σ ht.2).mono hSD,?_,
    fun μ hμ σ t ht i _ hi=>A.y_ne_prefix θ (hSD hμ) ht.2 (hi.trans hm₁),hAvoid⟩
  intro σ
  let f:ℂ × ℝ → ℂ × ℂ:=fun q=>(Ψ q.1,Complex.exp (stripComplex ((d:ℝ)^(-q.2),θ σ)))
  have hC1:ContinuousOn (fun q:ℂ × ℝ=>Ψ q.1) (S ×ˢ Icc (0:ℝ) ((N+2)*(p*k):ℕ)):=
    (A.ΨA.continuousOn.mono hSD).comp continuous_fst.continuousOn (fun q hq=>hq.1)
  have hC2:Continuous (fun q:ℂ × ℝ=>Complex.exp (stripComplex ((d:ℝ)^(-q.2),θ σ))):=
    continuous_exp.comp (continuous_stripComplex.comp ((((Real.continuous_const_rpow hd0.ne').comp continuous_neg).comp continuous_snd).prodMk continuous_const))
  have hCF:ContinuousOn f (S ×ˢ Icc (0:ℝ) ((N+2)*(p*k):ℕ)):=hC1.prodMk hC2.continuousOn
  have hC:ContinuousOn (fun q:ℂ × ℝ=>globalChi d A.hd (f q).1 (f q).2) (S ×ˢ Icc (0:ℝ) ((N+2)*(p*k):ℕ)):=by
    apply (globalChart d A.hd).chi_cont.comp hCF
    intro q hq
    change Real.exp (greenPotential d (Ψ q.1) 0)<‖stripExp ((d:ℝ)^(-q.2),θ σ)‖
    rw [stripExp_norm,Real.exp_lt_exp]
    exact A.rayDom (hSD hq.1) hq.2.2
  exact hC

end GeneralMultibrot.UnboundedActualCaptureBasic
