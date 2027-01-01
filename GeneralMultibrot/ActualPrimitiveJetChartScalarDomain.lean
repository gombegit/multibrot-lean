/- Exact scalar field on a neighborhood of the FULL physical OO closure.
The robust chart radius is chosen smaller than the analytic projector
radius before election, and the operating source lies within the measured W.
No independent continuity of the straightening label is used. -/
module
public import GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
public import GeneralMultibrot.ActualPrimitiveChartNorm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.RigidityQuantitative
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale coeff_scale_continuous)
namespace GeneralMultibrot.ActualPrimitiveJetChartScalarDomain
set_option autoImplicit false

theorem actual_jet_chart_scalar_domain
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)(X:JetChart d hd)
    {V:Set ℂ}(hVb:Bornology.IsBounded V)(hVW:closure V⊆closure X.model.W)
    (p₀:Tan d V)(hBase:EqOn (fn p₀) X.G (closure V))
    {r:ℝ}(hr:X.model.R<r)
    (f:Tan d V→ℂ)(hf:AnalyticOnNhd ℂ f (ball p₀ r))
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    {L:ℝ}(hCap:X.cap/2<L)(ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a)):
    ∃q:ℂ→Tan d V,∃O:Set ℂ,∃Ψ:ℂ→ℂ,
      IsOpen O∧closure (physicalOO (n:=n) X σ a L)⊆O∧
      O⊆domain (normalizedCriticalPolynomial d n σ) L a∧
      (∀c∈O,(scalePolynomial d n σ).eval c≠0)∧
      AnalyticOnNhd ℂ q O∧
      (∀c∈O,EqOn (fn (q c)) (actualReturn d n σ c) (closure V))∧
      (∀c∈O,q c∈ball p₀ r)∧
      AnalyticOnNhd ℂ Ψ O∧(∀c,Ψ c=f (q c)):=by
  let A:=fun c:ℂ=>(scalePolynomial d n σ).eval c
  let S:Set ℂ:={c|A c≠0}
  have hS:IsOpen S:=isOpen_ne_fun (scalePolynomial d n σ).differentiable.continuous continuous_const
  let U:=domain (normalizedCriticalPolynomial d n σ) L a
  obtain ⟨q,hq,hEq⟩:=actual_original_normalized_Banach_family hd σ hσ (U:=S) hVb
    (fun c (hc:c∈S)=>hc)
  let O:Set ℂ:=U∩(S∩q⁻¹'ball p₀ r)
  have hO:IsOpen O:=hU.inter (hq.continuousOn.isOpen_inter_preimage hS isOpen_ball)
  have hGeom:=actual_physicalOO_geometry hd hp X σ a hCap ha hU
  have hCl:closure (physicalOO (n:=n) X σ a L)⊆O:=by
    intro c hc
    have hcS:c∈S:=(hGeom.2.2.2.1 c hc).1
    have hcU:c∈U:=hGeom.2.2.1 hc
    have hcOld:c∈closure (X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a):=
      closure_mono inter_subset_left hc
    obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X.model (coeffScale d n σ)
      (coeff_scale_continuous _ _ _) X.cap X.Up hcOld
    have hDist:= (actual_chart_norm_pointwise d (n+1) (coeffScale d n σ) X.G
      (closure X.model.W) X.model.Wcompact X.model.gcont c X.model.Rpos.le).1 W.near
    have hN:‖q c-p₀‖≤X.model.R:=by
      apply tan_dist_le X.model.Rpos.le
      intro z hz
      rw[hEq c hcS hz,hBase hz]
      rw[←dist_eq_norm]
      exact hDist z (hVW hz)
    exact ⟨hcU,hcS,mem_ball.2 (by rw[dist_eq_norm];exact hN.trans_lt hr)⟩
  have hOS:O⊆S:=inter_subset_right.trans inter_subset_left
  have hOq:∀c∈O,q c∈ball p₀ r:=fun c hc=>hc.2.2
  refine ⟨q,O,f∘q,hO,hCl,inter_subset_left,hOS,hq.mono hOS,?_,hOq,?_,fun _=>rfl⟩
  · intro c hc z hz
    exact hEq c (hOS hc) hz
  · exact fun c hc=>(hf _ (hOq c hc)).comp (hq c (hOS hc))
end GeneralMultibrot.ActualPrimitiveJetChartScalarDomain
