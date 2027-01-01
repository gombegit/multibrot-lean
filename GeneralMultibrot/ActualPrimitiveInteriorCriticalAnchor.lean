/- Recover the actual interior critical anchor from the holomorphic
return, not by asserting holomorphy of the principal MRMT map on
its Beltrami support. A point of multiplicity d−1 for the derivative
is a simple zero of the (d−1)st derivative of the return. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
public import GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
namespace GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

def spatialJet (F:(E × ℂ) → ℂ):ℕ→(E × ℂ) → ℂ
  | 0 => F
  |n+1=>fun q=>fderiv ℂ (spatialJet F n) q (0,1)

theorem actual_spatial_jet_analytic {O:Set (E × ℂ)}{F:(E × ℂ) → ℂ}
    (hF:AnalyticOnNhd ℂ F O)(n:ℕ):AnalyticOnNhd ℂ (spatialJet F n) O:=by
  induction n with
  |zero=>exact hF
  |succ n ih=>
    intro q hq
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0,1):E × ℂ)).analyticAt _).comp (ih.fderiv q hq)

theorem actual_spatial_jet_eq {V:Set E}{W:Set ℂ}(hW:IsOpen W)
    {F:(E × ℂ) → ℂ}(hF:AnalyticOnNhd ℂ F (V×ˢW)) {p:E}(hp:p∈V)
    (n:ℕ):∀z∈W,spatialJet F n (p,z)=iteratedDeriv n (fun w=>F (p,w)) z:=by
  induction n with
  |zero=>intro z hz;rfl
  |succ n ih=>
    intro z hz
    have hA:=actual_spatial_jet_analytic hF n
    have hD:HasDerivAt (fun w=>spatialJet F n (p,w))
        (fderiv ℂ (spatialJet F n) (p,z) (0,1)) z:=
      (hA (p,z) ⟨hp,hz⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z p).prodMk (hasDerivAt_id z))
    have hEq:(fun w=>spatialJet F n (p,w)) =ᶠ[𝓝 z] iteratedDeriv n (fun w=>F (p,w)):=
      Eventually.mono (hW.mem_nhds hz) ih
    change fderiv ℂ (spatialJet F n) (p,z) (0,1)=_
    rw[iteratedDeriv_succ,←hD.deriv]
    exact Filter.EventuallyEq.deriv_eq hEq

/-- Joint analytic recovery of the actual critical point. Its input
is only continuous marked-point motion and the true critical order.
These are distinct from holomorphic point evaluation on the support. -/
theorem actual_critical_anchor_analytic [CompleteSpace E]
    {V:Set E}{W:Set ℂ}(hV:IsOpen V)(hW:IsOpen W)
    {F:(E × ℂ) → ℂ}(hF:AnalyticOnNhd ℂ F (V×ˢW))
    {p₀:E}(hp₀:p₀∈V){z₀:ℂ}(hz₀:z₀∈W)
    {d:ℕ}(hd:2≤d)(anchor:E→ℂ)(hAnchor:ContinuousAt anchor p₀)
    (hAnchor₀:anchor p₀=z₀)
    (hOrder:∀ᶠ p in 𝓝 p₀,anchor p∈W∧
      (∀i:ℕ,0 < i → i<d→iteratedDeriv i (fun z=>F (p,z)) (anchor p)=0)∧
      iteratedDeriv d (fun z=>F (p,z)) (anchor p)≠0):
    AnalyticAt ℂ anchor p₀:=by
  have hO₀:=hOrder.self_of_nhds
  let A:=spatialJet F (d-1)
  have hAA:AnalyticAt ℂ A (p₀,z₀):=actual_spatial_jet_analytic hF _ _ ⟨hp₀,hz₀⟩
  have hZ:A (p₀,z₀)=0:=by
    change spatialJet F (d-1) (p₀,z₀)=0
    rw[actual_spatial_jet_eq hW hF hp₀ _ _ hz₀,←hAnchor₀]
    exact hO₀.2.1 _ (by omega) (by omega)
  have hD:fderiv ℂ A (p₀,z₀) (0,1)≠0:=by
    have he:fderiv ℂ A (p₀,z₀) (0,1)=spatialJet F d (p₀,z₀):=by
      change spatialJet F (d-1+1) (p₀,z₀)=_
      rw[Nat.sub_add_cancel (by omega:1≤d)]
    rw[he,actual_spatial_jet_eq hW hF hp₀ _ _ hz₀,←hAnchor₀]
    exact hO₀.2.2
  obtain ⟨ξ,hξ,hξ₀,hGraph⟩:=impl hAA hZ hD
  have hLim:Tendsto (fun p=>(p,anchor p)) (𝓝 p₀) (𝓝 (p₀,z₀)):=by
    rw[←hAnchor₀]
    exact (continuousAt_id.prodMk hAnchor).tendsto
  have hEq:ξ=ᶠ[𝓝 p₀] anchor:=by
    filter_upwards[hLim.eventually hGraph,hOrder,hV.mem_nhds hp₀] with p hG hO hp
    apply hG.mp
    change spatialJet F (d-1) (p,anchor p)=0
    rw[actual_spatial_jet_eq hW hF hp _ _ hO.1]
    exact hO.2.1 _ (by omega) (by omega)
  exact hξ.congr hEq

/-- The actual analytic root of the critical d-jet scale. The
local logarithm is used on the ratio to its fixed nonzero value. -/
theorem actual_analytic_normalizing_scale {d:ℕ}(hd:2≤d){p₀:E}{jet:E→ℂ}
    (hJet:AnalyticAt ℂ jet p₀){u₀:ℂ}(hu₀:u₀≠0)(hu:u₀^(d-1)=jet p₀):
    ∃u:E→ℂ,AnalyticAt ℂ u p₀∧u p₀=u₀∧
      ∀ᶠ p in 𝓝 p₀,u p≠0∧(u p)^(d-1)=jet p:=by
  have hJet0:jet p₀≠0:=hu ▸ pow_ne_zero (d-1) hu₀
  have hn:((d-1:ℕ):ℂ)≠0:=by exact_mod_cast (by omega:d-1≠0)
  let u(p:E):ℂ:=u₀*Complex.exp (Complex.log (jet p/jet p₀)/((d-1:ℕ):ℂ))
  have hRatio:AnalyticAt ℂ (fun p=>jet p/jet p₀) p₀:=hJet.div analyticAt_const hJet0
  have hLog:AnalyticAt ℂ (fun p=>Complex.log (jet p/jet p₀)) p₀:=by
    exact (analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq hRatio (div_self hJet0)
  have hExpArg:AnalyticAt ℂ (fun p=>Complex.log (jet p/jet p₀)/((d-1:ℕ):ℂ)) p₀:=
    hLog.div analyticAt_const hn
  refine ⟨u,analyticAt_const.mul (analyticAt_cexp.comp hExpArg),?_,?_⟩
  · simp[u,hJet0]
  have hNon:∀ᶠ p in 𝓝 p₀,jet p≠0:=hJet.continuousAt.tendsto.eventually (isClosed_singleton.isOpen_compl.mem_nhds hJet0)
  filter_upwards[hNon] with p hp
  refine ⟨mul_ne_zero hu₀ (Complex.exp_ne_zero _),?_⟩
  dsimp[u]
  rw[mul_pow,hu,←Complex.exp_nat_mul,mul_div_cancel₀ _ hn,
    Complex.exp_log (div_ne_zero hp hJet0),mul_div_cancel₀ _ hJet0]

end GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
