/- Actual Lemma 11.1/11.2(a) on an arbitrary fixed-base satellite tail.
The simultaneous area shortening premise is discharged by the
checked actual Lemma 9.4. Only the actual Prop10.7 initial-length
input remains, with all geometric and numerical conditions explicit. -/
module
public import GeneralMultibrot.UnboundedNonfixedChainSideSeed
public import GeneralMultibrot.UnboundedActualTailLemma94
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualProp95a GeneralMultibrot.UnboundedActualProp95
open GeneralMultibrot.UnboundedActualCapSideSeed GeneralMultibrot.UnboundedActualLemma111
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.UnboundedNonfixedLemma111
namespace GeneralMultibrot.UnboundedNonfixedTailSideSeed
set_option maxHeartbeats 2500000
variable [Deg:CuspDegree]

theorem actual_nonfixed_tail_side_seed {C C₁₀:ℝ} (hC:1≤C) (hC₁₀:0<C₁₀)
    {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d) (hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ Lmin X:ℝ,1≤Lmin∧0<X∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→
      (∀i,F.F i=G.H (idx F.n i))→
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ Q:ℕ,2≤Q→Tail Deg.d Q p₀ c₀ F.n c→Lmin≤Real.log (10*(Q:ℝ))→
      InitialLengthNF F G T C₁₀ (Real.log (10*(Q:ℝ)))→
      ∀(i:ℤ),idx F.n i=1→∀a b:ℝ,a<b→b<a+1→
      a∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      b∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      (∀θ∈Ioo a b,θ∉landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1))→
      orbitPoint Deg.d c 0 (idx F.n i)∈connectedComponentIn
        (actualClosedRay Deg.hd c a (G.H (idx F.n i) 1)∪actualClosedRay Deg.hd c b (G.H (idx F.n i) 1))ᶜ
        (physicalStrip Deg.hd c (1,(a+b)/2))→
      SideSeed Deg.d F.n Deg.hd c G (idx F.n i) (F.P i) (T i).A a b
        (2*(F.n:ℝ)*(Real.log (10*(Q:ℝ)))^2) (X*Real.sqrt (Real.log (10*(Q:ℝ)))):=by
  obtain ⟨B₀,C₁₁,hB₀,hC₁₁,h94⟩:=GeneralMultibrot.UnboundedShorten.actual_tail_lemma_9_4 (Deg:=Deg) hC hc₀ E hE
  obtain ⟨Lmin,X,hLmin,hX,hSeed⟩:=actual_nonfixed_side_seed_from_initial_length (Deg:=Deg) hC hB₀ hC₁₁ hC₁₀
  refine ⟨Lmin,X,hLmin,hX,?_⟩
  intro F c hc G T hS hT hw hF hCon hPer hTau Q hQ hChain hL hInitial
  exact hSeed F c hc G T hS hT hCon hTau _ hL hInitial (h94 F c hc G T hS hw hF hCon hPer hT hTau Q hQ hChain)

end GeneralMultibrot.UnboundedNonfixedTailSideSeed
