/- Every nonempty satellite tail has a genuine NF Frame profile
with degree-only common constant, so the Prop10.7 induction is not
vacuous at an intermediate parent. -/
module
public import GeneralMultibrot.ActualNFProfileExistence
public import GeneralMultibrot.UnboundedActualTailDelay
public import GeneralMultibrot.ActualFrameFromPhysicalLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000
variable [Deg:CuspDegree]

theorem actual_NF_profile_of_tail {d p₀:ℕ}(hd:2≤d){c₀:ℂ}(hc₀:IsCenter d c₀ p₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c):
    letI:CuspDegree:=⟨d,hd⟩
    ∃ C:ℝ,1≤C∧∀ {Q p:ℕ}{c:ℂ},p₀<p→Tail d Q p₀ c₀ p c→Nonempty (ActualNFProfile C Q p c):=by
  letI:CuspDegree:=⟨d,hd⟩
  obtain ⟨C,hC,hFrame⟩:=actual_uniform_frame_from_physical_link hd E hE
  refine ⟨C,hC,?_⟩
  intro Q p c hp hTail
  cases hTail with
  | base hc=>omega
  | @sat N k a b hPar hL hkQ=>
    obtain ⟨F,hk,hn,hw,hS,hContact,hPer,G,T,hT,hF,hTau⟩:=hFrame hL
    have hN:F.n=k*N:=by unfold Frame.n;rw [hk,hn]
    have hK:F.k≤Q:=by rwa [hk]
    have hc:IsCenter d c (k*N):=by rw [Nat.mul_comm];exact hL.hb
    have hPer':∀i,ExactPeriodicPoint d c (F.P i 0) F.nm:=by rwa [hn]
    exact ⟨actual_profile_from_frame_data F hN (Nat.mul_comm _ _) hK hc G T hS hw hContact hPer' hT hF hTau⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
