/- Every true named satellite Link has a genuine NF Frame profile
with degree-only common constant, so the Prop10.7 induction is not
vacuous at an intermediate parent. -/
module
public import GeneralMultibrot.ActualNonfixedProp107
public import GeneralMultibrot.ActualFrameFromPhysicalLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000
variable [Deg:CuspDegree]

def actual_profile_from_frame_data {C:ℝ}{Q N p:ℕ}{c:ℂ}(F:Frame C)(hN:F.n=N)(hp:N=p)
    (hQ:F.k≤Q)(hc:IsCenter Deg.d c N)(G:MarkedPhaseFamily Deg.d N c)(T:ℤ→CuspTuple)
    (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    (hw:∀i,F.w i=orbitPoint Deg.d c 0 (idx N i))
    (hContact:∀i,F.P i 0∈phaseContacts Deg.d c N (idx N i))
    (hPer:∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)
    (hT:∀i,GoodCusp Deg.d N c G (idx N i) (F.P i) (T i))
    (hF:∀i,F.F i=G.H (idx N i))
    (hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i):
    ActualNFProfile C Q p c:=by
  subst N
  exact ⟨F,hp,hQ,hc,G,T,hS,hw,hF,hContact,hPer,hT,hTau⟩

theorem actual_NF_profile_of_chain {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c):
    letI:CuspDegree:=⟨d,hd⟩
    ∃ C:ℝ,1≤C∧∀ {Q p:ℕ}{c:ℂ},1<p→Chain d Q p c→Nonempty (ActualNFProfile C Q p c):=by
  letI:CuspDegree:=⟨d,hd⟩
  obtain ⟨C,hC,hFrame⟩:=actual_uniform_frame_from_physical_link hd E hE
  refine ⟨C,hC,?_⟩
  intro Q p c hp hChain
  cases hChain with
  | main hc=>omega
  | @sat N k a b hPar hL hkQ=>
    obtain ⟨F,hk,hn,hw,hS,hContact,hPer,G,T,hT,hF,hTau⟩:=hFrame hL
    have hN:F.n=k*N:=by unfold Frame.n;rw [hk,hn]
    have hK:F.k≤Q:=by rwa [hk]
    have hc:IsCenter d c (k*N):=by rw [Nat.mul_comm];exact hL.hb
    have hPer':∀i,ExactPeriodicPoint d c (F.P i 0) F.nm:=by rwa [hn]
    exact ⟨actual_profile_from_frame_data F hN (Nat.mul_comm _ _) hK hc G T hS hw hContact hPer' hT hF hTau⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
