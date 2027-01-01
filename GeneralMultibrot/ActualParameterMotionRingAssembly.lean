/- Direct combination of the true holomorphic-motion transversal
principle and actual capacity ring-sum rigidity. No dynamics or MLC
input is assumed. All parameter graph, fiber-count and transversality
conditions are literal and retained for physical applications. -/
module
public import GeneralMultibrot.ActualParameterMotionTransversal
public import GeneralMultibrot.ActualParameterRingRigidity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualParameterMotionRingAssembly
open GeneralMultibrot.Slod (Motion)
open GeneralMultibrot.ActualMetricQCCore
open GeneralMultibrot.ActualParameterMotionTransversal GeneralMultibrot.ActualParameterRingRigidity
set_option maxHeartbeats 2000000

def transportedValue (M:Motion)(ψ:ℂ→ℂ)(p:ℕ→ℂ→ℂ)(k:ℕ)(c:ℂ):ℂ:=
  (M.H (ψ c)).symm (p k c)

theorem transportedValue_continuousOn {M:Motion}{ψ:ℂ→ℂ}{p:ℕ→ℂ→ℂ}{k:ℕ}{U:Set ℂ}
    (hψ:ContinuousOn ψ U)(hp:ContinuousOn (p k) U)(hMap:MapsTo ψ U (ball 0 1)):
    ContinuousOn (transportedValue M ψ p k) U:=
  M.cont_symm.comp (hψ.prodMk hp) (fun c hc=>⟨hMap hc,mem_univ _⟩)

theorem actual_motion_ring_rigidity
    {F:Set ℂ}(hF:IsPreconnected F){S:Set ℕ}{N:ℕ→ℕ}{R ρ:ℝ}(hR:0<R)(hρ:ρ<1)
    {U O K:Set ℂ}(hU:IsOpen U)(hO:IsOpen O)(hOb:Bornology.IsBounded O)
    (hK:IsCompact K)(hKO:K⊆O)
    (M:Motion)(ψ:ℂ→ℂ)(p:ℕ→ℂ→ℂ)(V:ℕ→Set ℂ)
    (hψ:DifferentiableOn ℂ ψ U)(hψI:InjOn ψ U)(hψS:ψ '' U=ball 0 1)
    (hp:∀k∈S,DifferentiableOn ℂ (p k) U)
    (hV:∀k∈S,IsOpen (V k))(hVR:∀k∈S,V k⊆ball 0 R)
    (hVU:∀k∈S,closure (V k)⊆U)
    (hψρ:∀k∈S,∀c∈V k,‖ψ c‖<ρ)
    (hSimple:∀k∈S,∀c∈V k,transportedValue M ψ p k c∈O\K→
       deriv (fun c'=>p k c'-M.H (ψ c') (transportedValue M ψ p k c)) c≠0)
    (hfr:∀k∈S,∀z∈frontier (V k),transportedValue M ψ p k z∉O)
    (hFV:∀k∈S,∀z∈F,z∈V k∧transportedValue M ψ p k z∈K)
    (hN:∀k∈S,∀y∈O,y∉K→{z∈V k|transportedValue M ψ p k z=y}.encard≤N k)
    (hdis:∀k∈S,∀k'∈S,k<k'→∀z∈V k',transportedValue M ψ p k z∈K)
    (hdiv:¬Summable fun k:S=>(1:ℝ)/N k):F.Subsingleton:=by
  obtain ⟨H,hH,hM⟩:=actual_exists_mqc hρ
  have hψMap:MapsTo ψ U (ball 0 1):=fun c hc=>hψS ▸ mem_image_of_mem ψ hc
  have hZ:∀k∈S,ContinuousOn (transportedValue M ψ p k) U:=
    fun k hk=>transportedValue_continuousOn hψ.continuousOn (hp k hk).continuousOn hψMap
  have hZcl:∀k∈S,ContinuousOn (transportedValue M ψ p k) (closure (V k)):=
    fun k hk=>(hZ k hk).mono (hVU k hk)
  have hqc:∀k∈S,∀z∈V k,transportedValue M ψ p k z∈O→transportedValue M ψ p k z∉K→
      ∃ε>0,MQc (ball z ε) (transportedValue M ψ p k) H:=by
    intro k hk z hz hzO hzK
    let W:=V k∩transportedValue M ψ p k ⁻¹' (O\K)
    have hVS:V k⊆U:=subset_closure.trans (hVU k hk)
    have hWo:IsOpen W:=((hZ k hk).mono hVS).isOpen_inter_preimage (hV k hk) (hO.sdiff hK.isClosed)
    have hWS:W⊆U:=inter_subset_left.trans hVS
    have hPoint:∀c∈W,‖ψ c‖<ρ∧
        deriv (fun c'=>p k c'-M.H (ψ c') ((M.H (ψ c)).symm (p k c))) c≠0:=by
      intro c hc
      exact ⟨hψρ k hk c hc.1,hSimple k hk c hc.1 hc.2⟩
    obtain ⟨ε,hε,_,hQC⟩:=hM M ψ (p k) U W hU hψ hψI hψS (hp k hk) hWo hWS hPoint z ⟨hz,⟨hzO,hzK⟩⟩
    exact ⟨ε,hε,hQC⟩
  exact ring_sum hF hR (zero_le_one.trans hH) hO hOb hK hKO hV hVR hZcl hfr hFV hqc hN hdis hdiv

end GeneralMultibrot.ActualParameterMotionRingAssembly
