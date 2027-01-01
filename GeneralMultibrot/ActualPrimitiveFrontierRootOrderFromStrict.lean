/- A frontier zero need not itself admit a local strict graph
chart. The exact hTrans on the CONSTANT physical sequence supplies
a strict new chart and local germ domination. Its true weighted
order bounds the original frontier root order; no two-sided unit
on the artificial frontier is required. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
public import GeneralMultibrot.TauCeti.Analysis.Analytic.Order
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
namespace GeneralMultibrot.ActualPrimitiveFrontierRootOrderFromStrict
set_option maxHeartbeats 3000000

theorem actual_closed_root_order_from_strict_root_order
    {d:ℕ}(hd:2≤d){I S:Type*}
    (X:I→JetChart d hd){Δ ξ:ℝ}
    (D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ)
    (n:S→ℕ)(hp:∀u,3≤n u+1)(σ a:S→ℂ)(L:S→ℝ)
    (hCap:∀u i,(X i).cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)))
    {Y:Set ℂ}(P:∀u i,PhysicalScalarPacket (n:=n u) (X i) (D i).datum (σ u) (a u) (L u) Y)
    (C:S→Finset ℂ)(m:ℕ)
    (hCand:∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      (P u i).Ψ z=0→z∈C u)
    (hStrict:∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
      (P u i).Ψ z=0→∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m)
    (hTransSeq:∀(u:ℕ→S)(i:ℕ→I)(z:ℕ→ℂ),
      (∀k,z k∈frontier (physicalOO (n:=n (u k)) (X (i k)) (σ (u k)) (a (u k)) (L (u k))))→
      Tendsto (fun k=>‖(P (u k) (i k)).Ψ (z k)‖) atTop (𝓝 0)→
      ∃κ:ℝ,0<κ∧∃s:ℕ→ℕ,Tendsto s atTop atTop∧
      ∀ᶠ k in atTop,∃j:I,z (s k)∈physicalOO (n:=n (u (s k))) (X j) (σ (u (s k))) (a (u (s k))) (L (u (s k)))∧
        jetError (X j) (actualReturn d (n (u (s k))) (σ (u (s k))) (z (s k)))≤1∧
        ∀ᶠ w in 𝓝 (z (s k)),‖(P (u (s k)) j).Ψ w‖≤κ*‖(P (u (s k)) (i (s k))).Ψ w‖):
    ∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      (P u i).Ψ z=0→z∈C u∧∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m:=by
  intro u i z hz hZero
  refine ⟨hCand u i z hz hZero,?_⟩
  by_cases hO:z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)
  · exact hStrict u i z hO hZero
  have hGeom:=actual_physicalOO_geometry hd (hp u) (X i) (σ u) (a u) (hCap u i) (ha u) (hU u)
  have hzF:z∈frontier (physicalOO (n:=n u) (X i) (σ u) (a u) (L u)):=by
    rw[hGeom.1.frontier_eq]
    exact ⟨hz,hO⟩
  obtain ⟨κ,hκ,s,hs,hT⟩:=hTransSeq (fun _=>u) (fun _=>i) (fun _=>z)
    (fun _=>hzF) (by simpa only[hZero,norm_zero] using
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0)))
  obtain ⟨k₀,hk₀⟩:=hT.exists
  obtain ⟨j,hj,_,hRatio⟩:=hk₀
  have hNewZero:(P u j).Ψ z=0:=by
    have h:=hRatio.self_of_nhds
    rw[hZero,norm_zero,mul_zero] at h
    exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  obtain ⟨k,hOrder,hk⟩:=hStrict u j z hj hNewZero
  have hBig:(P u j).Ψ=O[𝓝 z](P u i).Ψ:=isBigO_iff.2 ⟨κ,hRatio⟩
  have hAna:AnalyticAt ℂ (P u j).Ψ z:=(P u j).analytic _ ((P u j).room (subset_closure hj))
  have hLe:analyticOrderAt (P u i).Ψ z≤analyticOrderAt (P u j).Ψ z:=
    hAna.analyticOrderAt_le_of_isBigO hBig
  rw[hOrder] at hLe
  have hNe:analyticOrderAt (P u i).Ψ z≠⊤:=by
    intro he;rw[he] at hLe;simpa using hLe
  have he:((analyticOrderAt (P u i).Ψ z).toNat:ℕ∞)=analyticOrderAt (P u i).Ψ z:=ENat.natCast_toNat hNe
  refine ⟨(analyticOrderAt (P u i).Ψ z).toNat,he.symm,?_⟩
  have hNat:(analyticOrderAt (P u i).Ψ z).toNat≤k:=by exact_mod_cast (he.trans_le hLe)
  exact hNat.trans hk

end GeneralMultibrot.ActualPrimitiveFrontierRootOrderFromStrict
