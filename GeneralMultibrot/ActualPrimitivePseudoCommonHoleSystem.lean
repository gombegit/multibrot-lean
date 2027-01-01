/- Genuine common physical canonical system of the corrected map.
Header reconstructed from surviving body and checkpoint imports. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
public import GeneralMultibrot.ActualPrimitivePseudoCommonCharts
public import GeneralMultibrot.ActualPrimitivePhysicalExteriorRank
public import GeneralMultibrot.PrimitiveCanonicalFullDiagram
public import GeneralMultibrot.PrimitiveCanonicalLeafRealization
public import GeneralMultibrot.PrimitiveActualLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitivePseudoCoreParts GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitivePseudoCommonCharts GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitiveCanonicalFullDiagram GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitivePhysicalExteriorRank
namespace GeneralMultibrot.ActualPrimitivePseudoCommonHoleSystem
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem actual_pseudo_big_ball {d p:ℕ}[NeZero p](hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}{A C:Set ℂ}
    (T:CycleData d p c φ A)(hC:IsCompact C)(hOff:∀z∉C,φ z=z):
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    ∃R:ℝ,2≤R∧(∀i,K i⊆closedBall 0 R)∧C⊆closedBall 0 R∧
      F⁻¹'ball 0 (2*R)⊆ball 0 (2*R):=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  obtain ⟨b,hb⟩:=((isCompact_iUnion T.compact).union hC).isBounded.exists_norm_le
  let R:=max 2 (max b (‖c‖+1))
  have hR:2≤R:=le_max_left _ _
  have hB:b≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have hNorm:‖c‖+1≤R:=(le_max_right _ _).trans (le_max_right _ _)
  have hK(i:Fin p):K i⊆closedBall 0 R:=fun z hz=>mem_closedBall_zero_iff.2
    ((hb z (Or.inl (mem_iUnion.2 ⟨i,hz⟩))).trans hB)
  have hCR:C⊆closedBall 0 R:=fun z hz=>mem_closedBall_zero_iff.2 ((hb z (Or.inr hz)).trans hB)
  refine ⟨R,hR,hK,hCR,?_⟩
  intro z hz
  by_contra hn
  have ht:2*R≤‖z‖:=not_lt.1 (fun h=>hn (mem_ball_zero_iff.2 h))
  have hφz:φ z=z:=hOff z (fun he=>by have :=mem_closedBall_zero_iff.1 (hCR he);linarith)
  have hZ:2≤‖z‖:=by linarith
  have hPow:‖z‖^2≤‖z‖^d:=pow_le_pow_right₀ (by linarith) hd
  have hG:‖z‖≤‖criticalIter d c z‖:=by
    have hTri:=norm_sub_le (z^d+c) c
    rw[add_sub_cancel_right,norm_pow] at hTri
    change ‖z‖≤‖z^d+c‖
    nlinarith [mul_nonneg (by linarith:0≤‖z‖-2) (norm_nonneg z)]
  have hf:F z∈ball (0:ℂ) (2*R):=hz
  change criticalIter d c (φ z)∈ball (0:ℂ) (2*R) at hf
  rw[hφz] at hf
  linarith [mem_ball_zero_iff.1 hf]

theorem actual_pseudo_common_hole_system {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p)
    {c:ℂ}{φ:ℂ≃ₜℂ}{A O:Set ℂ}
    (T:CycleData d p c φ A)(hφ0:φ 0=0)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOs:IsSimplyConnected O)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O):
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let Y:=physicalDomain O K
    let X:=F⁻¹'Y
    ∃L:PhysicalHoles O K,
    ∃ (P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys Y (physicalF O K) P h)
      (R φ' θ:Fin p→ℂ→ℂ)(k:Fin p→ℝ)
      (m:ℕ)(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a),
      IsPreconnected Y∧EndExhaustion (U:=O) (K:=K) P h∧
      (∀i,ExteriorPair (K i) (φ' i) (θ i))∧
      (∀i,UniversalEnd X (𝓝ˢ (K i)) (θ i) (R i) (k i))∧
      (∀i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
      Fintype.card {i:Fin m//0<D.X i}+3≤3*p∧
      (∀i j,i≠j→¬(a i).Rel H.pos (a j))∧
      (∀b:Arc P h,2<b.wid→∃i,b.Rel H.pos (a i)∧0<D.X i)∧
      (∀e,∑k,incid a k e*D.X k≤1/h e)∧
      ∑e,(1/h e-∑k,incid a k e*D.X k)≤53*p:=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let Y:=physicalDomain O K
  let X:=F⁻¹'Y
  have hOf:IsPreconnected Oᶜ:=bounded_simplyConnected_full hOo hOs hOb
  obtain ⟨L,P,h,H,R,φ',θ,k,hYc,Ex,TurnOut,TurnIn,E,U,V',hFull⟩:=
    actual_pseudo_common_charts hd hp T hφ0 hOo hOb hOs hOf hKO hPre
  obtain ⟨m,a,D,_,hneq,hcomplete,hinc,herr⟩:=full_measured_diagram H L.openDomain L.two
    (L.core_area H hYc Ex TurnOut TurnIn)
  obtain ⟨SL⟩:=actual_low_system L H Ex
  have hRank:=actual_exterior_homology_rank L hOb hOs T.connected T.full T.nontriv
  exact ⟨L,P,h,H,R,φ',θ,k,m,a,D,hYc,Ex,E,U,V',
    complete_positive_card H D SL L.openDomain (physical_end_avoids_compact L) hneq L.two hRank,
    hneq,hcomplete,hinc,herr⟩
end GeneralMultibrot.ActualPrimitivePseudoCommonHoleSystem
