/- Genuine ordinary all-prior narrow-copy estimate combining the physical
far and near/small-prior branches. No whole-wake diameter bound, and no
artificial replacement of the earlier actual Stage. -/
module
public import GeneralMultibrot.ActualTailAllPriorOrdinaryFarRecord
public import GeneralMultibrot.ActualTailAllPriorOrdinaryMixedRecord
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualTailDelay UnboundedActualDelayChain
open ActualSatelliteCopyStage
open ParameterRaysCore ActualParameterBoettcher ActualDynamicalBoettcher
variable [Deg:CuspDegree]
set_option maxHeartbeats 2500000

theorem actual_tail_all_prior_ordinary_triple_copy_estimate {pBase:ℕ}{cBase:ℂ}
    (hcBase:IsCenter Deg.d cBase pBase)
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ b θ C:ℝ,∃ Qmin:ℕ,0<θ∧θ<1∧θ<b∧0<C∧
      OrdinaryTailRecordTripleCopyEstimate E pBase cBase b θ (9/10:ℝ) C Qmin:=by
  obtain ⟨D,b,Q₁,hD,hb,hb1,hFar⟩:=actual_tail_all_prior_ordinary_far_record hcBase E hE
  obtain ⟨θ₀,D₀,Q₂,hθ₀,hθ₁,hD₀,hMixed⟩:=actual_tail_all_prior_ordinary_mixed_record hcBase hb E hE
  let θ:ℝ:=min θ₀ (b/2)
  let C:ℝ:=max D D₀
  let Qmin:=max Q₁ Q₂
  have hθ:0<θ:=lt_min hθ₀ (half_pos hb)
  have hθlt:θ<1:=(min_le_left _ _).trans_lt (by linarith)
  have hθb:θ<b:=(min_le_right _ _).trans_lt (by linarith)
  have hC:0<C:=hD.trans_le (le_max_left _ _)
  refine ⟨b,θ,C,Qmin,hθ,hθlt,hθb,hC,?_⟩
  intro Q p k hQ hQ2 hkQ a c c' x hTail lk hNext pOld kOld aOld hOldPer hOldQ hOldTail hOldLink
    P₀ P S hOldCenter hPcenter hScenter hConn A F ζ r z hA0 hF hFE hFI hImg hAnc hFM
    hζ hFζ hz hPow hPrim hrC hPR hSR hCase
  have hCompare (D':ℝ)(hDC:D'≤C):
      D'*‖deriv A.ψ 0‖/(Q:ℝ)^(9/10:ℝ)≤C*‖deriv A.ψ 0‖/(Q:ℝ)^(9/10:ℝ):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (norm_nonneg _)) (by positivity)
  by_cases hbFar:(Q:ℝ)^(-b)≤‖ζ-1‖
  · have hEst:=hFar b hb le_rfl Q p k ((le_max_left _ _).trans hQ) hQ2 hkQ a c c' x hTail lk hNext P S
      hPcenter hScenter hConn A F ζ r z hA0 hF hFE hFI hImg hAnc hFM hζ hFζ hz hPow hPrim hrC hPR hSR hbFar
    intro u hu v hv
    exact (hEst u hu v hv).trans (hCompare D (le_max_left _ _))
  · have hkSmall:(k:ℝ)≤(Q:ℝ)^θ:=hCase.resolve_left hbFar
    have hNear:‖ζ-1‖≤(Q:ℝ)^(-b):=(lt_of_not_ge hbFar).le
    have hEst:=hMixed θ hθ (min_le_left _ _) Q p k ((le_max_right _ _).trans hQ) hQ2 hkQ hkSmall
      a c c' x hTail lk hNext pOld kOld aOld hOldPer hOldQ hOldTail hOldLink P₀ P S hOldCenter
      hPcenter hScenter hConn A F ζ r z hA0 hF hFE hFI hImg hAnc hFM hζ hFζ hz hPow hPrim hrC hPR hSR hNear
    intro u hu v hv
    exact (hEst u hu v hv).trans (hCompare D₀ (le_max_right _ _))
end GeneralMultibrot.ActualSibling21
