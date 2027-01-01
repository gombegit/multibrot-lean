/-  Degree-general B14 rigidity from the actual Side+CMP data.
No hypothetical PieceQc, PcEx, uniform metric comparison, E-step
transport, End, or Htp assumption remains in this wrapper. The
physical shared-τ datum is the actual construction's literal
residue-indexing law. Upstream width and actual Side/CMP data
remain the required inputs, and the source must be kernel checked. -/
module
public import GeneralMultibrot.ActualB14TrueAccessRigidity
public import GeneralMultibrot.ActualB14SidePcExActualProducer
@[expose] public section
noncomputable section
open Set Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualB14PieceQc GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_general_B14_rigidity_from_actual_side
    {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l bound:ℕ}{r Λ R C δ:ℝ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (B:ActualSideCombinatorics p l bound δ)
    (S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<R)(hC:0≤C)
    (hCmp:ActualGeneralCmp S T)(hShareA:ActualSharedTau S)(hShareB:ActualSharedTau T):a=b:=by
  obtain ⟨K,hK,hPieces⟩:=actual_uniform_side_piece_classes_from_cmp B S T ha.1 hb.1 hr hΛ hR hC hCmp
  obtain ⟨Root⟩:=actual_fixed_root_exterior_comparison B S T ha.1 hb.1 hr hΛ hCmp
  have hUniform:=actual_uniform_metric_sewn_from_piece_classes B S T ha.1 hb.1 hr hΛ hK Root hPieces hShareA hShareB
  exact actual_general_B14_rigidity_from_uniform_metric_gluing ha hb haB B S T hCmp hUniform

end GeneralMultibrot.ActualNormalizedFilledEnd
