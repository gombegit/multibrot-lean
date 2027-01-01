/- Recovery reconstruction: physical partial (joint-open) coordinate
field, not a full box holomorphic extension. -/
module
public import GeneralMultibrot.ActualALPartialGradientCoarea
public import GeneralMultibrot.PrimitiveActualGradientWrapperChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveFiniteFlowCoarea
open GeneralMultibrot.PrimitiveActualGradientCoarea GeneralMultibrot.ActualALPartialGradientCoarea
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow GeneralMultibrot.PrimitiveActualLiteralGradient
namespace GeneralMultibrot.ActualALPartialLiteralGradient
set_option maxHeartbeats 1900000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {m:ℕ}{U:Set ((Fin m×ℝ)×ℝ)}(hU:MeasurableSet U)
variable (L:U→S)(hL:Measurable L)(hInj:Injective L)(z₀:S)
variable (X:Fin m→ℝ)(q:Fin m→ℂ→ℂ)
variable (H:ℂ→ℂ){W:Set ℂ}(hWo:IsOpen W)(hH:DifferentiableOn ℂ H W)
variable {G F:S→ℂ}(hG:Continuous G)(hF:Continuous F)
variable (hComp:∀z,G z=H (F z))(hReg:∀z:S,deriv H (F z)≠0)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G⁻¹'{z}).encard:ℝ≥0∞))
variable (B:Fin m→Set ℂ)(hBo:∀i,IsOpen (B i))
variable (hq:∀i,DifferentiableOn ℂ (q i) (B i))
variable (hqI:∀i,InjOn (q i) (B i))(hQW:∀i,MapsTo (q i) (B i) W)
variable (hGood:∀v∈U,coord v∈B v.1.1)
variable (hBox:∀v∈U,coord v∈Bx (X v.1.1))
variable (hOrig:∀v:U,F (L v)=q v.val.1.1 (coord v.val))

def partialLiteralGrad (K:Set (Fin m×ℝ)):S→ℝ≥0∞:=
  grad (H:=H) (pos:=pos L z₀) (dom:=rowDom U) q (inverseCoord L) K

include hU hL hInj hWo hH hG hF hComp hReg hLoc hA hBo hq hqI hQW hGood hBox hOrig in
theorem actual_partial_literal_gradient_energy (K:Set (Fin m×ℝ))(hK:MeasurableSet K):
    Measurable (partialLiteralGrad L z₀ q H K)∧
      ∫⁻z,partialLiteralGrad L z₀ q H K z^2 ∂AS≤(lm X) K:=by
  exact actual_partial_gradient_energy X hG hF hWo hH hComp hReg (local_open_inj hLoc) hA q B hBo hq hqI hQW
    (pos_measurable hU L hL z₀) (show MeasurableSet {v:((Fin m×ℝ)×ℝ)|v.2∈rowDom U v.1} from hU)
    (literal_pos_inj L hInj z₀) (inverseCoord L) (inverse_at L hInj z₀)
    (literal_box X hBox) (fun i x y hy=>hGood ((i,x),y) hy) (literal_orig L z₀ q hOrig) K hK

include hU hL hInj hWo hH hG hF hComp hReg hLoc hA hBo hq hqI hQW hGood hBox hOrig in
theorem actual_partial_literal_crossing (K K':Set (Fin m×ℝ))(hK:MeasurableSet K)(hK':MeasurableSet K')
    (γ:S≃ₜS)(hγ:∀z,G (γ z)=G z):
    ((lm X).prod (lm X)) (actualCrossingSet (pos L z₀) (rowDom U) γ.toMeasurableEquiv K K')≤
      ∫⁻z,partialLiteralGrad L z₀ q H K z*partialLiteralGrad L z₀ q H K' (γ.symm z) ∂AS:=by
  exact actual_partial_crossing_coarea X hG hF hWo hH hComp hReg (local_open_inj hLoc) hA q B hBo hq hqI hQW
    (pos_measurable hU L hL z₀) (show MeasurableSet {v:((Fin m×ℝ)×ℝ)|v.2∈rowDom U v.1} from hU)
    (literal_pos_inj L hInj z₀) (inverseCoord L) (inverse_at L hInj z₀)
    (literal_box X hBox) (fun i x y hy=>hGood ((i,x),y) hy) (literal_orig L z₀ q hOrig) K K' hK hK' γ hγ

end GeneralMultibrot.ActualALPartialLiteralGradient
