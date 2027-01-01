/- Real literal gradient for actual Borel selected lifts; unnormalized
physical upper-cover area and exact QR budget. Source-only. -/
module
public import GeneralMultibrot.ActualPrimitiveRealGradientCoarea
public import GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.ActualPrimitivePseudoFiniteFlowCoarea
open GeneralMultibrot.ActualPrimitiveRealGradientCoarea GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow
open GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveRealLiteralGradient
set_option maxHeartbeats 1900000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {m:ℕ}{U:Set ((Fin m×ℝ)×ℝ)}(hU:MeasurableSet U)
variable (L:U→S)(hL:Measurable L)(hInj:Injective L)(z₀:S)
variable (X:Fin m→ℝ)(q:Fin m→ℂ→ℂ)
variable (H:ℂ→ℂ){V:Set ℂ}{κ:ℝ}(hκ:0<κ)(hV:IsOpen V)(hH:ContDiffOn ℝ 1 H V)
variable {G F:S→ℂ}(hG:Continuous G)(hF:Continuous F)
variable (hComp:∀z,G z=H (F z))(hReg:∀z∈V,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt H (A:ℂ→L[ℝ]ℂ) z∧QR κ (A:ℂ→L[ℝ]ℂ))
variable (hFV:∀z:S,F z∈V)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G⁻¹'{z}).encard:ℝ≥0∞))
variable (hq:∀i,DifferentiableOn ℂ (q i) (Bx (X i)))
variable (hqI:∀i,InjOn (q i) (Bx (X i)))
variable (hBox:∀v∈U,coord v∈Bx (X v.1.1))
variable (hOrig:∀v:U,F (L v)=q v.val.1.1 (coord v.val))

def rowDom (U:Set ((Fin m×ℝ)×ℝ))(ℓ:Fin m×ℝ):Set ℝ:={y|(ℓ,y)∈U}
def inverseCoord : S→ℂ:=Function.extend L (fun z=>coord z.val) (fun _=>0)

include hInj in
theorem inverse_at (i:Fin m)(x y:ℝ)(hy:y∈rowDom U (i,x)):
    inverseCoord L (pos L z₀ ((i,x),y))=(x:ℂ)+(y:ℂ)*I:=by
  change ((i,x),y)∈U at hy
  rw [pos,dif_pos hy]
  exact hInj.extend_apply _ _ ⟨((i,x),y),hy⟩

include hInj in
theorem literal_pos_inj:InjOn (pos L z₀) U:=by
  intro z hz w hw he
  rw [pos,dif_pos hz,pos,dif_pos hw] at he
  exact congrArg Subtype.val (hInj he)

include hBox in
theorem literal_box (i:Fin m)(x y:ℝ)(hy:y∈rowDom U (i,x)):
    x∈Ioo 0 (X i)∧y∈Ioo 0 1:=by
  have he:=hBox ((i,x),y) hy
  change (coord ((i,x),y)).re∈Ioo 0 (X i)∧(coord ((i,x),y)).im∈Ioo 0 1 at he
  simpa [coord] using he

include hOrig in
theorem literal_orig (i:Fin m)(x y:ℝ)(hy:y∈rowDom U (i,x)):
    F (pos L z₀ ((i,x),y))=q i ((x:ℂ)+(y:ℂ)*I):=by
  change ((i,x),y)∈U at hy
  rw [pos,dif_pos hy]
  exact hOrig ⟨((i,x),y),hy⟩

include hLoc in
theorem local_open_inj : ∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N:=by
  intro z
  obtain ⟨N,hN,hI⟩:=hLoc z
  obtain ⟨V,hV,hVo,hz⟩:=mem_nhds_iff.1 hN
  exact ⟨V,hVo,hz,hI.mono hV⟩

def literalGrad (K:Set (Fin m×ℝ)):S→ℝ≥0∞:=
  grad (H:=H) (pos:=pos L z₀) (dom:=rowDom U) q (inverseCoord L) K

include hU hL hInj hκ hV hH hG hF hComp hReg hFV hLoc hA hq hqI hBox hOrig in
theorem actual_literal_gradient_energy (K:Set (Fin m×ℝ))(hK:MeasurableSet K):
    Measurable (literalGrad L z₀ q H K)∧
      ∫⁻z,literalGrad L z₀ q H K z^2 ∂AS≤ENNReal.ofReal κ*(lm X) K:=by
  exact actual_gradient_energy X hG hF hκ hV hH hComp hReg hFV (local_open_inj hLoc) hA q hq hqI
    (pos_measurable hU L hL z₀) (show MeasurableSet {v:((Fin m×ℝ)×ℝ)|v.2∈rowDom U v.1} from hU)
    (literal_pos_inj L hInj z₀) (inverseCoord L) (inverse_at L hInj z₀)
    (literal_box X hBox) (literal_orig L z₀ q hOrig) K hK

include hU hL hInj hκ hV hH hG hF hComp hReg hFV hLoc hA hq hqI hBox hOrig in
theorem actual_literal_crossing (K K':Set (Fin m×ℝ))(hK:MeasurableSet K)(hK':MeasurableSet K')
    (γ:S≃ₜS)(hγ:∀z,G (γ z)=G z):
    ((lm X).prod (lm X)) (actualCrossingSet (pos L z₀) (rowDom U) γ.toMeasurableEquiv K K')≤
      ∫⁻z,literalGrad L z₀ q H K z*literalGrad L z₀ q H K' (γ.symm z) ∂AS:=by
  exact actual_crossing_coarea X hG hF hκ hV hH hComp hReg hFV (local_open_inj hLoc) hA q hq hqI
    (pos_measurable hU L hL z₀) (show MeasurableSet {v:((Fin m×ℝ)×ℝ)|v.2∈rowDom U v.1} from hU)
    (literal_pos_inj L hInj z₀) (inverseCoord L) (inverse_at L hInj z₀)
    (literal_box X hBox) (literal_orig L z₀ q hOrig) K K' hK hK' γ hγ

end GeneralMultibrot.ActualPrimitiveRealLiteralGradient
