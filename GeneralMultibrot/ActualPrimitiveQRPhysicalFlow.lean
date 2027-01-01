/- Literal physical area pushforward of a smooth real inverse branch.
No analyticity assumption on the corrected-map inverse. Existing
foliated rectangle Flow uses the true differentiated real inverse;
this theorem moves its positions to actual physical coordinates and
eliminates the pulled Jacobian area by real change of variables. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
public import GeneralMultibrot.FoliatedRectangleFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
namespace GeneralMultibrot.ActualPrimitiveQRPhysicalFlow
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_QR_branch_area_map {V:Set ℂ}(hV:IsOpen V){g:ℂ→ℂ}
    (hG:DifferentiableOn ℝ g V)(hI:InjOn g V){κ:ℝ}(hκ:0<κ)
    (hQR:∀z∈V,QR κ (fderiv ℝ g z)):
    Measure.map (V.piecewise g 0) (AN g V)=volume.restrict (g ''V):=by
  classical
  let f:=V.piecewise g 0
  have hf:Measurable f:=hG.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet
  have hPos(z:ℂ)(hz:z∈V):0≤(fderiv ℝ g z).det:=by
    have H:=hQR z hz
    unfold QR at H
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans H) hκ
  ext T hT
  let S:=f⁻¹'T∩V
  have hS:MeasurableSet S:=(hf hT).inter hV.measurableSet
  have hSV:S⊆V:=inter_subset_right
  have he:g ''S=T∩g ''V:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨by have h:=hw.1; change V.piecewise g 0 w∈T at h; rw[piecewise_eq_of_mem V g 0 hw.2] at h; exact h,⟨w,hw.2,rfl⟩⟩
    · rintro ⟨hz,⟨w,hw,rfl⟩⟩
      exact ⟨w,⟨by change V.piecewise g 0 w∈T;rw[piecewise_eq_of_mem V g 0 hw];exact hz,hw⟩,rfl⟩
  rw[Measure.map_apply hf hT,AN,withDensity_apply _ (hf hT),
    Measure.restrict_restrict (hf hT),Measure.restrict_apply hT,←he]
  have hD:∀z∈S,HasFDerivWithinAt g (fderiv ℝ g z) S z:=fun z hz=>
    ((hG z (hSV hz)).differentiableAt (hV.mem_nhds (hSV hz))).hasFDerivAt.hasFDerivWithinAt
  have h:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hD (hI.mono hSV) (fun _=> (1:ℝ≥0∞))
  simp only[mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  rw[h]
  exact setLIntegral_congr_fun hS (fun z hz=>by rw[abs_of_nonneg (hPos z (hSV hz))])

/-- The actual real-smooth branch's flow is a true physical flow, with
the same derivative speed and no artificial area form. -/
def actual_QR_branch_flow {Λ:Type*}[MeasurableSpace Λ]{μ:Measure Λ}
    {V:Set ℂ}(hV:IsOpen V){g:ℂ→ℂ}(hG:DifferentiableOn ℝ g V)(hI:InjOn g V)
    {κ:ℝ}(hκ:0<κ)(hQR:∀z∈V,QR κ (fderiv ℝ g z))
    (F:Flow μ (AN g V) (ENNReal.ofReal κ)):
    Flow μ (volume.restrict (g ''V)) (ENNReal.ofReal κ) where
  pos:=V.piecewise g 0∘F.pos
  speed:=F.speed
  pos_meas:=(hG.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet).comp F.pos_meas
  speed_meas:=F.speed_meas
  area_le:=by
    intro S hS
    let f:=V.piecewise g 0
    have hf:Measurable f:=hG.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet
    rw[←actual_QR_branch_area_map hV hG hI hκ hQR,Measure.map_apply hf hS]
    exact F.area_le _ (hf hS)
end GeneralMultibrot.ActualPrimitiveQRPhysicalFlow
