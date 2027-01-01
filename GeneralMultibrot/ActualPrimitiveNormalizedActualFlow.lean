/- The literal true physical rectangle and sheet flows can be used in
the arithmetic Base/LeafExtra without changing actual paths or their
velocities. Positive measure normalization changes only the displayed
uniform distortion coefficient. -/
module
public import GeneralMultibrot.ActualPrimitiveQRPhysicalFlow
public import GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
set_option autoImplicit false
open GeneralMultibrot

def toPrimitive {Λ S:Type*}[MeasurableSpace Λ][MeasurableSpace S]
    {μ:Measure Λ}{A:Measure S}{κ:ℝ≥0∞}(F:FoliatedRectangleFlow.Flow μ A κ):
    PrimitiveQuantitative.Flow μ A κ where
  pos:=F.pos
  speed:=F.speed
  pos_meas:=F.pos_meas
  speed_meas:=F.speed_meas
  area_le:=F.area_le

def normalize {Λ S:Type*}[MeasurableSpace Λ][MeasurableSpace S]
    {μ:Measure Λ}{A:Measure S}{κ:ℝ≥0∞}(F:PrimitiveQuantitative.Flow μ A κ)
    {Λ₀:ℝ≥0∞}(hΛ:Λ₀≠0)(hΛt:Λ₀≠∞):PrimitiveQuantitative.Flow μ (Λ₀⁻¹ • A) (κ*Λ₀) where
  pos:=F.pos
  speed:=F.speed
  pos_meas:=F.pos_meas
  speed_meas:=F.speed_meas
  area_le S hS:=by
    rw[Measure.smul_apply,smul_eq_mul,mul_assoc,←mul_assoc Λ₀,ENNReal.mul_inv_cancel hΛ hΛt,one_mul]
    exact F.area_le S hS

def enlarge {Λ S:Type*}[MeasurableSpace Λ][MeasurableSpace S]
    {μ:Measure Λ}{A:Measure S}{κ κ':ℝ≥0∞}(F:PrimitiveQuantitative.Flow μ A κ)
    (hκ:κ≤κ'):PrimitiveQuantitative.Flow μ A κ' where
  pos:=F.pos
  speed:=F.speed
  pos_meas:=F.pos_meas
  speed_meas:=F.speed_meas
  area_le S hS:=(F.area_le S hS).trans (by gcongr)

theorem actual_normalize_enlarge_length {Λ S:Type*}[MeasurableSpace Λ][MeasurableSpace S]
    {μ:Measure Λ}{A:Measure S}{κ κ' Λ₀:ℝ≥0∞}(F:PrimitiveQuantitative.Flow μ A κ)
    (hΛ:Λ₀≠0)(hΛt:Λ₀≠∞)(hκ:κ*Λ₀≤κ')(ρ:S→ℝ≥0∞)(a:Λ)(J:Set ℝ):
    (enlarge (normalize F hΛ hΛt) hκ).len ρ a J=F.len ρ a J:=rfl
end GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
