/- The raw measured test is run on the literal Q.base physical flow,
not on a transported center flow. The only change is an area
normalization by the true finite-horizon QR factor ≥1. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedSource
public import GeneralMultibrot.ActualPrimitiveRawMeasuredFromFamilyFull
@[expose] public section
noncomputable section
open Set Function MeasureTheory ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
namespace GeneralMultibrot.ActualPrimitivePseudoRawFlowExact
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}{hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
variable {D₀:ℕ}(hDeg:d^τ≤D₀)
local notation "BB" => (ActualPrimitivePseudoPreparedSource.PseudoPrepared.base hd C H D A b hneq Q hDeg)
local notation "V"=>(criticalIter d c∘φ)^[τ*p]⁻¹'U
def physicalCoord:(BB).UN→ℂ:=id
theorem actual_coordinate_meas:Measurable (physicalCoord Q hDeg):=measurable_id
theorem actual_base_measure_exact:
    Measure.map (physicalCoord Q hDeg) (BB).AN=(ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ).restrict V:=by
  change Measure.map id ((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ).restrict V)=_
  rw[Measure.map_id]
theorem actual_base_measure_le(hΛ:1≤Λ):
    Measure.map (physicalCoord Q hDeg) (BB).AN≤volume:=by
  rw[actual_base_measure_exact]
  have hc:((ENNReal.ofReal Λ)⁻¹:ℝ≥0∞)≤1:=by
    exact (ENNReal.inv_le_one).2 (by rw[←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hΛ)
  rw[Measure.le_iff']
  intro S
  simp only [Measure.smul_apply,smul_eq_mul]
  calc
    _≤((ENNReal.ofReal Λ)⁻¹:ℝ≥0∞)*(volume:Measure ℂ) S:=
      mul_le_mul_of_nonneg_left (Measure.le_iff'.mp Measure.restrict_le_self S) (by positivity)
    _≤1*(volume:Measure ℂ) S:=mul_le_mul_of_nonneg_right hc (by positivity)
    _=(volume:Measure ℂ) S:=one_mul _
theorem actual_base_leaf_position(l:(BB).Leaf)(y:ℝ)(hy:y∈Ioo (0:ℝ) 1)(hV:Q.W.data.g l y∈V):
    physicalCoord Q hDeg ((BB).flow.pos (l,y))=Q.W.data.g l y:=Q.W.data.pos l y hy hV
theorem actual_base_leaf_velocity(l:(BB).Leaf)(y:ℝ)(hy:y∈Ioo (0:ℝ) 1)(hV:Q.W.data.g l y∈V):
    (BB).flow.speed (l,y)=‖deriv (Q.W.data.g l) y‖ₑ:=Q.W.data.vel l y hy hV
end GeneralMultibrot.ActualPrimitivePseudoRawFlowExact
