/- Reconstructed full original-label measured lift flow for AL
S4/8--10. Uses the SAME actual nested-inclusion lifts as the
escaping-family bound. No measurable good-family assumption and
no replacement of the original transverse label. Fresh checker pending. -/
module
public import GeneralMultibrot.ActualALCoherentEscapeGoodMass
public import GeneralMultibrot.CanonicalActualStarVisitSegments
public import GeneralMultibrot.CanonicalActualPartialLiftFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.CanonicalActualStarVisitSegments
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.CanonicalActualCompleteLiftSegment
namespace GeneralMultibrot.ActualALFullMeasuredLiftFlow
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{ι:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) ι D)
structure ActualOriginalFlow where
  F:GeneralMultibrot.FoliatedRectangleFlow.Flow (lm X) (volume.restrict D) 1
  pos:∀ell:Fin m×ℝ,∀t:ℝ,linePt ell.2 t∈(L ell.1).Good→F.pos (ell,t)=(L ell.1).endpoint (linePt ell.2 t)
  speed:∀ell:Fin m×ℝ,∀t:ℝ,linePt ell.2 t∈(L ell.1).Good→
    F.speed (ell,t)=‖deriv (L ell.1).endpoint (linePt ell.2 t)‖ₑ
  zero:∀ell:Fin m×ℝ,∀t:ℝ,linePt ell.2 t∉(L ell.1).Good→F.speed (ell,t)=0

theorem actual_original_flow (hD:IsOpen D)(hInj:∀i,InjOn (q i) (Bx (X i)))
    (hDis:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j))):
    Nonempty (ActualOriginalFlow L):=by
  have hd:DifferentiableOn ℂ (id:ℂ→ℂ) D:=differentiable_id.differentiableOn
  obtain ⟨F,hPos,hSpeed,hOut⟩:=actual_partial_rectangular_flow X q hD L hInj hDis hd
  have hJ:jacobianDensity (id:ℂ→ℂ)=1:=by funext z;simp[jacobianDensity]
  have hA:(volume.restrict D).withDensity (jacobianDensity (id:ℂ→ℂ))=volume.restrict D:=by rw[hJ,withDensity_one]
  let F':GeneralMultibrot.FoliatedRectangleFlow.Flow (lm X) (volume.restrict D) 1:=
    ⟨F.pos,F.speed,F.pos_meas,F.speed_meas,fun S hS=>by simpa only[hA] using F.area_le S hS⟩
  refine ⟨⟨F',fun ell t ht=>hPos (ell,t) ht,fun ell t ht=>?_,fun ell t ht=>hOut (ell,t) ht⟩⟩
  simpa using hSpeed (ell,t) ht

variable (F:ActualOriginalFlow L)
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- A physical unit gain of the actual smooth affine gap gives
a unit F.len on the SAME original leaf-height interval. -/
theorem actual_original_gap_gain {ell:Fin m×ℝ}
    (hComplete:∀t∈Ipar,linePt ell.2 t∈(L ell.1).Good)
    {s t:ℝ}(hs:0≤s)(hst:s<t)(ht:t≤1){ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hGain:∃sd:DifferentiableOn ℝ (fun u=>actualLiftedLeaf L ell (s+u*(t-s))) Ipar,
      1≤length (smoothCurve (fun u=>actualLiftedLeaf L ell (s+u*(t-s))) sd.continuousOn) ρ):
    1≤F.F.len ρ ell (Ioo s t):=by
  exact actual_unit_piece_len L F.F hComplete (fun t ht=>F.pos ell t (hComplete t ht))
    (fun t ht=>F.speed ell t (hComplete t ht)) hs hst ht hρ hGain

end GeneralMultibrot.ActualALFullMeasuredLiftFlow
