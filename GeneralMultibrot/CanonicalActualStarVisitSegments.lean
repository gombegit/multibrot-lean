/-
Private general-degree Multibrot AL8.2/9.2/10.1. A true physical
marked piece with a unit-gain density on its actual analytic
sheet gives exactly the unit F.len of its ORIGINAL leaf-height
interval. Disjoint genuine contact gap intervals, not abstract
unit hits, contribute the multi-star and repeated-star losses.
-/
module
public import GeneralMultibrot.CanonicalActualCompleteLiftSegment
public import GeneralMultibrot.CanonicalActualStarFlowGain
public import GeneralMultibrot.CanonicalActualThresholdGoodMass

@[expose] public section
open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualCompleteLiftSegment
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.CanonicalActualStarVisitSegments
set_option maxHeartbeats 1500000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
variable (A:∀i,MarkedInitialLift (X i) (q i) f D)
variable {μ:Measure (Fin m×ℝ)}{ν:Measure ℂ}{κ:ℝ≥0∞}(F:Flow μ ν κ)

/-- The actual unit-length assertion for a selected physical
smooth piece transfers to the measured flow on that SAME time
segment, by true affine arclength equality. -/
theorem actual_unit_piece_len {ell:Fin m×ℝ}
    (hComplete:∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good)
    (hPos:∀t∈Ipar,F.pos (ell,t)=actualLiftedLeaf A ell t)
    (hSpeed:∀t∈Ipar,F.speed (ell,t)=‖deriv (A ell.1).endpoint (linePt ell.2 t)‖ₑ)
    {p r:ℝ}(hp:0≤p)(hpr:p<r)(hr:r≤1){ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hLen:∃sd:DifferentiableOn ℝ (fun t=>actualLiftedLeaf A ell (p+t*(r-p))) Ipar,
      1≤length (smoothCurve (fun t=>actualLiftedLeaf A ell (p+t*(r-p))) sd.continuousOn) ρ):
    1≤F.len ρ ell (Ioo p r):=by
  obtain ⟨sd,he⟩:=actual_complete_lifted_segment_length A F hComplete hPos hSpeed hp hpr hr hρ
  obtain ⟨sd',hLen⟩:=hLen
  rwa [he]

/-- Outer-star estimate for actual complete lifted leaf segments
in distinct genuine physical star-test metrics. The area estimates
come from the exact selected rectangle sheet assembly; there is
no assumed length bound on a formal whole leaf. -/
theorem actual_many_star_lifted_mass [SFinite μ] {n:ℕ}
    (ρ:Fin n→ℂ→ℝ≥0∞)(hρ:∀i,Measurable (ρ i)){E:Set (Fin m×ℝ)}
    (hComplete:∀ell∈E,∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good)
    (hPos:∀ell∈E,∀t∈Ipar,F.pos (ell,t)=actualLiftedLeaf A ell t)
    (hSpeed:∀ell∈E,∀t∈Ipar,F.speed (ell,t)=‖deriv (A ell.1).endpoint (linePt ell.2 t)‖ₑ)
    (hPiece:∀ell∈E,∃p r:Fin n→ℝ,
      (∀i,0≤p i∧p i<r i∧r i≤1)∧(Pairwise fun i j=>Disjoint (Ioo (p i) (r i)) (Ioo (p j) (r j)))∧
      ∀i,∃sd:DifferentiableOn ℝ (fun t=>actualLiftedLeaf A ell (p i+t*(r i-p i))) Ipar,
        1≤length (smoothCurve (fun t=>actualLiftedLeaf A ell (p i+t*(r i-p i))) sd.continuousOn) (ρ i)):
    (n:ℝ≥0∞)^2*μ E≤κ*(∑i,∫⁻z,(ρ i z)^2 ∂ν):=by
  apply F.actual_many_star_visit_mass ρ hρ
  intro ell he
  obtain ⟨p,r,hB,hDis,hLen⟩:=hPiece ell he
  refine ⟨fun i=>Ioo (p i) (r i),fun _=>measurableSet_Ioo,hDis,fun i t ht=>⟨(hB i).1.trans_lt ht.1,ht.2.trans_le (hB i).2.2⟩,?_⟩
  intro i
  exact actual_unit_piece_len A F (hComplete ell he) (hPos ell he) (hSpeed ell he)
    (hB i).1 (hB i).2.1 (hB i).2.2 (hρ i) (hLen i)

/-- The exact repeated visit to one genuine star metric uses two
actual disjoint positive-height intervals. -/
theorem actual_two_lifted_piece_total {ell:Fin m×ℝ}
    (hComplete:∀t∈Ipar,linePt ell.2 t∈(A ell.1).Good)
    (hPos:∀t∈Ipar,F.pos (ell,t)=actualLiftedLeaf A ell t)
    (hSpeed:∀t∈Ipar,F.speed (ell,t)=‖deriv (A ell.1).endpoint (linePt ell.2 t)‖ₑ)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)(p r:Fin 2→ℝ)
    (hB:∀i,0≤p i∧p i<r i∧r i≤1)(hDis:Pairwise fun i j=>Disjoint (Ioo (p i) (r i)) (Ioo (p j) (r j)))
    (hLen:∀i,∃sd:DifferentiableOn ℝ (fun t=>actualLiftedLeaf A ell (p i+t*(r i-p i))) Ipar,
        1≤length (smoothCurve (fun t=>actualLiftedLeaf A ell (p i+t*(r i-p i))) sd.continuousOn) ρ):
    2≤F.len ρ ell Ipar:=by
  have h:=F.actual_disjoint_segment_length_bound ρ ell (fun i=>Ioo (p i) (r i))
    (fun _=>measurableSet_Ioo) hDis (fun i t ht=>⟨(hB i).1.trans_lt ht.1,ht.2.trans_le (hB i).2.2⟩)
    (fun i=>actual_unit_piece_len A F hComplete hPos hSpeed (hB i).1 (hB i).2.1 (hB i).2.2 hρ (hLen i))
  simpa using h

end GeneralMultibrot.CanonicalActualStarVisitSegments
