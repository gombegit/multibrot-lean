/-
The true first kingdom defined by pullback of the actual depth-one
noncentral escape piece is exactly a critical puzzle piece of depth
1+r, where r is the actual first escape time. Every subsequent
critical-orbit return to this domain is shared by finite-cut
indistinguishable polynomials with the common true itinerary.
-/
module
public import GeneralMultibrot.ActualCommonSatelliteInitialChoice
public import GeneralMultibrot.ActualPuzzleDomainMapping

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualCommonSatelliteInitialChoice GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualCommonFirstKingdomItinerary
set_option maxHeartbeats 2500000

/-- Exact full iterate pullback from any true depth-n puzzle region
to its genuinely deeper (n+r) region. -/
theorem actual_depth_region_iterate_preimage {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:∀u∈A,‖u‖=1) (R:ℝ) (n r:ℕ):
    ((criticalIter d c)^[r]) ⁻¹' puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)=
      puzzleRegion hd c (pulledPhases d (n+r) A) (R/(d:ℝ)^(n+r)):=by
  rw [←actual_puzzle_region_preimage_exact hd hc hA R n,←preimage_comp,←iterate_add]
  exact actual_puzzle_region_preimage_exact hd hc hA R (n+r)

/-- Exact component pullback from any actual depth-n target puzzle
piece whose marked target is a true forward image of the source. -/
theorem actual_depth_component_iterate_preimage {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hA:∀u∈A,‖u‖=1) (R:ℝ) (n r:ℕ) {z:ℂ}
    (hz:(criticalIter d c)^[r] z∈puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)):
    connectedComponentIn (((criticalIter d c)^[r]) ⁻¹'
      connectedComponentIn (puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)) ((criticalIter d c)^[r] z)) z=
    connectedComponentIn (puzzleRegion hd c (pulledPhases d (n+r) A) (R/(d:ℝ)^(n+r))) z:=by
  rw [←component_preimage_of_component (return_continuous d c r) hz,
    actual_depth_region_iterate_preimage hd hc hA]

/-- The first kingdom associated with any actual positive departure
time r from the central depth-one puzzle piece, defined by the
actual preimage component of that departure piece. -/
def firstKingdom {d:ℕ} (hd:2≤d) (c x:ℂ) (R:ℝ) (r:ℕ):Set ℂ:=
  connectedComponentIn (((criticalIter d c)^[r]) ⁻¹'
    connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c x)) (R/(d:ℝ))) (criticalOrbit d c r)) 0

/-- Identification of the actual first kingdom with the genuine
critical piece of depth 1+r. No symbolic depth assignment. -/
theorem actual_first_kingdom_eq_critical_piece {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈RepellingInfinite d) (hx:orbitPoint d c x 1=x) {R:ℝ} (hR:0<R) (r:ℕ):
    firstKingdom hd c x R r=
      connectedComponentIn (puzzleRegion hd c (pulledPhases d (1+r) (actualLandedPhases d hd c x)) (R/(d:ℝ)^(1+r))) 0:=by
  have hp:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hx hR r 1
  have he:=actual_depth_component_iterate_preimage hd hc.1 (A:=actualLandedPhases d hd c x) (fun u hu=>hu.1) R 1 r (z:=0) (show (criticalIter d c)^[r] 0∈_ from hp)
  simpa only [firstKingdom,pow_one,criticalOrbit] using he

/-- For any shared true complete initial dividing portrait, the first
kingdom at any common escape time has exactly the same true critical
return times at the two actual parameters. In particular this applies
to the identical earliest q-return escape supplied by the corrected
satellite-or-first-escape criterion. -/
theorem actual_common_first_kingdom_return_times {d q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hx:orbitPoint d a x 1=x) (hy:orbitPoint d b y 1=y)
    (hP:actualLandedPhases d hd a x=actualLandedPhases d hd b y)
    (hQ:actualLandedPhases d hd a x⊆GeneralMultibrot.ActualEventualPhaseForbidden.eventualPhaseSet d 0 q)
    {R S:ℝ} (hR:0<R) (hS:0<S) (r:ℕ):
    {j:ℕ|criticalOrbit d a j∈firstKingdom hd a x R r}=
      {j:ℕ|criticalOrbit d b j∈firstKingdom hd b y S r}:=by
  rw [actual_first_kingdom_eq_critical_piece hd ha hx hR,actual_first_kingdom_eq_critical_piece hd hb hy hS]
  ext j
  have he:=actual_all_depth_critical_itinerary_from_common_portrait hd hq ha hb hCut hP hQ hR hS (1+r) 0 j
  simpa only [mem_setOf_eq,criticalOrbit_zero] using he

end GeneralMultibrot.ActualCommonFirstKingdomItinerary
