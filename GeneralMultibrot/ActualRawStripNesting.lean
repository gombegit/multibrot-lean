/-
Private general-degree Multibrot.
Exact marked raw-strip nesting at all positive-multiple intermediate
residues. Old boundary ray images remain on the true old portrait
and hence cannot cross the new characteristic target. No survivor
identity for intermediate phases is used.
-/
module
public import GeneralMultibrot.ActualRawStripMarkedLift
public import GeneralMultibrot.ActualOldAttachmentTransport
public import Mathlib.Topology.Separation.Connected
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualNestedRawStripMarks

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualMarkedRayCuts
noncomputable section
namespace GeneralMultibrot.ActualRawStripNesting
set_option maxHeartbeats 1900000

/-- Exact map of a genuine completed physical ray under any finite
iterate, including its actually landed vertex. -/
theorem actual_completed_ray_maps {d k:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (A:ℝ) :
    MapsTo ((criticalIter d c)^[k]) (actualClosedRay hd c A b)
      (actualClosedRay hd c ((d:ℝ)^k*A) ((criticalIter d c)^[k] b)) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩:=hz
  refine ⟨(d:ℝ)^k*t,show 0≤(d:ℝ)^k*t from mul_nonneg (by positivity) ht,?_⟩
  rcases ht.eq_or_lt with rfl|ht
  · simp [completedRay,extendLanding]
  · have ht':0<(d:ℝ)^k*t:=by positivity
    rw [completedRay,extendLanding,if_pos ht',completedRay,extendLanding,if_pos ht]
    exact (physicalStrip_iterate hd hc (q:=(t,A)) ht k).symm

theorem actual_ray_shift_lands {d k:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A:ℝ} (hA:A∈landingAngles d hd c b) :
    (d:ℝ)^k*A∈landingAngles d hd c ((criticalIter d c)^[k] b) := by
  have e:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) k hA
  change Tendsto (rayPt _ c (phaseAngle ((d:ℝ)^k*A))) _ _
  rw [show (d:ℝ)^k=((d^k:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  exact e

/-- A selected old boundary-pair lift maps under its remaining
return into the exact designated old characteristic pair. The
additional iterate then maps into the old orbit's full ray star. -/
theorem actual_old_boundary_pair_return_maps_star {d n k:ℕ} (hd:2≤d) {c x b:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hx:(criticalIter d c)^[n] x=b)
    (hLift:((phaseAngle P)^(d^n)=phaseAngle A∧(phaseAngle Q)^(d^n)=phaseAngle B)∨
      ((phaseAngle P)^(d^n)=phaseAngle B∧(phaseAngle Q)^(d^n)=phaseAngle A)) :
    MapsTo ((criticalIter d c)^[n+k]) (cut hd c x P Q)
      (star d hd c ((criticalIter d c)^[k] b)) := by
  let f:=criticalIter d c
  have hOne {R S:ℝ} (hRS:(phaseAngle R)^(d^n)=phaseAngle S) (hS:S∈landingAngles d hd c b) :
      MapsTo (f^[n+k]) (actualClosedRay hd c R x) (star d hd c (f^[k] b)) := by
    have hfirst:=actual_completed_ray_maps (k:=n) (b:=x) hd hc R
    have he:actualClosedRay hd c ((d:ℝ)^n*R) (f^[n] x)=actualClosedRay hd c S b:=by
      rw [hx,closedRay_phase_eq,closedRay_phase_eq,
        show (d:ℝ)^n=((d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hRS]
    rw [he] at hfirst
    have hsecond:=actual_completed_ray_maps (k:=k) (b:=b) hd hc S
    have hSub:actualClosedRay hd c ((d:ℝ)^k*S) (f^[k] b)⊆star d hd c (f^[k] b):=
      ray_sub_star hd (actual_ray_shift_lands (k:=k) hd hc hS)
    intro z hz
    have hF:f^[n+k] z=f^[k] (f^[n] z):=by rw [←iterate_add_apply,Nat.add_comm]
    rw [hF]
    exact hSub (hsecond (hfirst hz))
  rcases hLift with ⟨hP,hQ⟩|⟨hP,hQ⟩
  · rintro z (hz|hz)
    · exact hOne hP hA hz
    · exact hOne hQ hB hz
  · rintro z (hz|hz)
    · exact hOne hP hB hz
    · exact hOne hQ hA hz

/-- The new physical raw source cannot cross any old strip boundary
when its actual image misses the old portrait. Its lower Green cap
and one genuine common interior point then force exact nesting. -/
theorem actual_raw_strip_nested_from_ray_marks {d n k l:ℕ} (hd:2≤d)
    {c b q a a':ℂ} (hc:c∈multibrotSet d) {A B A' B' H H':ℝ}
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    {x:Fin l→ℂ} {P Q:Fin l→ℝ}
    (hx:∀j,(criticalIter d c)^[n] (x j)=b)
    (hLift:∀j,((phaseAngle (P j))^(d^n)=phaseAngle A∧(phaseAngle (Q j))^(d^n)=phaseAngle B)∨
      ((phaseAngle (P j))^(d^n)=phaseAngle B∧(phaseAngle (Q j))^(d^n)=phaseAngle A))
    (hEqOld:connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H b)) a=
      {z|greenPotential d c z<H/(d:ℝ)^n}∩⋂j,inside hd c (x j) (P j) (Q j))
    (hHeight:H'/(d:ℝ)^(n+k)≤H/(d:ℝ)^n)
    (hAvoid:Disjoint (star d hd c ((criticalIter d c)^[k] b)) (sectorBelow hd c A' B' H' q))
    (hMeet:(connectedComponentIn (((criticalIter d c)^[n+k])⁻¹' (sectorBelow hd c A' B' H' q)) a'∩
      connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H b)) a).Nonempty) :
    connectedComponentIn (((criticalIter d c)^[n+k])⁻¹' (sectorBelow hd c A' B' H' q)) a'⊆
      connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H b)) a := by
  let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H b)) a
  let W':=connectedComponentIn (((criticalIter d c)^[n+k])⁻¹' (sectorBelow hd c A' B' H' q)) a'
  obtain ⟨z,hz',hz⟩:=hMeet
  have hEqW:W={z|greenPotential d c z<H/(d:ℝ)^n}∩⋂ j,inside hd c (x j) (P j) (Q j):=hEqOld
  have hzIn(j:Fin l):z∈inside hd c (x j) (P j) (Q j):=by change z∈W at hz;rw [hEqW] at hz;exact mem_iInter.1 hz.2 j
  have hSub(j:Fin l):W'⊆(cut hd c (x j) (P j) (Q j))ᶜ:=by
    intro w hw hG
    exact disjoint_left.1 hAvoid
      (actual_old_boundary_pair_return_maps_star (n:=n) (k:=k) hd hc hA hB (hx j) (hLift j) hG)
      (show w∈(((criticalIter d c)^[n+k])⁻¹' (sectorBelow hd c A' B' H' q)) from connectedComponentIn_subset _ _ hw)
  have hIn(j:Fin l):W'⊆inside hd c (x j) (P j) (Q j):=by
    have e:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hz' (hSub j)
    have he:inside hd c (x j) (P j) (Q j)=connectedComponentIn (cut hd c (x j) (P j) (Q j))ᶜ z:=
      connectedComponentIn_eq (hzIn j)
    exact Eq.mpr (congrArg (fun S:Set ℂ=>W'⊆S) he) e
  intro w hw
  change w∈W
  rw [hEqW]
  refine ⟨?_,mem_iInter.2 (fun j=>hIn j hw)⟩
  have he:greenPotential d c ((criticalIter d c)^[n+k] w)<H':=
    (show w∈(((criticalIter d c)^[n+k])⁻¹' (sectorBelow hd c A' B' H' q)) from connectedComponentIn_subset _ _ hw).2
  rw [greenPotential_iterate d hd] at he
  have hD:0<(d:ℝ)^(n+k):=by positivity
  have hlow:greenPotential d c w<H'/(d:ℝ)^(n+k):=(lt_div_iff₀ hD).2 (by rwa [mul_comm])
  exact hlow.trans_le hHeight

/-- Actual nested nontrivial child material meets both open raw
strips away from their finite marked boundary fibers. This supplies
the open intersection premise of exact raw-strip nesting. -/
theorem actual_nested_phase_raw_strips_meet {d:ℕ} (hd:2≤d)
    {c:ℂ} {C C' W W':Set ℂ} {l l':ℕ}
    {x:Fin l→ℂ} {y:Fin l'→ℂ}
    (hC'C:C'⊆C) (hCcon:IsPreconnected C') (hCne:C'.Nontrivial)
    (hOld:C\range x⊆W) (hNew:C'\range y⊆W') :
    (W'∩W).Nonempty := by
  obtain ⟨z,hz,hNo⟩:= (hCcon.infinite_of_nontrivial hCne).exists_notMem_finite
    ((finite_range x).union (finite_range y))
  exact ⟨z,hNew ⟨hz,fun h=>hNo (Or.inr h)⟩,hOld ⟨hC'C hz,fun h=>hNo (Or.inl h)⟩⟩

/-- Whole old-star exclusion from an actual raw source, not just
exclusion of its periodic vertices. Actual rays map into actual old
stars and the given global target excludes that old system. -/
theorem actual_old_stars_avoid_raw_source {d n:ℕ} (hd:2≤d) {c q a:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} {X:Set ℂ}
    (hX:MapsTo ((criticalIter d c)^[n]) X X)
    (hAvoid:Disjoint (oldCuts d hd c X) (sectorBelow hd c A B H q)) :
    Disjoint (oldCuts d hd c X)
      (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a) := by
  refine disjoint_left.2 ?_
  intro z hz hzW
  obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
  obtain ⟨u,hu,hRay⟩:=mem_iUnion₂.1 hzx
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  have hθLand:θ∈landingAngles d hd c x:=by
    change Tendsto (rayPt _ c (phaseAngle θ)) _ _
    rw [hθ];exact hu.2
  have hzR:z∈actualClosedRay hd c θ x:=by
    rw [closedRay_phase_eq,hθ]
    exact hRay
  have hShift:=actual_completed_ray_maps (k:=n) hd hc θ hzR
  have hShiftLand:=actual_ray_shift_lands (k:=n) hd hc hθLand
  have hFz:(criticalIter d c)^[n] z∈oldCuts d hd c X:=
    mem_iUnion₂.2 ⟨_,hX hx,ray_sub_star hd hShiftLand hShift⟩
  exact disjoint_left.1 hAvoid hFz (show z∈(((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) from connectedComponentIn_subset _ _ hzW)

end GeneralMultibrot.ActualRawStripNesting
