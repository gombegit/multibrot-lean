/-
Common normalized relative Yoccoz tableau at arbitrary positive
equipotential height, and actual relative first-kingdom critical
return times. No equality of numerical normalized phase labels.
-/
module
public import GeneralMultibrot.ActualRelativeModelItinerary
public import GeneralMultibrot.ActualCommonFirstKingdomItinerary

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualRelativeModelItinerary GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualRelativeFirstKingdom
set_option maxHeartbeats 3000000

/-- Any genuine finite landed phase family, viewed from filled-set
points, has the same slit component incidence at all positive cap
heights. -/
theorem actual_puzzle_phase_family_any_height {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hF:A.Finite) (hU:∀u∈A,‖u‖=1)
    (hL:∀u∈A,∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 v))
    {x y:ℂ} (hx:x∈filledJuliaSet d c) (hy:y∈filledJuliaSet d c)
    {R S:ℝ} (hR:0<R) (hS:0<S):
    y∈connectedComponentIn (puzzleRegion hd c A R) x↔y∈connectedComponentIn (puzzleRegion hd c A S) x:=by
  classical
  letI:Fintype A:=hF.fintype
  let k:=Fintype.card A
  let e:A≃Fin k:=Fintype.equivFin A
  let u:Fin k→ℂ:=fun i=>e.symm i
  have hRange:range u=A:=by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).2
    · intro hv
      exact ⟨e ⟨v,hv⟩,by simp [u]⟩
  have hNorm(i:Fin k):‖u i‖=1:=hU _ (e.symm i).2
  have hRay(i:Fin k):∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 v):=
    hL _ (e.symm i).2
  have hLand(i:Fin k):landingPoint (fun p=>globalChi d hd p.1 p.2) c (u i)∈filledJuliaSet d c:=by
    obtain ⟨v,hv⟩:=hRay i
    rw [landingPoint_eq hv]
    exact (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc (hNorm i) hv)
  rw [←hRange,puzzleRegion_eq_slit_range hd u hRay,puzzleRegion_eq_slit_range hd u hRay]
  exact actual_slit_component_equivalent_at_any_height hd hc hNorm hLand hx hy hR hS

/-- Full genuine dividing fixed portrait of a repelling-infinite
polynomial is finite, and every pulled portrait is finite and
actually landed. -/
theorem actual_fixed_full_portrait_finite {d:ℕ} (hd:2≤d) {c z:ℂ}
    (hc:c∈RepellingInfinite d) (hz:ExactPeriodicPoint d c z 1):
    (actualLandedPhases d hd c z).Finite:=by
  have hr:=hc.2.1 z 1 hz.periodic
  obtain ⟨u,hu,⟨r,hr0,hrP⟩,hL⟩:=repelling_periodic_ray_accessible hd one_pos (globalChart d hd) hc.1 hz.periodic.2 hr
  refine (eventualPhaseSet_finite hd hr0 (m:=0)).subset ?_
  intro v hv
  have hmu:cycleMultiplier d c z 1≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hr).ne')
  have he:=periodic_anchor_forces_every_landing_phase hd hc.1 hz hmu hr0 hu hv.1 hL hv.2 hrP
  exact ⟨hv.1,by simpa using he⟩

theorem actual_normalized_critical_puzzle_height {d:ℕ} (hd:2≤d) {c z:ℂ}
    (hc:c∈RepellingInfinite d) (hz:ExactPeriodicPoint d c z 1) (m k l:ℕ)
    {R S:ℝ} (hR:0<R) (hS:0<S):
    criticalOrbit d c l∈connectedComponentIn (puzzleRegion hd c
      (pulledPhases d m (actualLandedPhases d hd c z)) R) (criticalOrbit d c k)↔
    criticalOrbit d c l∈connectedComponentIn (puzzleRegion hd c
      (pulledPhases d m (actualLandedPhases d hd c z)) S) (criticalOrbit d c k):=
  actual_puzzle_phase_family_any_height hd hc.1 (pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hz))
    (fun u hu=>hu.1) (fun u hu=>pulled_initial_portrait_lands hd hc.1 hu)
    (criticalOrbit_in_filled_of_connected hd hc.1 k) (criticalOrbit_in_filled_of_connected hd hc.1 l) hR hS

/-- Every actual strong paired old return yields genuine normalized
models with common critical-pair puzzle incidence at ALL positive
height choices, and identical actual first-kingdom return times at
every chosen first escape time r. -/
theorem actual_pair_models_common_first_kingdom_times {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (Sfull:StrongPairedReturn d hd a b n):
    ∃ Ca:ModelChart Sfull.base.left,∃Cb:ModelChart Sfull.base.right,∃x∈littleFill Sfull.base.left.L,
      ∃y∈littleFill Sfull.base.right.L,
        ExactPeriodicPoint d Ca.a (Ca.J x) 1∧ExactPeriodicPoint d Cb.a (Cb.J y) 1∧
        (∀m k l:ℕ,∀R S:ℝ,0<R→0<S→
          (criticalOrbit d Ca.a l∈connectedComponentIn (puzzleRegion hd Ca.a
            (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) R) (criticalOrbit d Ca.a k)↔
          criticalOrbit d Cb.a l∈connectedComponentIn (puzzleRegion hd Cb.a
            (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))) S) (criticalOrbit d Cb.a k)))∧
        ∀r:ℕ,∀R S:ℝ,0<R→0<S→
          {j:ℕ|criticalOrbit d Ca.a j∈firstKingdom hd Ca.a (Ca.J x) R r}=
          {j:ℕ|criticalOrbit d Cb.a j∈firstKingdom hd Cb.a (Cb.J y) S r}:=by
  obtain ⟨Ca,Cb,x,hx,y,hy,q,hq,hxp,hyp,hxP,hyP,hDivA,hDivB,hIt⟩:=
    actual_pair_straightened_models_common_relative_itinerary hd ha hb hCut Sfull
  have hAll(m k l:ℕ)(R S:ℝ)(hR:0<R)(hS:0<S):
      criticalOrbit d Ca.a l∈connectedComponentIn (puzzleRegion hd Ca.a
        (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) R) (criticalOrbit d Ca.a k)↔
      criticalOrbit d Cb.a l∈connectedComponentIn (puzzleRegion hd Cb.a
        (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))) S) (criticalOrbit d Cb.a k):=
    (actual_normalized_critical_puzzle_height hd Ca.ha hxP m k l hR one_pos).trans
      ((hIt m k l).trans (actual_normalized_critical_puzzle_height hd Cb.ha hyP m k l one_pos hS))
  refine ⟨Ca,Cb,x,hx,y,hy,hxP,hyP,hAll,?_⟩
  intro r R S hR hS
  rw [actual_first_kingdom_eq_critical_piece hd Ca.ha hxP.periodic.2 hR,
    actual_first_kingdom_eq_critical_piece hd Cb.ha hyP.periodic.2 hS]
  ext j
  have he:=hAll (1+r) 0 j (R/(d:ℝ)^(1+r)) (S/(d:ℝ)^(1+r)) (by positivity) (by positivity)
  simpa only [mem_setOf_eq,criticalOrbit_zero] using he

end GeneralMultibrot.ActualRelativeFirstKingdom
