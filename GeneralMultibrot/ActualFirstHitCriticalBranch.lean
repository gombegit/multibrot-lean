/-
A true first positive hit of any full bounded connected open target
by the critical orbit gives an actual proper polynomial branch
of degree d, with exactly the initial critical point. No intervening
critical encounter follows directly from minimality, not from
an assumed first-return degree.
-/
module
public import GeneralMultibrot.ActualRelativeFirstKingdom
public import GeneralMultibrot.ActualValuePhaseRawCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualValuePhaseRawCore GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualFirstHitCriticalBranch
set_option maxHeartbeats 3200000

/-- A genuine bounded preimage component through zero over the first
hit has no intermediate critical encounters, is proper onto the
actual target, and has exactly d distinct points in every regular
fiber and one in the critical-value fiber. -/
theorem actual_first_hit_critical_branch {d r : ℕ} (hd:2≤d) (hr:0<r) (c:ℂ)
    {V:Set ℂ} (hVo:IsOpen V) (hVc:IsPreconnected V) (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ)
    (hHit:criticalOrbit d c r∈V) (hFirst:∀j:ℕ,0 < j→j < r→criticalOrbit d c j∉V) :
    let U:=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) 0
    IsOpen U∧IsPreconnected U∧Bornology.IsBounded U∧(0:ℂ)∈U∧
      ((criticalIter d c)^[r] '' U=V)∧
      (∀ z∈U, ∀ i:ℕ, 0 < i → i < r →(criticalIter d c)^[i] z≠0)∧
      (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩((criticalIter d c)^[r]) ⁻¹' D))∧
      (∀z∈U,cycleMultiplier d c z r=0↔z=0)∧
      (∀z∈U,(criticalIter d c)^[r] z=criticalOrbit d c r→z=0)∧
      (∀w∈V,w≠criticalOrbit d c r→
        Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[r] z=w}=d):=by
  let f:=criticalIter d c
  let F:=f^[r]
  let U:=connectedComponentIn (F ⁻¹' V) 0
  have h0:(0:ℂ)∈U:=mem_connectedComponentIn hHit
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c r)).connectedComponentIn
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hUb:Bornology.IsBounded U:=(iterate_preimage_bounded hd c r hVb).subset (connectedComponentIn_subset _ _)
  have hImage:F '' U=V:=by
    have he:=phase_image_component (n:=r) (i:=r) hd c le_rfl hVo hVb (a:=0) hHit
    have hComp:connectedComponentIn V (F 0)=V:=subset_antisymm (connectedComponentIn_subset _ _)
      (hVc.subset_connectedComponentIn hHit subset_rfl)
    simpa only [U,F,f,Nat.sub_self,iterate_zero,id_eq,preimage_id,hComp] using he
  have hSkip:∀ z∈U, ∀ i:ℕ, 0 < i → i < r →f^[i] z≠0:=by
    intro z hz i hi hir hZ
    have hVal:F z∈V:=(connectedComponentIn_subset _ _ : U⊆F ⁻¹' V) hz
    have hComp:f^[r-i] 0=F z:=by rw [←hZ,←iterate_add_apply,Nat.sub_add_cancel hir.le]
    apply hFirst (r-i) (by omega) (by omega)
    change f^[r-i] 0∈V
    rwa [hComp]
  have hProper(D:Set ℂ)(hD:IsCompact D)(hDV:D⊆V):IsCompact (U∩F ⁻¹' D):=
    component_preimage_compact hd c hVo hVb hD hDV
  have hCrit(z:ℂ)(hz:z∈U):cycleMultiplier d c z r=0↔z=0:=by
    constructor
    · intro he
      obtain ⟨i,hi,hZ⟩:=(cycleMultiplier_eq_zero_iff hd c z r).1 he
      by_cases h:i=0
      · simpa [h,orbitPoint] using hZ
      · exact False.elim (hSkip z hz i (Nat.pos_of_ne_zero h) hi hZ)
    · rintro rfl
      exact (cycleMultiplier_eq_zero_iff hd c 0 r).2 ⟨0,hr,by simp [orbitPoint]⟩
  exact ⟨hUo,hUc,hUb,h0,hImage,hSkip,hProper,hCrit,
    critical_return_fiber_unique hd c hr hVo hVb hVf hHit hSkip,
    fun w hw hne=>critical_return_fiber_natCard hd c hr hVo hVc hVb hVf hHit hSkip hw hne⟩

/-- In any actual Yoccoz puzzle, a depth-one noncritical target piece
first hit by the critical orbit is a genuine degree-d kingdom branch.
The source is the actual critical piece of depth 1+r. -/
theorem actual_first_kingdom_degree_d {d r : ℕ} (hd:2≤d) (hr:0<r)
    {c x:ℂ} (hc:c∈RepellingInfinite d) (hx:ExactPeriodicPoint d c x 1) {R:ℝ} (hR:0<R)
    (hFirst:∀j < r,criticalOrbit d c j∉connectedComponentIn
      (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c x)) (R/(d:ℝ))) (criticalOrbit d c r)):
    let V:=connectedComponentIn (puzzleRegion hd c
      (pulledPhases d 1 (actualLandedPhases d hd c x)) (R/(d:ℝ))) (criticalOrbit d c r)
    let U:=firstKingdom hd c x R r
    IsOpen U∧IsPreconnected U∧Bornology.IsBounded U∧(0:ℂ)∈U∧
      ((criticalIter d c)^[r] '' U=V)∧
      (∀ z∈U, ∀ i:ℕ, 0 < i → i < r →(criticalIter d c)^[i] z≠0)∧
      (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩((criticalIter d c)^[r]) ⁻¹' D))∧
      (∀z∈U,cycleMultiplier d c z r=0↔z=0)∧
      (∀w∈V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[r] z=w}=d)∧
      (∀j:ℕ,Disjoint ((criticalIter d c)^[j] '' frontier U) U):=by
  let A:=actualLandedPhases d hd c x
  let B:=puzzleRegion hd c (pulledPhases d 1 A) (R/(d:ℝ))
  let V:=connectedComponentIn B (criticalOrbit d c r)
  let U:=firstKingdom hd c x R r
  have hA:A.Finite:=actual_fixed_full_portrait_finite hd hc hx
  have hH:0<R/(d:ℝ):=by positivity
  have hFin: (pulledPhases d 1 A).Finite:=pulledPhases_finite hd hA
  have hLand(u:ℂ)(hu:u∈pulledPhases d 1 A):∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 v):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hOpenBound:=actual_puzzle_region_open_bounded hd hc.1 hFin (fun _ hu=>hu.1) hLand (R/(d:ℝ))
  have hHit0:criticalOrbit d c r∈B:=by
    simpa only [B,pow_one] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hx.periodic.2 hR r 1
  have hHit:criticalOrbit d c r∈V:=mem_connectedComponentIn hHit0
  have hVo:IsOpen V:=hOpenBound.1.connectedComponentIn
  have hVb:Bornology.IsBounded V:=hOpenBound.2.subset (connectedComponentIn_subset _ _)
  have hVf:IsPreconnected Vᶜ:=actual_puzzle_component_full hd hc.1 hFin (fun _ hu=>hu.1) hLand hH (criticalOrbit d c r)
  obtain ⟨hUo,hUc,hUb,h0,hImage,hSkip,hProper,hCrit,hUnique,hDegree⟩:=
    actual_first_hit_critical_branch hd hr c hVo isPreconnected_connectedComponentIn hVb hVf hHit (fun j _ hj=>hFirst j hj)
  have hFwd:MapsTo (fun z:ℂ=>z^d) A A:=by
    intro u hu
    have hL:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hx.periodic.2] at hL
    exact ⟨by simp [norm_pow,hu.1],hL⟩
  have hNice:∀j:ℕ,Disjoint ((criticalIter d c)^[j] '' frontier U) U:=by
    rw [show U=connectedComponentIn (puzzleRegion hd c (pulledPhases d (1+r) A) (R/(d:ℝ)^(1+r))) 0
      from actual_first_kingdom_eq_critical_piece hd hc hx.periodic.2 hR r]
    exact actual_puzzle_component_nice hd hc.1 hA hFwd (fun u hu=>⟨x,hu.2⟩) hR (1+r) 0
  exact ⟨hUo,hUc,hUb,h0,hImage,hSkip,hProper,hCrit,hDegree,hNice⟩

end GeneralMultibrot.ActualFirstHitCriticalBranch
