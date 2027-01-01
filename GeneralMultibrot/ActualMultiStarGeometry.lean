/- Actual open stars at each marked periodic vertex of a finite
dividing phase graph. Remove every other complete pulled ray; keep
exactly those rays landing at the chosen vertex. -/
module
public import GeneralMultibrot.ActualDividingPeriodicPhases
public import GeneralMultibrot.ActualRepellingFixedStar
public import GeneralMultibrot.ActualPuzzleClosureRay
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualLocalSectorForward
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.ActualLocalSectorForward GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.RayPullbackLanding
namespace GeneralMultibrot.ActualMultiStarGeometry
set_option maxHeartbeats 2000000

def multiRegion {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ):Set ℂ:=
  puzzleRegion hd c (pulledPhases d n (dividingPhases d hd c Q)) (R/(d:ℝ)^n)

def multiPiece {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ)(x:ℂ):Set ℂ:=
  connectedComponentIn (multiRegion hd c Q R n) x

def multiStarRegion {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ)(b:ℂ):Set ℂ:=
  puzzleRegion hd c (pulledPhases d n (dividingPhases d hd c Q)\actualLandedPhases d hd c b) (R/(d:ℝ)^n)

def multiStar {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ)(b:ℂ):Set ℂ:=
  connectedComponentIn (multiStarRegion hd c Q R n b) b

theorem pulled_dividing_lands {d Q:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)(n:ℕ)
    {u:ℂ}(hu:u∈pulledPhases d n (dividingPhases d hd c Q)):
    ∃x:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x):=by
  obtain ⟨_,x,hx,_⟩:=hu.2
  obtain ⟨y,hy,_,hyl⟩:=ray_landing_pullback_iterate hd (globalChart d hd) hc hu.1 n hx.2
  exact ⟨y,hyl⟩

theorem multiRegion_open_bounded {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈multibrotSet d)
    (R:ℝ)(n:ℕ):IsOpen (multiRegion hd c Q R n)∧Bornology.IsBounded (multiRegion hd c Q R n):=
  actual_puzzle_region_open_bounded hd hc (pulledPhases_finite hd (dividing_finite hd hQ c))
    (fun _ u=>u.1) (fun _ u=>pulled_dividing_lands hd hc n u) _

theorem multiStar_props {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:PeriodicPointOfPeriod d c b Q){R:ℝ}(hR:0<R)(n:ℕ):
    b∈multiStar hd c Q R n b∧IsOpen (multiStar hd c Q R n b)∧
      IsPreconnected (multiStar hd c Q R n b)∧Bornology.IsBounded (multiStar hd c Q R n b)∧
      IsPreconnected (multiStar hd c Q R n b)ᶜ:=by
  let A:=pulledPhases d n (dividingPhases d hd c Q)\actualLandedPhases d hd c b
  have hFin:A.Finite:=(pulledPhases_finite hd (dividing_finite hd hQ c)).subset sdiff_subset
  have hNorm:∀u∈A,‖u‖=1:=fun _ hu=>hu.1.1
  have hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=
    fun u hu=>pulled_dividing_lands hd hc.1 n hu.1
  have hB:b∈filledJuliaSet d c:=periodicPoint_bounded_orbit hb
  have hOff:b∉completeRaySet hd c A:=by
    rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
    · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 (hNorm u hu) ht (he.symm ▸ hB)
    · exact hu.2 ⟨hNorm u hu,hLand⟩
  have hm:b∈multiStarRegion hd c Q R n b:=by
    refine ⟨?_,hOff⟩
    change greenPotential d c b<R/(d:ℝ)^n
    rw [greenPotential_zero_of_mem_filled hd hB]
    positivity
  have hP:=actual_puzzle_region_open_bounded hd hc.1 hFin hNorm hL (R/(d:ℝ)^n)
  exact ⟨mem_connectedComponentIn hm,hP.1.connectedComponentIn,isPreconnected_connectedComponentIn,
    hP.2.subset (connectedComponentIn_subset _ _),
    actual_puzzle_component_full hd hc.1 hFin hNorm hL (by positivity:0<R/(d:ℝ)^n) b⟩

theorem multiStar_antitone {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R):Antitone (fun n:ℕ=>multiStar hd c Q R n b):=by
  intro n m hnm
  apply connectedComponentIn_mono
  intro z hz
  refine ⟨?_,?_⟩
  · have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact hz.1.trans_le (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ hdR hnm))
  · rintro ⟨u,hu,hL⟩
    exact hz.2 ⟨u,⟨pulledPhases_mono_depth d (dividing_forward hd hQ hc) hnm hu.1,hu.2⟩,hL⟩

theorem multiStar_contains_incident_piece {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:PeriodicPointOfPeriod d c b Q){R:ℝ}(hR:0<R)(n:ℕ){x:ℂ}
    (hTouch:b∈closure (multiPiece hd c Q R n x)):
    multiPiece hd c Q R n x⊆multiStar hd c Q R n b:=by
  let P:=multiPiece hd c Q R n x
  obtain ⟨hbV,hVopen,_,_,_⟩:=multiStar_props hd hQ hc hb hR n
  obtain ⟨z,hzV,hzP⟩:=mem_closure_iff.1 hTouch _ hVopen hbV
  have hSub:P⊆multiStarRegion hd c Q R n b:=by
    intro w hw
    have h:=connectedComponentIn_subset _ _ hw
    exact ⟨h.1,fun ⟨u,hu,he⟩=>h.2 ⟨u,hu.1,he⟩⟩
  rw [multiStar,connectedComponentIn_eq hzV]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzP hSub

/-- Conversely a point of a filled puzzle piece inside a star has
that star's marked landing vertex in the closure of its piece. -/
theorem multiStar_incident_piece_closure {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b x u:ℂ}(hc:c∈RepellingInfinite d)
    (hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b)
    {R:ℝ}(hR:0<R)(n:ℕ)(hx:x∈filledJuliaSet d c)(hxReg:x∈multiRegion hd c Q R n)
    (hxStar:x∈multiStar hd c Q R n b):b∈closure (multiPiece hd c Q R n x):=by
  let P:=multiPiece hd c Q R n x
  let S:=multiStar hd c Q R n b
  have hB:=dividing_periodic_mark hd hQ hc.1 hu.1 hb
  have hS:=multiStar_props hd hQ hc hB hR n
  have hF:=dividing_forward hd hQ hc
  have hA0:u∈pulledPhases d 0 (dividingPhases d hd c Q):=⟨hb.1,by simpa using hu⟩
  have hAn:=pulledPhases_mono_depth d hF (Nat.zero_le n) hA0
  have hbOff:b∉multiRegion hd c Q R n:=by
    intro h
    exact h.2 ⟨u,hAn,Or.inr hb.2⟩
  have hPS:P⊆S:=by
    have hSub:P⊆multiStarRegion hd c Q R n b:=by
      intro w hw
      have h:=connectedComponentIn_subset _ _ hw
      exact ⟨h.1,fun ⟨v,hv,hL⟩=>h.2 ⟨v,hv.1,hL⟩⟩
    change P⊆connectedComponentIn (multiStarRegion hd c Q R n b) b
    rw [connectedComponentIn_eq hxStar]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxReg) hSub
  have hO:IsOpen P:=(multiRegion_open_bounded hd hQ hc.1 R n).1.connectedComponentIn
  have hMeet:(frontier P∩S).Nonempty:=by
    by_contra! h
    have hCl:closure P∩S⊆P:=by
      intro z hz
      by_contra hn
      have hzMeet:z∈frontier P∩S:=by
        refine ⟨?_,hz.2⟩
        rw [hO.frontier_eq]
        exact ⟨hz.1,hn⟩
      rw [h] at hzMeet
      exact hzMeet
    have hAll:S⊆P:=hS.2.2.1.subset_of_closure_inter_subset hO
      ⟨x,hxStar,mem_connectedComponentIn hxReg⟩ hCl
    exact hbOff (connectedComponentIn_subset _ _ (hAll hS.1))
  obtain ⟨w,hwP,hwS⟩:=hMeet
  have hwCut:w∉multiRegion hd c Q R n:=
    TauCeti.frontier_connectedComponentIn_subset_compl (multiRegion_open_bounded hd hQ hc.1 R n).1 x hwP
  have hwStar:=connectedComponentIn_subset _ _ hwS
  have hwR:w∈completeRaySet hd c (pulledPhases d n (dividingPhases d hd c Q)):=by
    by_contra h
    exact hwCut ⟨hwStar.1,h⟩
  obtain ⟨v,hv,hL⟩:=hwR
  have hvΘ:v∈actualLandedPhases d hd c b:=by
    by_contra! h
    exact hwStar.2 ⟨v,⟨hv,h⟩,hL⟩
  rcases hL with ⟨t,ht,he⟩|hL
  · exact actual_puzzle_component_closure_ray_landing hd hc.1 (A:=pulledPhases d n (dividingPhases d hd c Q)) (fun _ hu=>hu.1)
      (by positivity:0<R/(d:ℝ)^n) hx hv.1 hvΘ.2 ht (he.symm ▸ frontier_subset_closure hwP)
  · exact (tendsto_nhds_unique hL hvΘ.2) ▸ frontier_subset_closure hwP

end GeneralMultibrot.ActualMultiStarGeometry
