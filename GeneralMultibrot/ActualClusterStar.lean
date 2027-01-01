/- Cluster stars retain every base periodic ray, not just those
landing at one marked point. Local incidence proves critical-value
exclusion; the finite marked-vertex partition stabilizes under depth
and commutes with the actual polynomial. -/
module
public import GeneralMultibrot.ActualMultiStarEscape
public import GeneralMultibrot.ActualFixedStarInverse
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
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualMultiStarSectorIncidence GeneralMultibrot.ActualFixedStarInverse
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualClusterStar
set_option maxHeartbeats 2500000

def markedVertices (d:ℕ)(hd:2≤d)(c:ℂ)(Q:ℕ):Set ℂ:=
  {b | ∃u∈dividingPhases d hd c Q,u∈actualLandedPhases d hd c b}

def clusterRegion {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ):Set ℂ:=
  puzzleRegion hd c (pulledPhases d n (dividingPhases d hd c Q)\dividingPhases d hd c Q) (R/(d:ℝ)^n)

def clusterStar {d:ℕ}(hd:2≤d)(c:ℂ)(Q:ℕ)(R:ℝ)(n:ℕ)(b:ℂ):Set ℂ:=
  connectedComponentIn (clusterRegion hd c Q R n) b

theorem vertices_finite {d Q:ℕ}(hd:2≤d)(hQ:0<Q)(c:ℂ):(markedVertices d hd c Q).Finite:=by
  apply ((dividing_finite hd hQ c).image (fun u=>landingPoint (fun p=>globalChi d hd p.1 p.2) c u)).subset
  rintro b ⟨u,hu,hb⟩
  exact ⟨u,hu,landingPoint_eq hb.2⟩

theorem vertex_periodic {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈multibrotSet d)
    (hb:b∈markedVertices d hd c Q):PeriodicPointOfPeriod d c b Q:=by
  obtain ⟨u,hu,hb⟩:=hb
  exact dividing_periodic_mark hd hQ hc hu.1 hb

theorem vertex_full {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q):actualLandedPhases d hd c b⊆dividingPhases d hd c Q:=by
  obtain ⟨u,hu,hb⟩:=hb
  exact (dividing_is_full hd hQ hc hu hb).1

theorem vertices_forward {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d):
    MapsTo (criticalIter d c) (markedVertices d hd c Q) (markedVertices d hd c Q):=by
  rintro b ⟨u,hu,hb⟩
  refine ⟨u^d,dividing_forward hd hQ hc hu,⟨by rw [norm_pow,hb.1,one_pow],?_⟩⟩
  simpa only [pow_one,orbitPoint,iterate_one] using image_ray_lands hd (globalChart d hd) hc.1 hb.1 1 hb.2

theorem vertex_mem_clusterRegion {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ):b∈clusterRegion hd c Q R n:=by
  have hB:=periodicPoint_bounded_orbit (vertex_periodic hd hQ hc.1 hb)
  refine ⟨by change greenPotential d c b<R/(d:ℝ)^n;rw [greenPotential_zero_of_mem_filled hd hB];positivity,?_⟩
  rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
  · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 hu.1.1 ht (he.symm ▸ hB)
  · exact hu.2 (vertex_full hd hQ hc hb ⟨hu.1.1,hLand⟩)

theorem clusterRegion_open_bounded {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈multibrotSet d)
    (R:ℝ)(n:ℕ):IsOpen (clusterRegion hd c Q R n)∧Bornology.IsBounded (clusterRegion hd c Q R n):=
  actual_puzzle_region_open_bounded hd hc ((pulledPhases_finite hd (dividing_finite hd hQ c)).subset sdiff_subset)
    (fun _ u=>u.1.1) (fun _ u=>pulled_dividing_lands hd hc n u.1) _

theorem clusterStar_props {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ):
    b∈clusterStar hd c Q R n b∧IsOpen (clusterStar hd c Q R n b)∧
      IsPreconnected (clusterStar hd c Q R n b)∧Bornology.IsBounded (clusterStar hd c Q R n b)∧
      IsPreconnected (clusterStar hd c Q R n b)ᶜ:=by
  have hP:=clusterRegion_open_bounded hd hQ hc.1 R n
  exact ⟨mem_connectedComponentIn (vertex_mem_clusterRegion hd hQ hc hb hR n),hP.1.connectedComponentIn,
    isPreconnected_connectedComponentIn,hP.2.subset (connectedComponentIn_subset _ _),
    actual_puzzle_component_full hd hc.1 ((pulledPhases_finite hd (dividing_finite hd hQ c)).subset sdiff_subset)
      (fun _ hu=>hu.1.1) (fun _ hu=>pulled_dividing_lands hd hc.1 n hu.1) (by positivity:0<R/(d:ℝ)^n) b⟩

theorem clusterStar_antitone {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R):Antitone (fun n:ℕ=>clusterStar hd c Q R n b):=by
  intro n m hnm
  apply connectedComponentIn_mono
  intro z hz
  refine ⟨?_,?_⟩
  · have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact hz.1.trans_le (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ hdR hnm))
  · rintro ⟨u,hu,hL⟩
    exact hz.2 ⟨u,⟨pulledPhases_mono_depth d (dividing_forward hd hQ hc) hnm hu.1,hu.2⟩,hL⟩

theorem multiStar_subset_clusterStar {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q)(R:ℝ)(n:ℕ):multiStar hd c Q R n b⊆clusterStar hd c Q R n b:=by
  apply connectedComponentIn_mono
  intro z hz
  refine ⟨hz.1,?_⟩
  rintro ⟨u,hu,hL⟩
  exact hz.2 ⟨u,⟨hu.1,fun h=>hu.2 (vertex_full hd hQ hc hb h)⟩,hL⟩

theorem clusterStar_forward {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ):
    MapsTo (criticalIter d c) (clusterStar hd c Q R (n+1) b) (clusterStar hd c Q R n (criticalIter d c b)):=by
  let A:=dividingPhases d hd c Q
  let F:=criticalIter d c
  have hForward:=dividing_forward hd hQ hc
  have hB:b∈clusterStar hd c Q R (n+1) b:=(clusterStar_props hd hQ hc hb hR (n+1)).1
  have hSub:F '' clusterStar hd c Q R (n+1) b⊆clusterRegion hd c Q R n:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzR:=connectedComponentIn_subset _ _ hz
    refine ⟨?_,?_⟩
    · change greenPotential d c (F z)<R/(d:ℝ)^n
      have h0:greenPotential d c z<R/(d:ℝ)^(n+1):=hzR.1
      rw [greenPotential_step d hd,pow_succ] at * <;> try assumption
      have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
      have he:(d:ℝ)*(R/((d:ℝ)^n*(d:ℝ)))=R/(d:ℝ)^n:=by field_simp
      exact (mul_lt_mul_of_pos_left h0 hD).trans_eq he
    · intro hCut
      have hPre:z∈(criticalIter d c)^[1] ⁻¹' completeRaySet hd c (pulledPhases d n A\A):=by simpa only [mem_preimage,iterate_one] using hCut
      rw [completeRaySet_preimage_exact hd hc.1 (A:=pulledPhases d n A\A) (fun _ hu=>hu.1.1) 1] at hPre
      obtain ⟨u,hu,he⟩:=hPre
      have hPow:u^d∈pulledPhases d n A\A:=by simpa only [pow_one] using hu.2
      have hu':u∈pulledPhases d (n+1) A\A:=by
        refine ⟨⟨hu.1,?_⟩,fun h=>hPow.2 (hForward h)⟩
        have h:=hPow.1.2
        simpa only [pow_succ,pow_mul,Nat.mul_comm] using h
      exact hzR.2 ⟨u,hu',he⟩
  have hC:IsPreconnected (F '' clusterStar hd c Q R (n+1) b):=
    isPreconnected_connectedComponentIn.image _ (show Continuous F from by simpa only [F,iterate_one] using return_continuous d c 1).continuousOn
  exact fun z hz=>hC.subset_connectedComponentIn (mem_image_of_mem F hB) hSub (mem_image_of_mem _ hz)

theorem clusterStar_value_escape {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0):
    c∉clusterStar hd c Q R (N+Q) b:=by
  intro hC
  let n:=N+Q
  let P:=multiPiece hd c Q R n c
  let S:=clusterStar hd c Q R n b
  have hS:=clusterStar_props hd hQ hc hb hR n
  have hC1:criticalOrbit d c 1=c:=criticalOrbit_one_of_pos (by omega:0<d) c
  have hCReg:=multi_critical_orbit_mem_region hd hQ hc hR n 1
  rw [hC1] at hCReg
  have hbOff:b∉multiRegion hd c Q R n:=by
    obtain ⟨u,hu,huL⟩:=hb
    have huA:u∈pulledPhases d n (dividingPhases d hd c Q):=
      pulledPhases_mono_depth d (dividing_forward hd hQ hc) (Nat.zero_le n)
        ⟨huL.1,by simpa using hu⟩
    intro h
    exact h.2 ⟨u,huA,Or.inr huL.2⟩
  have hO:IsOpen P:=(multiRegion_open_bounded hd hQ hc.1 R n).1.connectedComponentIn
  have hMeet:(frontier P∩S).Nonempty:=by
    by_contra! h
    have hCl:closure P∩S⊆P:=by
      intro z hz
      by_contra hn
      have hzMeet:z∈frontier P∩S:=by refine ⟨?_,hz.2⟩;rw [hO.frontier_eq];exact ⟨hz.1,hn⟩
      rw [h] at hzMeet
      exact hzMeet
    have hAll:S⊆P:=hS.2.2.1.subset_of_closure_inter_subset hO
      ⟨c,hC,mem_connectedComponentIn hCReg⟩ hCl
    exact hbOff (connectedComponentIn_subset _ _ (hAll hS.1))
  obtain ⟨w,hwP,hwS⟩:=hMeet
  have hwCut:w∉multiRegion hd c Q R n:=
    TauCeti.frontier_connectedComponentIn_subset_compl (multiRegion_open_bounded hd hQ hc.1 R n).1 c hwP
  have hwStar:=connectedComponentIn_subset _ _ hwS
  have hwR:w∈completeRaySet hd c (pulledPhases d n (dividingPhases d hd c Q)):=by
    by_contra h;exact hwCut ⟨hwStar.1,h⟩
  obtain ⟨u,hu,hL⟩:=hwR
  have huA:u∈dividingPhases d hd c Q:=by by_contra h;exact hwStar.2 ⟨u,⟨hu,h⟩,hL⟩
  have huA':=huA
  obtain ⟨_,y,hy,_⟩:=huA'
  have hyA:∃v∈dividingPhases d hd c Q,v∈actualLandedPhases d hd c y:=⟨u,huA,hy⟩
  have hyCl:y∈closure P:=by
    rcases hL with ⟨t,ht,he⟩|hL
    · have hCK:=criticalOrbit_in_filled_of_connected hd hc.1 1
      rw [hC1] at hCK
      exact actual_puzzle_component_closure_ray_landing hd hc.1 (A:=pulledPhases d n (dividingPhases d hd c Q)) (fun _ hu=>hu.1)
        (by positivity:0<R/(d:ℝ)^n) hCK hu.1 hy.2 ht (he.symm ▸ frontier_subset_closure hwP)
    · exact (tendsto_nhds_unique hL hy.2) ▸ frontier_subset_closure hwP
  have hcStar:c∈multiStar hd c Q R n y:=multiStar_contains_incident_piece hd hQ hc
    (vertex_periodic hd hQ hc.1 hyA) hR n hyCl (mem_connectedComponentIn hCReg)
  exact actual_critical_value_outside_all_periodic_stars hd hQ hc hR hNo huA hy hcStar

/-- At sufficiently deep levels every relation between the finitely
many marked periodic vertices has stabilized. -/
theorem cluster_vertices_stabilize {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R):
    ∃M:ℕ,∀n≥M,∀b∈markedVertices d hd c Q,∀y∈markedVertices d hd c Q,
      y∈clusterStar hd c Q R n b↔∀k:ℕ,y∈clusterStar hd c Q R k b:=by
  classical
  let W:=markedVertices d hd c Q
  have hFin:=vertices_finite hd hQ c
  have hPair(b y:ℂ):∀ᶠn:ℕ in atTop,
      (y∈clusterStar hd c Q R n b↔∀k:ℕ,y∈clusterStar hd c Q R k b):=by
    by_cases h:∀k:ℕ,y∈clusterStar hd c Q R k b
    · exact Eventually.of_forall (fun n=>⟨fun _=>h,fun _=>h n⟩)
    · push_neg at h
      obtain ⟨k,hk⟩:=h
      filter_upwards [eventually_ge_atTop k] with n hn
      exact ⟨fun hn'=>False.elim (hk (clusterStar_antitone hd hQ hc hR hn hn')),
        fun hAll=>False.elim (hk (hAll k))⟩
  have hAll:∀ᶠ n:ℕ in atTop,∀b∈W,∀y∈W,
      (y∈clusterStar hd c Q R n b↔∀k:ℕ,y∈clusterStar hd c Q R k b):=by
    have hE:= (Finset.eventually_all hFin.toFinset).2 (fun b hb=>
      (Finset.eventually_all hFin.toFinset).2 (fun y hy=>hPair b y))
    exact hE.mono fun n hn b hb y hy=>hn b (hFin.mem_toFinset.2 hb) y (hFin.mem_toFinset.2 hy)
  exact eventually_atTop.1 hAll

end GeneralMultibrot.ActualClusterStar
