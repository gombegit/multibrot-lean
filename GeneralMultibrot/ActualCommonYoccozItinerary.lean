/-
Genuine all-depth Yoccoz puzzle critical-itinerary equality for
finite-cut indistinguishable repelling infinite-orbit parameters.
The initial complete dividing portraits are constructed internally;
all deeper marked phase families are exact polynomial preimages.
This theorem does not itself invoke combinatorial rigidity or MLC.
-/
module
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence
public import GeneralMultibrot.ActualPuzzleHeightIndependence
public import GeneralMultibrot.ActualCriticalPairPuzzleItinerary

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCommonInitialPortrait
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.RayPullbackLanding
namespace GeneralMultibrot.ActualCommonYoccozItinerary
set_option maxHeartbeats 3500000

/-- Exact equality of the set-indexed physical puzzle region with the
finite ray-indexed slit region, when all marked actual rays land. -/
theorem puzzleRegion_eq_slit_range {d k:ℕ} (hd:2≤d) {c:ℂ} (u:Fin k→ℂ)
    (hL:∀i,∃x:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 x)) (R:ℝ):
    puzzleRegion hd c (range u) R=slitRegion hd c u R:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hLand(i:Fin k):Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (landingPoint χ c (u i))):=
    landingPoint_spec (Classical.choose_spec (hL i))
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,?_,?_⟩
    · intro i he
      exact hz.2 ⟨u i,mem_range_self i,Or.inr (he.symm ▸ hLand i)⟩
    · intro i t ht he
      exact hz.2 ⟨u i,mem_range_self i,Or.inl ⟨t,ht,he.symm⟩⟩
  · intro hz
    refine ⟨hz.1,?_⟩
    rintro ⟨s,⟨i,rfl⟩,⟨t,ht,he⟩|hland⟩
    · exact hz.2.2 i t ht he.symm
    · exact hz.2.1 i (tendsto_nhds_unique hland (hLand i))

/-- For every positive height, membership of critical orbit points in
finite physical slit components coincides with that of the canonical
height-one graph. The real height may vary by depth and parameter. -/
theorem actual_critical_piece_region_eq_canonical {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (hc:c∈RepellingInfinite d) {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n)
    (hL:∀i,∃x:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 x))
    {R:ℝ} (hR:0<R) (i j:ℕ):
    criticalOrbit d c j∈connectedComponentIn (puzzleRegion hd c (range u) R) (criticalOrbit d c i)↔
    criticalOrbit d c j∈connectedComponentIn (canonicalGraph (fun p=>globalChi d hd p.1 p.2) u c)ᶜ (criticalOrbit d c i):=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hLand(i:Fin k):landingPoint χ c (u i)∈filledJuliaSet d c:=by
    have h:=landing_mem_boundary hd (globalChart d hd) hc.1 (hu i).1 (landingPoint_spec (Classical.choose_spec (hL i)))
    have he:=frontier_subset_closure h
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at he
  have hiK:=criticalOrbit_in_filled_of_connected hd hc.1 i
  have hjK:=criticalOrbit_in_filled_of_connected hd hc.1 j
  have hiOff:=actual_criticalOrbit_off_canonicalGraph hd hn hc hu i
  have hiS:criticalOrbit d c i∈slitRegion hd c u 1:=by
    rw [slit_eq_underLevel_compl_graph hd hc.1 (fun i=>(hu i).1) one_pos,heightGraph_one]
    refine ⟨?_,hiOff⟩
    change greenPotential d c (criticalOrbit d c i)<1
    rw [greenPotential_zero_of_mem_filled hd hiK];norm_num
  have he:=actual_height_graph_component_eq_slit hd hc.1 (fun i=>(hu i).1) one_pos hiS
  rw [heightGraph_one] at he
  rw [puzzleRegion_eq_slit_range hd u hL,he]
  exact actual_slit_component_equivalent_at_any_height hd hc.1 (fun i=>(hu i).1) hLand hiK hjK hR one_pos

/-- Common phase family at depth n, with all its actual ray landings
established by genuine polynomial inverse ray continuation. -/
theorem pulled_initial_portrait_lands {d n:ℕ} (hd:2≤d) {c x u:ℂ} (hc:c∈multibrotSet d)
    (hu:u∈pulledPhases d n (actualLandedPhases d hd c x)):
    ∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 w):=by
  obtain ⟨w,_,_,hW⟩:=ray_landing_pullback_iterate hd (globalChart d hd) hc hu.1 n hu.2.2
  exact ⟨w,hW⟩

/-- Every depth and every pair of true critical-orbit points have
identical genuine puzzle-component incidence in two actual polynomials
with the same complete dividing portrait and finite-cut equivalence. -/
theorem actual_all_depth_critical_itinerary_from_common_portrait {d q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hP:actualLandedPhases d hd a x=actualLandedPhases d hd b y)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    {R S:ℝ} (hR:0<R) (hS:0<S) (n i j:ℕ):
    criticalOrbit d a j∈connectedComponentIn
      (puzzleRegion hd a (pulledPhases d n (actualLandedPhases d hd a x)) (R/(d:ℝ)^n)) (criticalOrbit d a i)↔
    criticalOrbit d b j∈connectedComponentIn
      (puzzleRegion hd b (pulledPhases d n (actualLandedPhases d hd b y)) (S/(d:ℝ)^n)) (criticalOrbit d b i):=by
  classical
  let A:=pulledPhases d n (actualLandedPhases d hd a x)
  have hAb:A=pulledPhases d n (actualLandedPhases d hd b y):=by rw [←hP]
  have hF:A.Finite:=pulledPhases_finite hd ((eventualPhaseSet_finite hd hq).subset hQ)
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
  have hI:Injective u:=Subtype.val_injective.comp e.symm.injective
  have hU(i:Fin k):u i∈eventualPhaseSet d n q:=pulledPhases_eventual hQ (e.symm i).2
  have hLa(i:Fin k):∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (u i)) (𝓝[>] 0) (𝓝 w):=
    pulled_initial_portrait_lands hd ha.1 (e.symm i).2
  have hLb(i:Fin k):∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (u i)) (𝓝[>] 0) (𝓝 w):=
    by
      apply pulled_initial_portrait_lands (x:=y) (n:=n) hd hb.1
      rw [←hAb]
      exact (e.symm i).2
  change criticalOrbit d a j∈connectedComponentIn (puzzleRegion hd a A (R/(d:ℝ)^n)) (criticalOrbit d a i)↔
    criticalOrbit d b j∈connectedComponentIn (puzzleRegion hd b (pulledPhases d n (actualLandedPhases d hd b y)) (S/(d:ℝ)^n)) (criticalOrbit d b i)
  rw [←hAb,←hRange]
  exact (actual_critical_piece_region_eq_canonical hd hq ha hU hLa (by positivity) i j).trans
    ((actual_critical_pairs_same_component_of_indistinguishable hd hq hU hI ha hb hCut i j).trans
      (actual_critical_piece_region_eq_canonical hd hq hb hU hLb (by positivity) i j).symm)

/-- Genuine actual common complete initial portrait plus full-depth
critical-itinerary equality, entirely derived from the hypothetical
finite-cut-indistinguishable repelling infinite-orbit parameters. -/
theorem actual_common_yoccoz_critical_itinerary {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b):
    ∃ x y:ℂ,∃q:ℕ,2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      (∃ u∈actualLandedPhases d hd a x,u^d≠u∧u^(d^q)=u∧(∀j:ℕ,0<j→u^(d^j)=u→q≤j))∧
      actualLandedPhases d hd a x=actualLandedPhases d hd b y∧
      actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q∧
      (∀ R S:ℝ,0<R→0<S→∀ n i j:ℕ,
        criticalOrbit d a j∈connectedComponentIn
          (puzzleRegion hd a (pulledPhases d n (actualLandedPhases d hd a x)) (R/(d:ℝ)^n)) (criticalOrbit d a i)↔
        criticalOrbit d b j∈connectedComponentIn
          (puzzleRegion hd b (pulledPhases d n (actualLandedPhases d hd b y)) (S/(d:ℝ)^n)) (criticalOrbit d b i)):=by
  obtain ⟨x,y,q,hq,hx,hy,_,_,u,hu,huN,huP,huM,hP,hQ⟩:=actual_common_dividing_fixed_portrait hd ha hb hCut
  exact ⟨x,y,q,hq,hx,hy,⟨u,hu,huN,huP,huM⟩,hP,hQ,fun R S hR hS n i j=>
    actual_all_depth_critical_itinerary_from_common_portrait hd (by omega) ha hb hCut hP hQ hR hS n i j⟩

end GeneralMultibrot.ActualCommonYoccozItinerary
