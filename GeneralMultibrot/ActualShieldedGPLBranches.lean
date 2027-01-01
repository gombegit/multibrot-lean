/-
Genuine generalized polynomial-like first-return branch system at
every shielded critical finite puzzle piece: actual Jordan disks,
strict compact containment, pairwise disjoint closures, proper
degree one/d returns and exact time uniqueness.
-/
module
public import GeneralMultibrot.ActualOldestUnspoiledChild
public import GeneralMultibrot.ActualCompletedBoundaryLifts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualNiceFirstReturnBranches
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualShieldedGPLBranches
set_option maxHeartbeats 4000000

/-- True critical orbit never lies on any finite critical puzzle
component frontier. -/
theorem actual_critical_orbit_avoids_central_frontier {d j m:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1) {R:ℝ} (hR:0 < R):
    criticalOrbit d c j∉frontier (centralPiece hd c b R m):=by
  let A:=actualLandedPhases d hd c b
  let B:=puzzleRegion hd c (pulledPhases d m A) (R/(d:ℝ)^m)
  let V:=connectedComponentIn B 0
  have hFin:=actual_fixed_full_portrait_finite hd hc hb
  have hLand(u:ℂ)(hu:u∈pulledPhases d m A):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen B:=(actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
    (fun _ hu=>hu.1) hLand (R/(d:ℝ)^m)).1
  have hz:criticalOrbit d c j∈B:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR j m
  have hCl:closure V⊆V∪Bᶜ:=by simpa only [V,compl_compl] using CutTopology.closure_comp hBo.isClosed_compl (0:ℂ)
  intro h
  change criticalOrbit d c j∈frontier V at h
  rw [hBo.connectedComponentIn.frontier_eq] at h
  exact h.2 ((hCl h.1).resolve_right (fun e=>e hz))

/-- Actual shielded nice first-return branch for any returning point,
not just the central one. Every source is an actual full Jordan cell
and carries a new complete cut avoidance property. -/
theorem actual_shielded_first_return_branch {d n r:ℕ} (hd:2≤d) (hr:0 < r)
    {c b a:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R)
    (hAvoid:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (ha:a∈centralPiece hd c b R (n+1))
    (hRet:(criticalIter d c)^[r] a∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] a∉centralPiece hd c b R (n+1)):
    let V:=centralPiece hd c b R (n+1)
    let U:=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) a
    TauCeti.IsJordanDomain V∧TauCeti.IsJordanDomain U∧closure U⊆V∧
      Disjoint (closure U) (completeRaySet hd c (pulledPhases d (n+r) (actualLandedPhases d hd c b)))∧
      U=connectedComponentIn (puzzleRegion hd c (pulledPhases d (n+1+r) (actualLandedPhases d hd c b)) (R/(d:ℝ)^(n+1+r))) a∧
      ((criticalIter d c)^[r] '' U=V)∧
      (∀z∈U,∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] z∉closure V)∧
      (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩((criticalIter d c)^[r]) ⁻¹' D))∧
      (0∉U→BijOn ((criticalIter d c)^[r]) U V)∧
      (0∈U→∀w∈V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[r] z=w}=d):=by
  let Θ:=actualLandedPhases d hd c b
  let B:=puzzleRegion hd c (pulledPhases d (n+1) Θ) (R/(d:ℝ)^(n+1))
  let V:=connectedComponentIn B 0
  let F:=(criticalIter d c)^[r]
  let U:=connectedComponentIn (F ⁻¹' V) a
  have hForward:MapsTo (fun u:ℂ=>u^d) Θ Θ:=by
    intro u hu
    have e:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at e
    exact ⟨by simp [norm_pow,hu.1],e⟩
  have hFin:=actual_fixed_full_portrait_finite hd hc hb
  have hBL(u:ℂ)(hu:u∈pulledPhases d (n+1) Θ):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen B:=(actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
    (fun _ hu=>hu.1) hBL (R/(d:ℝ)^(n+1))).1
  have h0B:(0:ℂ)∈B:=by simpa only [criticalOrbit_zero] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (n+1)
  have h0V:0∈V:=mem_connectedComponentIn h0B
  have hVJ:TauCeti.IsJordanDomain V:=actual_puzzle_components_jordan hd hc hb hDiv (by positivity) h0B
  have hVF:IsPreconnected Vᶜ:=actual_puzzle_component_full hd hc.1 (pulledPhases_finite hd hFin)
    (fun _ hu=>hu.1) hBL (by positivity:0 < R/(d:ℝ)^(n+1)) 0
  have hNice:=actual_fixed_central_piece_nice hd hc hb (n:=n+1) hR
  obtain ⟨hNest,hUo,hUc,hUf,hUb,hIm,hProper,hInj⟩:=
    actual_nice_first_return_noncentral hd hr c hVJ.isOpen hVJ.isConnected.isPreconnected hVJ.isBounded hVF h0V hNice ha hRet hFirst
  have hInter:∀i:ℕ,0 < i→i < r→((criticalIter d c)^[i]) '' U⊆(closure V)ᶜ:=
    (actual_nice_first_return_component hd hr c hVJ.isOpen hVJ.isBounded hNice ha hRet hFirst).2
  have hUDepth:U=connectedComponentIn (puzzleRegion hd c (pulledPhases d (n+1+r) Θ) (R/(d:ℝ)^(n+1+r))) a:=by
    have hVeq:V=connectedComponentIn B (F a):=connectedComponentIn_eq hRet
    change connectedComponentIn (F ⁻¹' V) a=_
    rw [hVeq]
    exact actual_depth_component_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R (n+1) r
      (z:=a) (connectedComponentIn_subset _ _ hRet)
  have haU:a∈U:=mem_connectedComponentIn hRet
  have haReg:a∈puzzleRegion hd c (pulledPhases d (n+1+r) Θ) (R/(d:ℝ)^(n+1+r)):=
    connectedComponentIn_subset _ _ (hUDepth ▸ haU)
  have hUJ:TauCeti.IsJordanDomain U:=hUDepth.symm ▸ actual_puzzle_components_jordan hd hc hb hDiv (by positivity) haReg
  have hUAvoid:Disjoint (closure U) (completeRaySet hd c (pulledPhases d (n+r) Θ)):=
    actual_pullback_closure_avoids_old_cut hd hc.1 Θ n r hAvoid a
  have hCutSub:completeRaySet hd c (pulledPhases d (n+1) Θ)⊆completeRaySet hd c (pulledPhases d (n+r) Θ):=by
    rintro z ⟨u,hu,hz⟩
    exact ⟨u,pulledPhases_mono_depth d hForward (by omega:n+1≤n+r) hu,hz⟩
  have hCap:R/(d:ℝ)^(n+1+r)<R/(d:ℝ)^(n+1):=by
    exact div_lt_div_of_pos_left hR (by positivity) (pow_lt_pow_right₀ (by exact_mod_cast (show 1 < d by omega)) (by omega))
  have hBelow:closure U⊆{z:ℂ|greenPotential d c z≤R/(d:ℝ)^(n+1+r)}:=by
    apply closure_minimal
    · intro z hz
      rw [hUDepth] at hz
      exact (show greenPotential d c z < R/(d:ℝ)^(n+1+r) from (connectedComponentIn_subset _ _ hz).1).le
    · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hStrict:closure U⊆V:=by
    intro z hz
    have hCl:z∈closure V:=closure_mono hNest hz
    have hComp:closure V⊆V∪Bᶜ:=by simpa only [V,compl_compl] using CutTopology.closure_comp hBo.isClosed_compl (0:ℂ)
    rcases hComp hCl with h|h
    · exact h
    · exfalso
      have hG:greenPotential d c z < R/(d:ℝ)^(n+1):=(hBelow hz).trans_lt hCap
      have hRay:z∈completeRaySet hd c (pulledPhases d (n+1) Θ):=by
        by_contra h'
        exact h ⟨hG,h'⟩
      exact disjoint_left.1 hUAvoid hz (hCutSub hRay)
  refine ⟨hVJ,hUJ,hStrict,hUAvoid,hUDepth,hIm,fun z hz i hi hir=>hInter i hi hir ⟨z,hz,rfl⟩,hProper,hInj,?_⟩
  intro h0U
  have hEq:U=connectedComponentIn (F ⁻¹' V) 0:=connectedComponentIn_eq h0U
  have h0R:F 0∈V:=(connectedComponentIn_subset _ _ : U⊆F ⁻¹' V) h0U
  have hFirst0(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d c i∉V:=by
    have e:=hInter i hi hir (mem_image_of_mem _ h0U)
    exact fun h=>e (subset_closure h)
  have hDegree:∀w∈V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈connectedComponentIn (F ⁻¹' V) 0∧F z=w}=d:=
    (actual_nice_central_first_return hd hr c hVJ.isOpen hVJ.isConnected.isPreconnected hVJ.isBounded hVF
      h0V hNice h0R hFirst0).2.2.2.2
  change ∀w∈V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈U∧F z=w}=d
  rw [hEq]
  exact hDegree

/-- Equal-time regular inverse target components have disjoint
closures unless they are the very same component. -/
theorem regular_jordan_preimage_closures_disjoint {d r:ℕ} (hd:2≤d) (c:ℂ)
    {V:Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (hReg:∀z,(criticalIter d c)^[r] z∈frontier V→deriv ((criticalIter d c)^[r]) z≠0)
    {a b:ℂ} (ha:(criticalIter d c)^[r] a∈V) (hb:(criticalIter d c)^[r] b∈V)
    (hne:connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) a≠
      connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) b):
    Disjoint (closure (connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) a))
      (closure (connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) b)):=by
  let F:=(criticalIter d c)^[r]
  let U:=connectedComponentIn (F ⁻¹' V) a
  let W:=connectedComponentIn (F ⁻¹' V) b
  let C:=closure U
  let D:=closure W
  have hSub:D⊆F ⁻¹' closure V:=(show MapsTo F W V from connectedComponentIn_subset _ _).closure (return_continuous d c r)
  apply disjoint_left.2
  intro z hzC hzD
  have hCap:=closed_inverse_connected_capture hd c hV.isOpen (jordan_traceConnected hV) hReg
    (isPreconnected_connectedComponentIn.closure : IsPreconnected D) hSub (show (D∩C).Nonempty from ⟨z,hzD,hzC⟩)
  have hbC:b∈C:=hCap (subset_closure (mem_connectedComponentIn hb))
  have hComp:closure U⊆U∪(F ⁻¹' V)ᶜ:=by
    simpa only [U,compl_compl] using (CutTopology.closure_comp (hV.isOpen.preimage (return_continuous d c r)).isClosed_compl a)
  exact hne (connectedComponentIn_eq ((hComp hbC).resolve_right (fun e=>e hb)))



/-- Different return times yield disjoint actual closed branches, by
genuine complete cut/cap avoidance; equal times use regular Jordan
inverse boundary separation. -/
theorem actual_shielded_first_return_closures_disjoint {d n r s:ℕ} (hd:2≤d) (hr:0 < r) (hs:0 < s)
    {c b a a':ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R)
    (hAvoid:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (ha:a∈centralPiece hd c b R (n+1)) (ha':a'∈centralPiece hd c b R (n+1))
    (hRet:(criticalIter d c)^[r] a∈centralPiece hd c b R (n+1))
    (hRet':(criticalIter d c)^[s] a'∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] a∉centralPiece hd c b R (n+1))
    (hFirst':∀i:ℕ,0 < i→i < s→(criticalIter d c)^[i] a'∉centralPiece hd c b R (n+1))
    (hne:connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' centralPiece hd c b R (n+1)) a≠
      connectedComponentIn (((criticalIter d c)^[s]) ⁻¹' centralPiece hd c b R (n+1)) a'):
    Disjoint (closure (connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' centralPiece hd c b R (n+1)) a))
      (closure (connectedComponentIn (((criticalIter d c)^[s]) ⁻¹' centralPiece hd c b R (n+1)) a')):=by
  let V:=centralPiece hd c b R (n+1)
  let f:=criticalIter d c
  let Θ:=actualLandedPhases d hd c b
  have hFwd:MapsTo (fun u:ℂ=>u^d) Θ Θ:=by
    intro u hu
    have e:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at e
    exact ⟨by simp [norm_pow,hu.1],e⟩
  have main(p q:ℕ)(hp:0 < p)(hq:0 < q)(hpq:p < q)
      (x y:ℂ)(hx:x∈V)(hy:y∈V)(hxR:f^[p] x∈V)(hyR:f^[q] y∈V)
      (hxF:∀i:ℕ,0 < i→i < p→f^[i] x∉V)(hyF:∀i:ℕ,0 < i→i < q→f^[i] y∉V):
      Disjoint (closure (connectedComponentIn (f^[p] ⁻¹' V) x)) (closure (connectedComponentIn (f^[q] ⁻¹' V) y)):=by
    let U:=connectedComponentIn (f^[p] ⁻¹' V) x
    let W:=connectedComponentIn (f^[q] ⁻¹' V) y
    obtain ⟨hVJ,hUJ,hCU,hAU,hUEq,hImU,hIntU,_,_,_⟩:=
      actual_shielded_first_return_branch hd hp hc hb hDiv hR hAvoid hx hxR hxF
    obtain ⟨_,hWJ,hCW,hAW,hWEq,hImW,hIntW,_,_,_⟩:=
      actual_shielded_first_return_branch hd hq hc hb hDiv hR hAvoid hy hyR hyF
    have hDis:Disjoint U W:=by
      apply disjoint_left.2
      intro z hzU hzW
      have hIn:f^[p] z∈V:=(connectedComponentIn_subset _ _ : U⊆f^[p] ⁻¹' V) hzU
      exact hIntW z hzW p hp hpq (subset_closure hIn)
    have hNo:Disjoint U (closure W):=by
      apply disjoint_left.2
      intro z hzU hzW
      obtain ⟨w,hwU,hwW⟩:=mem_closure_iff.1 hzW U hUJ.isOpen hzU
      exact disjoint_left.1 hDis hwU hwW
    have hCap:R/(d:ℝ)^(n+1+q)<R/(d:ℝ)^(n+1+p):=
      div_lt_div_of_pos_left hR (by positivity) (pow_lt_pow_right₀ (by exact_mod_cast (show 1 < d by omega)) (by omega))
    have hBelow:closure W⊆{z:ℂ|greenPotential d c z≤R/(d:ℝ)^(n+1+q)}:=by
      apply closure_minimal
      · intro z hz
        change z∈connectedComponentIn (f^[q] ⁻¹' V) y at hz
        rw [hWEq] at hz
        exact (show greenPotential d c z < R/(d:ℝ)^(n+1+q) from (connectedComponentIn_subset _ _ hz).1).le
      · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
    let B:=puzzleRegion hd c (pulledPhases d (n+1+p) Θ) (R/(d:ℝ)^(n+1+p))
    have hFin:=actual_fixed_full_portrait_finite hd hc hb
    have hLand(u:ℂ)(hu:u∈pulledPhases d (n+1+p) Θ):∃z:ℂ,Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 z):=
      pulled_initial_portrait_lands hd hc.1 hu
    have hBo:IsOpen B:=(actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
      (fun u hu=>hu.1) hLand _).1
    have hCutSub:completeRaySet hd c (pulledPhases d (n+1+p) Θ)⊆completeRaySet hd c (pulledPhases d (n+q) Θ):=by
      rintro z ⟨u,hu,hz⟩
      exact ⟨u,pulledPhases_mono_depth d hFwd (by omega) hu,hz⟩
    have hWinside:closure W⊆B:=fun z hz=>⟨(hBelow hz).trans_lt hCap,fun h=>disjoint_left.1 hAW hz (hCutSub h)⟩
    have hCl:closure U⊆U∪Bᶜ:=by
      change closure (connectedComponentIn (f^[p] ⁻¹' V) x)⊆connectedComponentIn (f^[p] ⁻¹' V) x∪Bᶜ
      rw [hUEq]
      simpa only [compl_compl] using CutTopology.closure_comp hBo.isClosed_compl x
    apply disjoint_left.2
    intro z hzU hzW
    exact disjoint_left.1 hNo ((hCl hzU).resolve_right (fun e=>e (hWinside hzW))) hzW
  rcases lt_trichotomy r s with h|h|h
  · exact main r s hr hs h a a' ha ha' hRet hRet' hFirst hFirst'
  · subst s
    have h0B:(0:ℂ)∈puzzleRegion hd c (pulledPhases d (n+1) Θ) (R/(d:ℝ)^(n+1)):=by
      simpa only [criticalOrbit_zero] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (n+1)
    have hVJ:TauCeti.IsJordanDomain V:=actual_puzzle_components_jordan hd hc hb hDiv (by positivity) h0B
    have hReg:=boundary_regular_of_postcritical_avoidance hd c (n:=r) (V:=V)
      (fun i _ _=>actual_critical_orbit_avoids_central_frontier hd hc hb hR)
    exact regular_jordan_preimage_closures_disjoint hd c hVJ hReg hRet hRet' hne
  · exact (main s r hs hr h a' a ha' ha hRet' hRet hFirst' hFirst).symm

end GeneralMultibrot.ActualShieldedGPLBranches
