/- Use the ACTUAL normalized physical tower to separate precisely
its finite return-time critical marks back in the original plane.
The true physical/model ray dictionary and exact relative pair-cut
partition transfer give the original fine multi-star components
pairwise disjoint. The original Indistinguishable hypothesis then
constructs the QC motion there, rather than invoking any unproved
normalized Indistinguishable premise. -/
module
public import GeneralMultibrot.ActualB13TrueFiniteRelativePuzzleTransfer
public import GeneralMultibrot.ActualB13EventualPhysicalRaySafety
public import GeneralMultibrot.ActualB13SelectedOriginalQCComparison
public import GeneralMultibrot.ActualB13TowerFiniteRayEnvelope
public import GeneralMultibrot.CanonicalActualOldCutPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualMultiStarEscape (multi_critical_orbit_mem_region)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3900000

theorem actual_model_cell_disjoint_from_selected_finite_slits
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{W:ℝ}(S:Tower hd c bound W)(hc:c∈RepellingInfinite d)
    (n:ℕ){A:Set ℂ}(hPhase:oldPhaseUnion hd c (marks d c S.p₀ S.q S.y S.X₀ n)⊆A)
    {R:ℝ}(hR:R≤1)(i:Fin (S.p n)):
    connectedComponentIn (puzzleRegion hd c A R) (criticalOrbit d c (i.val+1))⊆towerTerminalCell S n i:=by
  let X:=marks d c S.p₀ S.q S.y S.X₀ n
  have hOld:oldCuts d hd c X⊆completeRaySet hd c A:=by
    intro z hz
    obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
    obtain ⟨u,hu,huZ⟩:=mem_iUnion₂.1 hzx
    have hU:u∈A:=hPhase (mem_iUnion₂.2 ⟨x,hx,hu⟩)
    rcases huZ with hz|⟨t,ht,he⟩
    · refine ⟨u,hU,Or.inr ?_⟩
      rw[mem_singleton_iff.1 hz]
      exact hu.2
    · exact ⟨u,hU,Or.inl ⟨t,ht,he⟩⟩
  have hRegion:puzzleRegion hd c A R⊆(truncatedCuts d hd c X 1)ᶜ:=by
    intro z hz hBad
    rcases hBad with h|h
    · exact hz.2 (hOld h)
    · exact not_le_of_gt hz.1 (hR.trans h)
  have hOwn:criticalOrbit d c (i.val+1)∈towerTerminalCell S n i:=
    actual_tower_terminal_flower_in_cell S hc n i (actual_tower_prefix_point_mem_own_flower S n i)
  have he:=connectedComponentIn_eq hOwn
  exact (connectedComponentIn_mono _ hRegion).trans he.symm.subset

theorem actual_original_return_times_disjoint_from_model_tower {d N Q:ℕ}{hd:2≤d}{a:ℂ}
    (hn:0<N)(hQ:0<Q)(ha:a∈RepellingInfinite d)
    (T:TrackedReturn d hd a N)(C:ModelChart T)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T C ι)(hX:Nonempty ι)
    {bound:ℕ}{W:ℝ}(S:Tower hd C.a bound W)(n j:ℕ)
    (hModelPhases:oldPhaseUnion hd C.a (marks d C.a S.p₀ S.q S.y S.X₀ n)⊆range M.qa)
    (hPhysicalPhases:range M.phase⊆pulledPhases d j (dividingPhases d hd a Q))
    {R:ℝ}(hR:0<R):
    Pairwise (Disjoint on fun i:Fin (S.p n)=>multiOrbitPiece hd a Q R j (N*(i.val+1))):=by
  let A:=dividingPhases d hd a Q
  let U:=puzzleRegion hd a (pulledPhases d j A) (R/(d:ℝ)^j)
  let z:=fun i:Fin (S.p n)=>criticalOrbit d a (N*(i.val+1))
  have hZ(i:Fin (S.p n)):z i∈littleFill T.L:=by
    change (criticalIter d a)^[N*(i.val+1)] 0∈littleFill T.L
    rw[Function.iterate_mul]
    exact (show MapsTo ((criticalIter d a)^[N]) (littleFill T.L) (littleFill T.L) from
      fun _ hz=>littleFill_return_invariant T.L hz).iterate _ T.h0
  have hCZ(i:Fin (S.p n)):C.J (z i)=criticalOrbit d C.a (i.val+1):=by
    change C.J ((criticalIter d a)^[N*(i.val+1)] 0)=_
    rw[Function.iterate_mul]
    exact actual_chart_critical_orbit T C (i.val+1)
  have hAway(i:Fin (S.p n))(k:ι):z i≠M.za k:=by
    have hMark: M.phase k∈pulledPhases d j A:=hPhysicalPhases (mem_range_self k)
    have hE:M.phase k∈eventualPhaseSet d j Q:=pulledPhases_eventual (A:=dividingPhases d hd a Q) (fun _ h=>h.1) hMark
    have hSafe:=actual_eventual_landed_ray_avoids_full_orbit hd hQ ha (M.unit k) hE.2 (M.zaLand k)
    intro he
    apply hSafe
    rw[←he]
    have hPos:0<N*(i.val+1):=Nat.mul_pos hn (by omega)
    exact ⟨N*(i.val+1)-1,by change (criticalIter d a)^[N*(i.val+1)-1+1] 0=(criticalIter d a)^[N*(i.val+1)] 0;rw[Nat.sub_add_cancel hPos]⟩
  have hSub:U⊆puzzleRegion hd a (range M.phase) (R/(d:ℝ)^j):=by
    intro w hw
    refine ⟨hw.1,?_⟩
    intro hh
    obtain ⟨u,hu,hD⟩:=hh
    exact hw.2 ⟨u,hPhysicalPhases hu,hD⟩
  intro i k hik
  have hzi:z i∈U:=multi_critical_orbit_mem_region hd hQ ha hR j (N*(i.val+1))
  have hzk:z k∈U:=multi_critical_orbit_mem_region hd hQ ha hR j (N*(k.val+1))
  by_contra! he
  change ¬Disjoint (connectedComponentIn U (z i)) (connectedComponentIn U (z k)) at he
  obtain ⟨w,hwi,hwk⟩:=not_disjoint_iff.1 he
  have hEq:connectedComponentIn U (z i)=connectedComponentIn U (z k):=
    (connectedComponentIn_eq hwi).trans (connectedComponentIn_eq hwk).symm
  have hzIn:z k∈connectedComponentIn U (z i):=hEq.symm ▸ mem_connectedComponentIn hzk
  have hzSlit:z k∈connectedComponentIn (puzzleRegion hd a (range M.phase) (R/(d:ℝ)^j)) (z i):=
    connectedComponentIn_mono _ hSub hzIn
  have hModel: C.J (z k)∈connectedComponentIn (puzzleRegion hd C.a (range M.qa) 1) (C.J (z i)):=
    (actual_true_finite_relative_slit_component hd hn ha T C M hX
      (show 0<R/(d:ℝ)^j by positivity) one_pos (hZ i) (hZ k) (hAway i) (hAway k)).1 hzSlit
  rw[hCZ,hCZ] at hModel
  have hCell:=actual_model_cell_disjoint_from_selected_finite_slits S C.ha n hModelPhases
    (show (1:ℝ)≤1 from le_rfl) i hModel
  have hCell':criticalOrbit d C.a (k.val+1)∈towerTerminalCell S n k:=
    actual_tower_terminal_flower_in_cell S C.ha n k (actual_tower_prefix_point_mem_own_flower S n k)
  exact disjoint_left.1 ((S.cell n).disjoint hik) hCell hCell'

end GeneralMultibrot.ActualNormalizedFilledEnd
