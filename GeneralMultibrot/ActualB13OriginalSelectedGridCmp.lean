/- The one true ORIGINAL finite QC comparison for the
complete paired old-star dictionaries and every additional
actual preperiodic rank ray. The complete old graph separates
the selected return-time marks by the actual relative slit
component theorem; all extra rays belong to an enlarged genuine
pulled dividing grid. No normalized parameter-fiber premise,
and no requirement to mark unrelated original orbit times. -/
module
public import GeneralMultibrot.ActualB13OriginalReturnMarkSeparation
public import GeneralMultibrot.ActualB13EnlargeOriginalRankGrid
public import GeneralMultibrot.ActualB13PairedCompleteOldDictionaries
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_periodic_dictionary_dividing_phases {d N Q:ℕ}{hd:2≤d}{a:ℂ}
    (T:TrackedReturn d hd a N)(C:ModelChart T)
    {ι:Type}(M:TrueFiniteRelativeMarks T C ι)
    (hPhase:range M.phase⊆eventualPhaseSet d 0 Q):
    range M.phase⊆dividingPhases d hd a Q:=by
  rintro u ⟨i,rfl⟩
  obtain ⟨j,hji,hJ⟩:=M.two i
  have hI:M.phase i∈actualLandedPhases d hd a (M.za i):=⟨M.unit i,M.zaLand i⟩
  have hJ':M.phase j∈actualLandedPhases d hd a (M.za i):=⟨M.unit j,hJ ▸ M.zaLand j⟩
  exact ⟨hPhase (mem_range_self i),M.za i,hI,⟨M.phase j,hJ',M.phase i,hI,fun h=>hji (M.phaseInj h)⟩⟩

theorem actual_original_selected_full_grid_cmp {d N Q₀:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (T:TrackedReturn d hd a N)(C:ModelChart T)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T C ι)(hι:Nonempty ι)
    {bound:ℕ}{W:ℝ}(S:Tower hd C.a bound W)(n:ℕ)
    (hModel:oldPhaseUnion hd C.a (marks d C.a S.p₀ S.q S.y S.X₀ n)⊆range M.qa)
    (hOld:range M.phase⊆eventualPhaseSet d 0 Q₀)
    {κ:Type*}[Fintype κ](u:κ→ℂ)(m q:κ→ℕ)(hq:∀i,0<q i)
    (hExtra:∀i,u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)))
    {R:ℝ}(hR:0<R):
    ∃F:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic F β∧
      (∀θ:ℂ,‖θ‖=1→∀t≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a θ t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b θ t)∧
      exactRayMark d hd a b (range M.phase) F∧exactRayMark d hd a b (range u) F∧
      ∀j∈Icc (1:ℕ) (S.p n),F (criticalOrbit d a (N*j))=criticalOrbit d b (N*j):=by
  obtain ⟨Q,D,hQ,hQdiv,hD,hExtra',hMono⟩:=actual_common_larger_rank_grid (D₀:=0) hd hQ₀ ha u m q hq hExtra
  have hPhys₀:range M.phase⊆pulledPhases d 0 (dividingPhases d hd a Q₀):=by
    intro v hv
    have h:=actual_periodic_dictionary_dividing_phases T C M hOld hv
    exact ⟨h.1.1,by simpa using h⟩
  have hPhys:range M.phase⊆pulledPhases d D (dividingPhases d hd a Q):=hPhys₀.trans hMono
  let k:Fin (S.p n)→ℕ:=fun i=>N*(i.val+1)
  have hk(i:Fin (S.p n)):0<k i:=Nat.mul_pos hN (by omega)
  have hDis:=actual_original_return_times_disjoint_from_model_tower hN hQ ha T C M hι S n D hModel hPhys hR
  obtain ⟨F,β,hF,hHigh,hRay,hMark,_,_⟩:=actual_finite_multistar_QC_comparison_of_selected_times
    hd hQ E hE ha hb hCut hR D k hk hDis
  have hU:range u⊆pulledPhases d D (dividingPhases d hd a Q):=by
    rintro v ⟨i,rfl⟩
    exact (hExtra' i).2.2
  refine ⟨F,β,hF,hHigh,fun v hv t ht=>hRay v (hPhys hv) t ht,
    fun v hv t ht=>hRay v (hU hv) t ht,?_⟩
  intro j hj
  let i:Fin (S.p n):=⟨j-1,by have:=hj.1;have:=hj.2;omega⟩
  have hi:i.val+1=j:=by dsimp[i];have:=hj.1;omega
  simpa[k,hi] using hMark i

end GeneralMultibrot.ActualNormalizedFilledEnd
