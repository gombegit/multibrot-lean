/- Actual parameter-side transport of the critical orbit into the
genuine dynamical puzzle components, along any fixed graph motion.
This is entire-component membership, not merely avoidance at one
reference point. -/
module
public import GeneralMultibrot.ActualParameterTransportPieces
public import GeneralMultibrot.ActualMultiStarGraphAvoidance
public import GeneralMultibrot.ActualMultiNonreturnValueBranches
public import GeneralMultibrot.ActualParameterPulledMotion
public import GeneralMultibrot.ActualNonreturnValueBranches
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterPulledGraphAvoidance
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.Slod GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualParameterTransportPieces GeneralMultibrot.ActualMultiStarGraph GeneralMultibrot.ActualMultiStarGraphAvoidance
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarGeometry
namespace GeneralMultibrot.ActualMultiStarTransportPieces
set_option maxHeartbeats 1500000

theorem actual_multistar_transport_component {d q Q:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d)
    (hQ:dividingPhases d hd a Q⊆eventualPhaseSet d 0 q)
    (hFwd:MapsTo (fun z:ℂ=>z^d) (dividingPhases d hd a Q) (dividingPhases d hd a Q))
    {R:ℝ}(hR:0 < R){Y:ℂ→ℂ→ℂ}
    (hY:∀u∈dividingPhases d hd a Q,∀c∈parameterPiece E (dividingPhases d hd a Q) (R/(d:ℝ)) a 0,
      PeriodicPointOfPeriod d c (Y u c) q)
    (hLand:∀u∈dividingPhases d hd a Q,∀c∈parameterPiece E (dividingPhases d hd a Q) (R/(d:ℝ)) a 0,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y u c)))
    {U:Set ℂ}(D:DiskCoordinates U a)(M:Motion)(j k:ℕ)
    (hU:parameterPiece E (dividingPhases d hd a Q) (R/(d:ℝ)) a (j+k)⊆U)
    (hGraph:∀c∈U,M.H (D.ψ c) '' multiPulledGraph hd (dividingPhases d hd a Q) q R Y a j=
      multiPulledGraph hd (dividingPhases d hd a Q) q R Y c j):
    MapsTo (transportValue (d:=d) D M k)
      (parameterPiece E (dividingPhases d hd a Q) (R/(d:ℝ)) a (j+k))
      (multiOrbitPiece hd a Q R j (k+1)):=by
  let A:=dividingPhases d hd a Q
  let V:=parameterPiece E A (R/(d:ℝ)) a (j+k)
  let B:=puzzleRegion hd a (pulledPhases d j A) (R/(d:ℝ)^j)
  let Z:=transportValue (d:=d) D M k
  have hVg:=actual_parameterPiece_geometry hd hq E hE hQ (by positivity:0 < R/(d:ℝ)) ha (j+k)
  have haV:a∈V:=hVg.1
  have haU0:a∈parameterPiece E A (R/(d:ℝ)) a 0:=(actual_parameterPiece_geometry hd hq E hE hQ (by positivity:0 < R/(d:ℝ)) ha 0).1
  have hVc:IsPreconnected V:=isPreconnected_connectedComponentIn
  have hZ:ContinuousOn Z V:=(transportValue_continuousOn D M k).mono hU
  have hZB:Z '' V⊆B:=by
    rintro _ ⟨c,hc,rfl⟩
    have hNo:c∉multiPulledGraph hd A q R Y c (j+k):=
      actual_multistar_pulled_graph_avoidance hd hq E hE hQ hFwd hR hY hLand (by omega) hc
    have hNo':((criticalIter d c)^[k]) c∉multiPulledGraph hd A q R Y c j:=by
      intro h
      apply hNo
      change ((criticalIter d c)^[j]) (((criticalIter d c)^[k]) c)∈multiInitialGraph hd A q R Y c at h
      change ((criticalIter d c)^[j+k]) c∈multiInitialGraph hd A q R Y c
      rwa [iterate_add_apply]
    by_contra hz
    have hBase:Z c∈multiPulledGraph hd A q R Y a j:=by
      rw [actual_multi_pulled_graph_base_eq hd ha.1 hQ (fun u hu=>hLand u hu a haU0) j]
      exact hz
    have hImg:(M.H (D.ψ c)) (Z c)∈multiPulledGraph hd A q R Y c j:=by
      rw [←hGraph c (hU hc)]
      exact mem_image_of_mem _ hBase
    change (M.H (D.ψ c)) ((M.H (D.ψ c)).symm (((criticalIter d c)^[k]) c))∈_ at hImg
    rw [Homeomorph.apply_symm_apply] at hImg
    exact hNo' hImg
  have hZ0:Z a=criticalOrbit d a (k+1):=transportValue_base hd D M k
  have hBase:criticalOrbit d a (k+1)∈Z '' V:=hZ0 ▸ mem_image_of_mem Z haV
  intro c hc
  exact (hVc.image _ hZ).subset_connectedComponentIn hBase hZB (mem_image_of_mem Z hc)

end GeneralMultibrot.ActualMultiStarTransportPieces
