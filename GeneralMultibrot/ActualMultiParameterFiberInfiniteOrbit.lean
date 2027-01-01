/- Any actual parameter inside all physical pieces of a genuinely
nonreturning reference has infinite critical orbit: an equality of
two iterate values would transport to identical actual orbit
pieces at every depth, contradicting their singleton positive
nests in the reference. -/
module
public import GeneralMultibrot.ActualMultiNonreturnAllPositiveNests
public import GeneralMultibrot.ActualMultiStarTransportPieces
public import GeneralMultibrot.ActualMultiStarPulledMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualMultiNonreturnAllPositiveNests
open GeneralMultibrot.ActualRepellingFixedStar GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualParameterTransportPieces GeneralMultibrot.ActualParameterPulledMotion
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarTransportPieces
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualDividingPeriodicPhases
namespace GeneralMultibrot.ActualMultiParameterFiberInfiniteOrbit
set_option maxHeartbeats 1500000

theorem actual_multi_parameter_fiber_critical_orbit_injective {d q N:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hNo:∀ i : ℕ, 0 < i →criticalOrbit d a i∉multiPiece hd a q R N 0)
    {c:ℂ}(hC:∀n:ℕ,c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a n):
    Injective (criticalOrbit d c):=by
  let A:=dividingPhases d hd a q
  let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=dividing_forward hd hq ha
  have hQ:A⊆eventualPhaseSet d 0 q:=fun _ hu=>hu.1
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF (by positivity) a
  obtain ⟨Y,hMotion⟩:=actual_multistar_pulled_motion hd hq E hE ha hQ hF hR
  intro i j he
  have hIter(k:ℕ):((criticalIter d c)^[k]) c=criticalOrbit d c (k+1):=by
    unfold criticalOrbit
    rw [iterate_add_apply]
    rw [show ((criticalIter d c)^[1]) 0=c from criticalOrbit_one_of_pos (by omega:0 < d) c]
  have he':(criticalIter d c)^[i] c=(criticalIter d c)^[j] c:=by
    rw [hIter i,hIter j,criticalOrbit_succ,criticalOrbit_succ,he]
  have hSame(n:ℕ):criticalOrbit d a (j+1)∈multiOrbitPiece hd a q R n (i+1):=by
    obtain ⟨D,M,hG,_,_,_,_⟩:=hMotion n
    have hG':∀p∈U n,M.H (D.ψ p) '' multiPulledGraph hd A q R Y.Y a n=
      multiPulledGraph hd A q R Y.Y p n:=fun p hp=>hG n (by omega) p hp
    have hiMap:=actual_multistar_transport_component hd hq E hE ha hQ hF hR
      Y.periodic Y.land D M n i (hMono (Nat.le_add_right _ _)) hG'
    have hjMap:=actual_multistar_transport_component hd hq E hE ha hQ hF hR
      Y.periodic Y.land D M n j (hMono (Nat.le_add_right _ _)) hG'
    have hiZ:=hiMap (hC (n+i))
    have hjZ:=hjMap (hC (n+j))
    have hEq:transportValue (d:=d) D M i c=transportValue (d:=d) D M j c:=by
      unfold transportValue
      rw [he']
    rw [hEq] at hiZ
    change _∈connectedComponentIn _ _ at hiZ hjZ ⊢
    rw [connectedComponentIn_eq hiZ,←connectedComponentIn_eq hjZ]
    exact multiOrbitPiece_mem hd hq ha hR n (j+1)
  have hNest:=actual_multi_nonreturn_positive_orbit_nest_singleton hd hq ha hR hNo i
  have hEq:criticalOrbit d a (j+1)=criticalOrbit d a (i+1):=
    mem_singleton_iff.1 (hNest ▸ mem_iInter.2 (fun n=>subset_closure (hSame n)))
  exact Nat.succ.inj (ha.2.2 hEq).symm

end GeneralMultibrot.ActualMultiParameterFiberInfiniteOrbit
