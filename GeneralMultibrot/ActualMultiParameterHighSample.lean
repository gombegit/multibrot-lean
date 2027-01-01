/- Actual high-ray sample intersection count. A physical inverse ray in the
nonreturn critical-value branch is determined by injectivity of the true
return, and therefore determines at most one exterior parameter. -/
module
public import GeneralMultibrot.ActualParameterHighSampleCore
public import GeneralMultibrot.ActualMultiStarPulledHighRay
public import GeneralMultibrot.ActualMultiStarTransportPieces
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualParameterDiagonalCount
open GeneralMultibrot.ActualParameterTransportPieces GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualParameterHighTransversality GeneralMultibrot.ActualMovingZeroCount
open GeneralMultibrot.ActualParameterPulledHighRay GeneralMultibrot.ActualParameterPulledMotion
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.Slod GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualMultiStarPulledHighRay GeneralMultibrot.ActualMultiStarTransportPieces GeneralMultibrot.ActualParameterHighSample
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarGeometry
namespace GeneralMultibrot.ActualMultiParameterHighSample
set_option maxHeartbeats 2000000

/-- Actual puzzle specialization. The high sample is transported from
U_j; the admissible inverse phase is transported from the true U_{N+k}
chart. All physical inputs follow from actual pulled graph motion and
actual nonreturn critical-value branch bijectivity. -/
theorem actual_multi_nonreturn_high_sample_one {d q N k j:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hNo:∀ i : ℕ, 0 < i → criticalOrbit d a i ∉ multiPiece hd a q R N 0)
    (hj:N ≤ j)(hj':j ≤ N+k)
    {Y:ℂ→ℂ→ℂ}
    (hY:∀u∈dividingPhases d hd a q,∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a 0,
      PeriodicPointOfPeriod d c (Y u c) q)
    (hLand:∀u∈dividingPhases d hd a q,∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a 0,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y u c)))
    (D:DiskCoordinates (parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a j) a)(M:Motion)
    (D':DiskCoordinates (parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a (N+k)) a)(M':Motion)
    (hComm:∀z∈multiPulledGraph hd (dividingPhases d hd a q) q R Y a (j+1),
      ∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a j,
      criticalIter d c (M.H (D.ψ c) z)=M.H (D.ψ c) (criticalIter d a z))
    (hHigh:∀u:ℂ,‖u‖=1→∀t:ℝ,R ≤ t→∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a j,
      M.H (D.ψ c) (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=rayPt (fun p=>globalChi d hd p.1 p.2) c u t)
    (hGraph':∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a (N+k),
      M'.H (D'.ψ c) '' multiPulledGraph hd (dividingPhases d hd a q) q R Y a (N+k)=
      multiPulledGraph hd (dividingPhases d hd a q) q R Y c (N+k))
    (hComm':∀z∈multiPulledGraph hd (dividingPhases d hd a q) q R Y a (N+k+1),
      ∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a (N+k),
      criticalIter d c (M'.H (D'.ψ c) z)=M'.H (D'.ψ c) (criticalIter d a z))
    (hHigh':∀u:ℂ,‖u‖=1→∀t:ℝ,R ≤ t→∀c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a (N+k),
      M'.H (D'.ψ c) (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=rayPt (fun p=>globalChi d hd p.1 p.2) c u t)
    {u:ℂ}(hu:‖u‖=1){t:ℝ}(ht:R/(d:ℝ)^(N+1) < t):
    One (diagonal D M (fun c=>((criticalIter d c)^[k]) c)
      (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))
      (parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a (N+k)):=by
  let A:=dividingPhases d hd a q
  let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=dividing_forward hd hq ha
  have hQ:A⊆eventualPhaseSet d 0 q:=fun _ hu=>hu.1
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF (by positivity) a
  have hGeom(n:ℕ):a∈U n∧IsOpen (U n):=by
    have h:=actual_parameterPiece_geometry hd hq E hE hQ (by positivity:0 < R/(d:ℝ)) ha n
    exact ⟨h.1,h.2.1⟩
  have hPot(n:ℕ)(c:ℂ)(hc:c∈U n):greenPotential d c 0 < R/(d:ℝ)^(n+1):=by
    have h:greenPotential d c 0<(R/(d:ℝ))/(d:ℝ)^n:=(connectedComponentIn_subset _ _ hc).1
    simpa only [pow_succ,div_div,mul_comm] using h
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1 ≤ d by omega)
  have ht0:0 < t:=lt_trans (by positivity) ht
  have hPj:∀c∈U j,greenPotential d c 0 < t:=fun c hc=>(hPot j c hc).trans_le ((div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ hdR (show N+1 ≤ j+1 by omega))).trans ht.le)
  have hScale:R<(d:ℝ)^(N+1)*t:=by have h: R < t*(d:ℝ)^(N+1):=(div_lt_iff₀ (by positivity)).1 ht;simpa [mul_comm] using h
  have hScalej:R≤(d:ℝ)^(j+1)*t:=hScale.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hdR (by omega)) ht0.le)
  have hLow:∀c∈U (N+k),greenPotential d c 0 < t/(d:ℝ)^k:=by
    intro c hc
    apply (hPot (N+k) c hc).trans
    apply (lt_div_iff₀ (by positivity)).2
    have he:(d:ℝ)^(N+k+1)=(d:ℝ)^(N+1)*(d:ℝ)^k:=by rw [←pow_add];congr 1;omega
    rw [he]
    calc
      R / ((d:ℝ)^(N+1)*(d:ℝ)^k) * (d:ℝ)^k=R/(d:ℝ)^(N+1):=by field_simp
      _ < t:=ht
  have hScale':R≤(d:ℝ)^(N+k+1)*(t/(d:ℝ)^k):=by
    have he:(d:ℝ)^(N+k+1)=(d:ℝ)^(N+1)*(d:ℝ)^k:=by rw [←pow_add];congr 1;omega
    rw [he]
    calc
      R≤(d:ℝ)^(N+1)*t:=hScale.le
      _=(d:ℝ)^(N+1)*(d:ℝ)^k*(t/(d:ℝ)^k):=by field_simp
  have hMv:=actual_multi_pulled_motion_high_ray hd isPreconnected_connectedComponentIn (hGeom j).1 hR D M hComm hHigh (j+1) le_rfl u hu t hScalej hPj
  have hMv':∀v:ℂ,‖v‖=1→∀c∈U (N+k),
      M'.H (D'.ψ c) (rayPt (fun p=>globalChi d hd p.1 p.2) a v (t/(d:ℝ)^k))=
      rayPt (fun p=>globalChi d hd p.1 p.2) c v (t/(d:ℝ)^k):=
    fun v hv=>actual_multi_pulled_motion_high_ray hd isPreconnected_connectedComponentIn (hGeom (N+k)).1 hR D' M' hComm' hHigh' (N+k+1) le_rfl v hv _ hScale' hLow
  have hVal:MapsTo (transportValue (d:=d) D' M' 0) (U (N+k)) (multiOrbitPiece hd a q R (N+k) 1):=by
    simpa only [Nat.add_zero,zero_add] using actual_multistar_transport_component hd hq E hE ha hQ hF hR hY hLand D' M' (N+k) 0 (by simp) hGraph'
  exact actual_high_sample_one hd ha.1 (hGeom j).2 (hMono hj') D M D' M' hu ht0 hPj hMv hMv' hVal
    (actual_multi_nonreturn_value_branch_bijective hd hq ha hR hNo k 1 one_pos).injOn

end GeneralMultibrot.ActualMultiParameterHighSample
