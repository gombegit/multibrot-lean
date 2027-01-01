/- Actual parameter-side transport of the critical orbit into the
genuine dynamical puzzle components, along any fixed graph motion.
This is entire-component membership, not merely avoidance at one
reference point. -/
module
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
namespace GeneralMultibrot.ActualParameterTransportPieces
set_option maxHeartbeats 1500000

def transportValue {d:ℕ}{U:Set ℂ}{a:ℂ}(D:DiskCoordinates U a)(M:Motion)(k:ℕ)(c:ℂ):ℂ:=
  (M.H (D.ψ c)).symm (((criticalIter d c)^[k]) c)

theorem transportValue_continuousOn {d:ℕ}{U:Set ℂ}{a:ℂ}
    (D:DiskCoordinates U a)(M:Motion)(k:ℕ):
    ContinuousOn (transportValue (d:=d) D M k) U:=by
  have hOrb:Continuous (fun c:ℂ=>(criticalIter d c)^[k] c):=
    (continuous_orbitPoint_joint d k).comp (continuous_id.prodMk continuous_id)
  exact M.cont_symm.comp (D.ψd.continuousOn.prodMk hOrb.continuousOn)
    (fun c hc=>⟨D.ψb.mapsTo hc,mem_univ _⟩)

theorem transportValue_base {d:ℕ}(hd:2≤d){U:Set ℂ}{a:ℂ}
    (D:DiskCoordinates U a)(M:Motion)(k:ℕ):
    transportValue (d:=d) D M k a=criticalOrbit d a (k+1):=by
  unfold transportValue
  rw [D.ψ0]
  have hM:M.H 0=Homeomorph.refl ℂ:=Homeomorph.ext (M.start)
  rw [hM]
  have hOrb:((criticalIter d a)^[k]) a=criticalOrbit d a (k+1):=by
    unfold criticalOrbit
    rw [iterate_add_apply]
    have h1:((criticalIter d a)^[1]) 0=a:=criticalOrbit_one_of_pos (by omega:0<d) a
    rw [h1]
  exact hOrb

theorem actual_parameter_transport_component {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hx:ExactPeriodicPoint d a x 1)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    {u₀:ℂ}(hu₀:u₀∈actualLandedPhases d hd a x){R:ℝ}(hR:0<R){Y:ℂ→ℂ}
    (hY0:Y a=x)
    (hY:∀c∈parameterPiece E (actualLandedPhases d hd a x) (R/(d:ℝ)) a 0,
      ExactPeriodicPoint d c (Y c) 1)
    (hLand:∀u∈actualLandedPhases d hd a x,∀c∈parameterPiece E (actualLandedPhases d hd a x) (R/(d:ℝ)) a 0,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y c)))
    {U:Set ℂ}(D:DiskCoordinates U a)(M:Motion)(j k:ℕ)
    (hU:parameterPiece E (actualLandedPhases d hd a x) (R/(d:ℝ)) a (j+k)⊆U)
    (hGraph:∀c∈U,M.H (D.ψ c) '' pulledGraph hd (actualLandedPhases d hd a x) q R Y a j=
      pulledGraph hd (actualLandedPhases d hd a x) q R Y c j):
    MapsTo (transportValue (d:=d) D M k)
      (parameterPiece E (actualLandedPhases d hd a x) (R/(d:ℝ)) a (j+k))
      (orbitPiece hd a x R j (k+1)):=by
  let A:=actualLandedPhases d hd a x
  let V:=parameterPiece E A (R/(d:ℝ)) a (j+k)
  let B:=puzzleRegion hd a (pulledPhases d j A) (R/(d:ℝ)^j)
  let Z:=transportValue (d:=d) D M k
  have hVg:=actual_parameterPiece_geometry hd hq E hE hQ (by positivity:0<R/(d:ℝ)) ha (j+k)
  have haV:a∈V:=hVg.1
  have hVc:IsPreconnected V:=isPreconnected_connectedComponentIn
  have hZ:ContinuousOn Z V:=(transportValue_continuousOn D M k).mono hU
  have hFwd:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd ha.1 hx.periodic.2
  have hZB:Z '' V⊆B:=by
    rintro _ ⟨c,hc,rfl⟩
    have hNo:c∉pulledGraph hd A q R Y c (j+k):=
      actual_parameter_pulled_graph_avoidance hd hq E hE hQ ⟨u₀,hu₀⟩ hFwd hR hY hLand (by omega) hc
    have hNo':((criticalIter d c)^[k]) c∉pulledGraph hd A q R Y c j:=by
      intro h
      apply hNo
      change ((criticalIter d c)^[j]) (((criticalIter d c)^[k]) c)∈initialGraph hd A q R Y c at h
      change ((criticalIter d c)^[j+k]) c∈initialGraph hd A q R Y c
      rwa [iterate_add_apply]
    by_contra hz
    have hBase:Z c∈pulledGraph hd A q R Y a j:=by
      rw [actual_pulled_graph_base_eq hd ha.1 rfl ⟨u₀,hu₀⟩ hY0 j]
      exact hz
    have hImg:(M.H (D.ψ c)) (Z c)∈pulledGraph hd A q R Y c j:=by
      rw [←hGraph c (hU hc)]
      exact mem_image_of_mem _ hBase
    change (M.H (D.ψ c)) ((M.H (D.ψ c)).symm (((criticalIter d c)^[k]) c))∈_ at hImg
    rw [Homeomorph.apply_symm_apply] at hImg
    exact hNo' hImg
  have hZ0:Z a=criticalOrbit d a (k+1):=transportValue_base hd D M k
  have hBase:criticalOrbit d a (k+1)∈Z '' V:=hZ0 ▸ mem_image_of_mem Z haV
  intro c hc
  exact (hVc.image _ hZ).subset_connectedComponentIn hBase hZB (mem_image_of_mem Z hc)

end GeneralMultibrot.ActualParameterTransportPieces
