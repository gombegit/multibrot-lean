/- Actual complete physical phase geometry at every parameter of the
true normalized multiplier disk. The prescribed critical return chart
can use these real Jordan components and exact noncritical remaining
returns, with no additional geometry input. -/
module
public import GeneralMultibrot.ActualBasinPhaseCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.ActualOrbitHighRayMotion
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.AttractingBasinKernelInterior
open GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.UnboundedCenterOmission
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1900000

theorem actual_hyperbolic_phase_geometry {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c):
    ∀ μ∈ball (0:ℂ) 1,
      let p:=A.ψ μ
      ∃ a:ℂ,a∈criticalPhase d p 0∧ExactPeriodicPoint d p a n∧
        ‖cycleMultiplier d p a n‖<1∧cycleMultiplier d p a n=μ^(d-1)∧
        (0:ℂ)∈interior (filledJuliaSet d p)∧
        (criticalIter d p)^[n] '' criticalPhase d p 0=criticalPhase d p 0∧
        (∀ i<n,∀ j<n,i≠j→criticalPhase d p i≠criticalPhase d p j)∧
        ∀ i<n,TauCeti.IsJordanCurve (frontier (criticalPhase d p i)):=by
  have hInit:ExactPeriodicPoint d (A.ψ 0) 0 n:=by rw [A.ψ_zero];exact A.center_exact
  obtain ⟨Z,hZ,hZ0,hPer⟩:=actual_periodic_branch_on_component_chart hd A (mem_ball_self one_pos) hInit
  have hAttr:=center_branch_contains_critical hd A Z hZ hZ0 hPer
  obtain ⟨M,B,hM,hRay,hD⟩:=actual_critical_prefix_basin_motion hd hc A
  intro μ hμ
  let p:=A.ψ μ
  let a:=Z μ
  have haP:ExactPeriodicPoint d p a n:=hPer μ hμ
  obtain ⟨hμa,hμ0⟩:=hAttr μ hμ
  have hI:=attracting_point_interior_filled hd haP.periodic hμa
  have hComp:criticalPhase d p 0=fatouComponent d p a:=(connectedComponentIn_eq hμ0).symm
  have ha:a∈criticalPhase d p 0:=hComp.symm ▸ mem_connectedComponentIn hI
  have h0:(0:ℂ)∈interior (filledJuliaSet d p):=connectedComponentIn_subset _ _ hμ0
  have hCycle:(criticalIter d p)^[n] '' criticalPhase d p 0=criticalPhase d p 0:=by
    rw [hComp,iterate_image_fatouComponent hd hI n]
    have hh:(criticalIter d p)^[n] a=a:=haP.periodic.2
    rw [hh]
  have hMult:cycleMultiplier d p a n=μ^(d-1):=(attractingMultiplier_eq_of_exact_attracting hd haP hμa).symm.trans (A.normalize μ hμ)
  have hMc:A.center∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ A.center_mem)
  have hpM:p∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps hμ))
  obtain ⟨_,hU⟩:=actual_exterior_preserving_motion_filled hd hMc hpM (M.H μ) (hRay μ hμ)
  have hEq(i:ℕ)(hi:i<n):M.H μ '' criticalPhase d A.center i=criticalPhase d p i:=by
    have hInt:orbitPoint d A.center 0 i∈interior (filledJuliaSet d A.center):=
      center_orbit_interior hd A.center_exact.1 A.center_exact.periodic.2 i
    have h:=hU _ hInt
    rw [hM μ hμ i hi] at h
    exact h
  refine ⟨a,ha,haP,hμa,hMult,h0,hCycle,?_,?_⟩
  · intro i hi j hj hij he
    have h1:=center_actual_phase_distinct hd A.center_exact hi hj hij
    exact h1 ((M.H μ).injective.image_injective ((hEq i hi).trans (he.trans (hEq j hj).symm)))
  · intro i hi
    rw [←hEq i hi,←(M.H μ).image_frontier]
    exact (center_phase_jordan_curves hd A.center_exact i hi).image_homeomorph (M.H μ)

end GeneralMultibrot.ActualMotionQuasisymmetry
