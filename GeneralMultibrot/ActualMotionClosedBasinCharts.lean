/- The complete closed Riemann charts for genuine attracting basins,
obtained from actual center topology and true exterior motion. The
uniform modulus applies also at their actual boundary points. -/
module
public import GeneralMultibrot.ActualMotionDiskBoundary
public import GeneralMultibrot.ActualHyperbolicMotionFilled
public import GeneralMultibrot.CenterBasinJordan
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import GeneralMultibrot.TauCeti.Topology.Separation.InvFunOn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinJordan
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.ActualMotionDiskBoundary
open GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.Slod
open scoped Real
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2000000

structure ClosedBasinDisc (U:Set ℂ)(z:ℂ) extends BasinDisc U z where
  Ψ:ℂ→ℂ
  eqOpen:EqOn Ψ ψ (ball 0 1)
  cont:ContinuousOn Ψ (closedBall 0 1)
  bij:BijOn Ψ (closedBall 0 1) (closure U)

theorem actual_basinDisc_closed_of_jordan {U:Set ℂ}{z:ℂ}(B:BasinDisc U z)
    (hUb:Bornology.IsBounded U)(hJ:TauCeti.IsJordanCurve (frontier U)):
    Nonempty (ClosedBasinDisc U z):=by
  have hImg:B.ψ '' ball 0 1=U:=B.ψbij.image_eq
  haveI:LocallyConnectedSpace (frontier (B.ψ '' ball 0 1)):=hImg.symm ▸ hJ.locallyConnectedSpace
  obtain ⟨Ψ,hc,he⟩:=TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
    B.ψholo B.ψbij.injOn (hImg.symm ▸ hUb)
  have hi := TauCeti.injOn_closedBall_of_isJordanCurve_frontier B.ψholo B.ψbij.injOn
    (hImg.symm ▸ hUb) (hImg.symm ▸ hJ) hc he
  have hc':ContinuousOn Ψ (closure (ball (0:ℂ) 1)):=by rwa [closure_ball _ one_ne_zero]
  have hCI:=TauCeti.image_closure_eq_closure_image isBounded_ball hc' he
  rw [hImg,closure_ball _ one_ne_zero] at hCI
  exact ⟨⟨B,Ψ,he,hc,⟨hCI ▸ mapsTo_image _ _,hi,hCI ▸ surjOn_image _ _⟩⟩⟩

theorem actual_hyperbolic_closed_basin_motion {d n:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d n c):
    ∃ Z:ℂ→ℂ,∃ M:Motion,∃ B:ClosedBasinDisc (fatouComponent d A.center 0) 0,
      (∀ μ∈ball (0:ℂ) 1,M.H μ 0=Z μ)∧
      (∀ μ∈ball (0:ℂ) 1,∀ζ:ℂ,0<ζ.re→
        M.H μ (ActualLogRayDepth.logRay d hd A.center ζ)=ActualLogRayDepth.logRay d hd (A.ψ μ) ζ)∧
      ∀ μ∈ball (0:ℂ) 1,
        M.H μ '' fatouComponent d A.center 0=fatouComponent d (A.ψ μ) (Z μ)∧
        Nonempty (ClosedBasinDisc (fatouComponent d (A.ψ μ) (Z μ)) (Z μ)):=by
  obtain ⟨Z,M,hZ,hZ0,hPer,hMarks,hRay⟩:=actual_hyperbolic_cycle_ray_motion hd A
  have hn:0<n:=A.center_exact.1
  have hPer0:(criticalIter d A.center)^[n] 0=0:=A.center_exact.periodic.2
  have hEx:∀ j,0<j→j<n→(criticalIter d A.center)^[j] 0≠0:=by
    intro j hj hjn he
    have hm:=Function.IsPeriodicPt.minimalPeriod_le hj (show Function.IsPeriodicPt (criticalIter d A.center) j 0 from he)
    rw [A.center_exact.2] at hm
    omega
  obtain ⟨G⟩:=actual_internal_center_chart hd hn hPer0 hEx
  obtain ⟨_,_,_,_,hJ⟩:=actual_center_fatou_jordan hd A.center_exact G
  have h0:(0:ℂ)∈interior (filledJuliaSet d A.center):=by
    simpa using center_orbit_interior hd hn hPer0 0
  have hUb:Bornology.IsBounded (fatouComponent d A.center 0):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨B⟩:=fatou_basin_disc hd A.center 0 h0
  obtain ⟨B'⟩:=actual_basinDisc_closed_of_jordan B hUb hJ
  have hZmark:∀μ∈ball (0:ℂ) 1,M.H μ 0=Z μ:=by
    intro μ hμ
    simpa [orbitPoint] using hMarks μ hμ 0 hn
  have hcM:A.center∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ A.center_mem)
  refine ⟨Z,M,B',hZmark,hRay,?_⟩
  intro μ hμ
  have hμM:A.ψ μ∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps hμ))
  obtain ⟨hK,hU⟩:=actual_exterior_preserving_motion_filled hd hcM hμM (M.H μ) (hRay μ hμ)
  have hUeq:=hU 0 h0
  rw [hZmark μ hμ] at hUeq
  refine ⟨hUeq,?_⟩
  have hI:(M.H μ) '' interior (filledJuliaSet d A.center)=interior (filledJuliaSet d (A.ψ μ)):=by
    rw [(M.H μ).image_interior,hK]
  have hZint:Z μ∈interior (filledJuliaSet d (A.ψ μ)):=by rw [←hI,←hZmark μ hμ];exact mem_image_of_mem _ h0
  have hJ':TauCeti.IsJordanCurve (frontier (fatouComponent d (A.ψ μ) (Z μ))):=by
    rw [←hUeq,←(M.H μ).image_frontier]
    exact hJ.image_homeomorph (M.H μ)
  have hVb:Bornology.IsBounded (fatouComponent d (A.ψ μ) (Z μ)):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨D⟩:=fatou_basin_disc hd (A.ψ μ) (Z μ) hZint
  exact actual_basinDisc_closed_of_jordan D hVb hJ'

theorem actual_hyperbolic_closed_basin_motion_with_marks {d n:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d n c):
    ∃ Z:ℂ→ℂ,∃ M:Motion,∃ B:ClosedBasinDisc (fatouComponent d A.center 0) 0,
      (∀ μ∈ball (0:ℂ) 1,M.H μ 0=Z μ)∧
      (∀ μ∈ball (0:ℂ) 1,∀ i<n,M.H μ (orbitPoint d A.center 0 i)=orbitPoint d (A.ψ μ) (Z μ) i)∧
      (∀ μ∈ball (0:ℂ) 1,∀ζ:ℂ,0<ζ.re→
        M.H μ (ActualLogRayDepth.logRay d hd A.center ζ)=ActualLogRayDepth.logRay d hd (A.ψ μ) ζ)∧
      ∀ μ∈ball (0:ℂ) 1,
        M.H μ '' fatouComponent d A.center 0=fatouComponent d (A.ψ μ) (Z μ)∧
        Nonempty (ClosedBasinDisc (fatouComponent d (A.ψ μ) (Z μ)) (Z μ)):=by
  obtain ⟨Z,M,hZ,hZ0,hPer,hMarks,hRay⟩:=actual_hyperbolic_cycle_ray_motion hd A
  have hn:0<n:=A.center_exact.1
  have hPer0:(criticalIter d A.center)^[n] 0=0:=A.center_exact.periodic.2
  have hEx:∀ j,0<j→j<n→(criticalIter d A.center)^[j] 0≠0:=by
    intro j hj hjn he
    have hm:=Function.IsPeriodicPt.minimalPeriod_le hj (show Function.IsPeriodicPt (criticalIter d A.center) j 0 from he)
    rw [A.center_exact.2] at hm
    omega
  obtain ⟨G⟩:=actual_internal_center_chart hd hn hPer0 hEx
  obtain ⟨_,_,_,_,hJ⟩:=actual_center_fatou_jordan hd A.center_exact G
  have h0:(0:ℂ)∈interior (filledJuliaSet d A.center):=by
    simpa using center_orbit_interior hd hn hPer0 0
  have hUb:Bornology.IsBounded (fatouComponent d A.center 0):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨B⟩:=fatou_basin_disc hd A.center 0 h0
  obtain ⟨B'⟩:=actual_basinDisc_closed_of_jordan B hUb hJ
  have hZmark:∀μ∈ball (0:ℂ) 1,M.H μ 0=Z μ:=by
    intro μ hμ
    simpa [orbitPoint] using hMarks μ hμ 0 hn
  have hcM:A.center∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ A.center_mem)
  refine ⟨Z,M,B',hZmark,hMarks,hRay,?_⟩
  intro μ hμ
  have hμM:A.ψ μ∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps hμ))
  obtain ⟨hK,hU⟩:=actual_exterior_preserving_motion_filled hd hcM hμM (M.H μ) (hRay μ hμ)
  have hUeq:=hU 0 h0
  rw [hZmark μ hμ] at hUeq
  refine ⟨hUeq,?_⟩
  have hI:(M.H μ) '' interior (filledJuliaSet d A.center)=interior (filledJuliaSet d (A.ψ μ)):=by
    rw [(M.H μ).image_interior,hK]
  have hZint:Z μ∈interior (filledJuliaSet d (A.ψ μ)):=by rw [←hI,←hZmark μ hμ];exact mem_image_of_mem _ h0
  have hJ':TauCeti.IsJordanCurve (frontier (fatouComponent d (A.ψ μ) (Z μ))):=by
    rw [←hUeq,←(M.H μ).image_frontier]
    exact hJ.image_homeomorph (M.H μ)
  have hVb:Bornology.IsBounded (fatouComponent d (A.ψ μ) (Z μ)):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨D⟩:=fatou_basin_disc hd (A.ψ μ) (Z μ) hZint
  exact actual_basinDisc_closed_of_jordan D hVb hJ'


end GeneralMultibrot.ActualMotionQuasisymmetry
