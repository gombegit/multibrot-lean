/- Pair the actual moving critical-orbit prefix (rather than the
attracting orbit) with all actual exterior rays. The critical basin
attracting phase is proved to be the center phase, not assumed. -/
module
public import GeneralMultibrot.ActualBasinStageReverse
public import GeneralMultibrot.UnboundedActualDiskCriticalMark
public import GeneralMultibrot.ActualNearRootApproach
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.CenterBasinJordan GeneralMultibrot.ActualOrbitHighRayMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.UnboundedActualDiskCriticalMark GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.UnboundedCenterOmission GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1700000

theorem center_branch_contains_critical {d n:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d n c)(Z:ℂ→ℂ)
    (hZ:AnalyticOnNhd ℂ Z (ball 0 1))(hZ0:Z 0=0)
    (hPer:∀ μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n):
    ∀ μ∈ball (0:ℂ) 1,‖cycleMultiplier d (A.ψ μ) (Z μ) n‖<1∧
      (0:ℂ)∈fatouComponent d (A.ψ μ) (Z μ):=by
  have hn:=A.center_exact.1
  have hm0:‖cycleMultiplier d (A.ψ 0) (Z 0) n‖<1:=by
    rw [A.ψ_zero,hZ0,show cycleMultiplier d A.center 0 n=0 from (cycleMultiplier_eq_zero_iff hd _ _ _).2
      ⟨0,hn,by simp⟩]
    simp
  have hAttr:=actual_disk_mark_attracting hd A hZ hPer (mem_ball_self one_pos) hm0
  intro μ hμ
  refine ⟨hAttr μ hμ,?_⟩
  obtain ⟨i,hi,h0⟩:=actual_attracting_cycle_immediate_critical hd hn (hPer μ hμ).periodic.2 (hAttr μ hμ)
  let O:ℂ→ℂ:=fun w=>orbitPoint d (A.ψ w) (Z w) i
  have hO:AnalyticOnNhd ℂ O (ball 0 1):=
    (moving_marked_orbit_holo A.ψ_analytic.differentiableOn hZ.differentiableOn i).analyticOnNhd isOpen_ball
  have hOP:∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ w) (O w) n:=
    fun w hw=>exact_periodic_shift (hPer w hw) i
  have hOM:‖cycleMultiplier d (A.ψ μ) (O μ) n‖<1:=by
    dsimp [O]
    rw [cycleMultiplier_periodic_shift (hPer μ hμ).periodic];exact hAttr μ hμ
  have hZero:=actual_disk_critical_mark_zero hd A hO hOP hμ hOM h0
  dsimp [O] at hZero
  rw [A.ψ_zero,hZ0] at hZero
  have hi0:i=0:=by
    have hi':i<minimalPeriod (criticalIter d A.center) 0:=by rw [A.center_exact.2];exact hi
    have h0':0<minimalPeriod (criticalIter d A.center) 0:=by rwa [A.center_exact.2]
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi' h0').1 (by simpa [orbitPoint] using hZero)
  simpa [hi0,orbitPoint] using h0

theorem actual_critical_prefix_basin_motion {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c):
    ∃ M:Motion,∃ B:ClosedBasinDisc (fatouComponent d A.center 0) 0,
      (∀ μ∈ball (0:ℂ) 1,∀i<n,M.H μ (orbitPoint d A.center 0 i)=orbitPoint d (A.ψ μ) 0 i)∧
      (∀ μ∈ball (0:ℂ) 1,∀ζ:ℂ,0<ζ.re→
        M.H μ (logRay d hd A.center ζ)=logRay d hd (A.ψ μ) ζ)∧
      ∀ μ∈ball (0:ℂ) 1,
        M.H μ '' fatouComponent d A.center 0=fatouComponent d (A.ψ μ) 0 ∧
        Nonempty (ClosedBasinDisc (fatouComponent d (A.ψ μ) 0) 0):=by
  have hn:=A.center_exact.1
  have hPer0:(criticalIter d A.center)^[n] 0=0:=A.center_exact.periodic.2
  have hEx : ∀ i : ℕ, 0 < i → i < n → (criticalIter d A.center)^[i] 0 ≠ 0:=by
    intro i hi hiN he
    have hm:=Function.IsPeriodicPt.minimalPeriod_le hi (show Function.IsPeriodicPt (criticalIter d A.center) i 0 from he)
    rw [A.center_exact.2] at hm;omega
  have h0:(0:ℂ)∈interior (filledJuliaSet d A.center):=by simpa using center_orbit_interior hd hn hPer0 0
  obtain ⟨B⟩:=fatou_basin_disc hd A.center 0 h0
  obtain ⟨I⟩:=actual_internal_center_chart hd hn hPer0 hEx
  obtain ⟨_,_,_,_,hJ⟩:=actual_center_fatou_jordan hd A.center_exact I
  have hUb:Bornology.IsBounded (fatouComponent d A.center 0):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨B'⟩:=actual_basinDisc_closed_of_jordan B hUb hJ
  have hcM:A.center∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ A.center_mem)
  have hμM (μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):A.ψ μ∈multibrotSet d:=
    attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps hμ))
  have hCrit0 (μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):greenPotential d (A.ψ μ) 0=0:=
    greenPotential_zero_of_mem hd (hμM μ hμ)
  obtain ⟨ε,C,sigma,hε,hC,hsigma,hσε,hL41⟩:=UnboundedActualL41.actual_uniform_l41 hd
  obtain ⟨Ψ,hΨ,hEq,hSize,hDer,hGreen⟩:=hL41 n c hc A
  have hOrbD:∀i<n,DifferentiableOn ℂ (fun μ=>orbitPoint d (A.ψ μ) 0 i) (ball 0 1):=
    fun i _=>moving_marked_orbit_holo A.ψ_analytic.differentiableOn (differentiableOn_const 0) i
  have hDistinct:∀ μ∈ball (0:ℂ) 1,InjOn (fun i:ℕ=>orbitPoint d (A.ψ μ) 0 i) (Iio n):=by
    intro μ hμ
    by_cases he:μ=0
    · subst μ;rw [A.ψ_zero]
      have hI:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d A.center) (x:=(0:ℂ))
      rw [A.center_exact.2] at hI
      exact hI
    · have hMu:‖μ‖<1+sigma/(2:ℝ)^2:=(mem_ball_zero_iff.1 hμ).trans (by nlinarith)
      have hh:InjOn (fun i:ℕ=>orbitPoint d (Ψ μ) 0 i) (Iic (2*n)):=
        (hGreen 2 (by norm_num) μ hMu).2 he
      rw [hEq hμ] at hh
      exact hh.mono (fun i hi=>mem_Iic.2 (by have :=mem_Iio.1 hi;omega))
  obtain ⟨M,hM,hRay⟩:=actual_marked_high_ray_motion hd A.ψ_analytic.differentiableOn n 0
    (fun i μ=>orbitPoint d (A.ψ μ) 0 i) hOrbD hDistinct
    (fun μ hμ i _=>by rw [show orbitPoint d (A.ψ μ) 0 i=(criticalIter d (A.ψ μ))^[i] 0 from rfl,
      greenPotential_iterate d hd,hCrit0 μ hμ,mul_zero])
    (fun μ hμ=>(hCrit0 μ hμ).le)
  have hM0 (μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):M.H μ 0=0:=by simpa [orbitPoint] using hM μ hμ 0 hn
  refine ⟨M,B',?_,?_,?_⟩
  · intro μ hμ i hi;simpa [A.ψ_zero] using hM μ hμ i hi
  · intro μ hμ ζ hζ;simpa [A.ψ_zero] using hRay μ hμ ζ hζ
  · intro μ hμ
    have hRay':∀ζ:ℂ,0<ζ.re→M.H μ (logRay d hd A.center ζ)=logRay d hd (A.ψ μ) ζ:=by
      intro ζ hζ;simpa [A.ψ_zero] using hRay μ hμ ζ hζ
    obtain ⟨hK,hU⟩:=actual_exterior_preserving_motion_filled hd hcM (hμM μ hμ) (M.H μ) hRay'
    have hUeq:=hU 0 h0
    rw [hM0 μ hμ] at hUeq
    refine ⟨hUeq,?_⟩
    have hI:(M.H μ) '' interior (filledJuliaSet d A.center)=interior (filledJuliaSet d (A.ψ μ)):=by
      rw [(M.H μ).image_interior,hK]
    have h0':(0:ℂ)∈interior (filledJuliaSet d (A.ψ μ)):=by
      rw [←hI,←hM0 μ hμ];exact mem_image_of_mem _ h0
    have hJ':TauCeti.IsJordanCurve (frontier (fatouComponent d (A.ψ μ) 0)):=by
      rw [←hUeq,←(M.H μ).image_frontier];exact hJ.image_homeomorph (M.H μ)
    have hVb:Bornology.IsBounded (fatouComponent d (A.ψ μ) 0):=
      (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
    obtain ⟨D⟩:=fatou_basin_disc hd (A.ψ μ) 0 h0'
    exact actual_basinDisc_closed_of_jordan D hVb hJ'

end GeneralMultibrot.ActualMotionQuasisymmetry
