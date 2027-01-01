/- Preserve the actual periodic-mark certificate along the verified
physical Stage B path, enabling exact matching to the normalized
return chart of Stage C. -/
module
public import GeneralMultibrot.ActualHyperbolicStageB
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinJordan
open GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.Slod GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1900000
theorem actual_hyperbolic_closed_basin_motion_complete {d n:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d n c):
    ∃ Z:ℂ→ℂ,∃ M:Motion,∃ B:ClosedBasinDisc (fatouComponent d A.center 0) 0,
      AnalyticOnNhd ℂ Z (ball 0 1)∧Z 0=0∧
      (∀ μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n)∧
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
  refine ⟨Z,M,B',hZ,hZ0,hPer,hZmark,hMarks,hRay,?_⟩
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


theorem actual_hyperbolic_stage_B_fixed :
    ∃ C:ℝ,2≤C∧∃ e:ℕ,∀ {d n:ℕ}(hd:2≤d){c:ℂ}
      (A:HyperbolicMultiplierChart d n c),
      ∃ Z:ℂ→ℂ,∃ M:Motion,∃ B:ClosedBasinDisc (fatouComponent d A.center 0) 0,
      AnalyticOnNhd ℂ Z (ball 0 1)∧Z 0=0∧
      (∀ μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n)∧
      ∀ (u:ℂ)(hu:‖u‖=1)(y:ℂ)(R:Path (B.Ψ u) y)
        (ζ:unitInterval→ℂ),
        (∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd A.center (ζ t))→
        (∀ t,R t∉cycleMarkSet d A.center 0 n)→
        ∀ (ξ:ℂ),‖ξ‖=1→∀ r:ℝ,0≤r → r<1 →∀ ℓ:ℝ,0≤ℓ→
        Short (cycleMarkSet d A.center 0 n)ᶜ (ed (cycleMarkSet d A.center 0 n))
          ((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) ℓ→
      ∃ G:BasinRayFrame,
        G.z=Z ((r:ℂ)*ξ)∧G.U=fatouComponent d (A.ψ ((r:ℂ)*ξ)) (Z ((r:ℂ)*ξ))∧
        G.E=cycleMarkSet d (A.ψ ((r:ℂ)*ξ)) (Z ((r:ℂ)*ξ)) n∧
        (∀ t:unitInterval,0<t→G.R t=logRay d hd (A.ψ ((r:ℂ)*ξ)) (ζ t))∧
        Short G.Eᶜ (ed G.E) G.path (C*(1/(1-r))^e*(1+ℓ)):=by
  obtain ⟨C,hC,e,hPoly⟩:=actual_basin_radial_frame_polynomial
  refine ⟨C,hC,e,?_⟩
  intro d n hd c A
  obtain ⟨Z,M,B,hZa,hZa0,hPer,hZ,hMark,hRay,hD⟩:=actual_hyperbolic_closed_basin_motion_complete hd A
  refine ⟨Z,M,B,hZa,hZa0,hPer,?_⟩
  intro u hu y R ζ hR hAvoid ξ hξ r hr hr1 ℓ hℓ hShort
  have hUb:Bornology.IsBounded (fatouComponent d A.center 0):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  have hUn:(fatouComponent d A.center 0)ᶜ.Nonempty:=by
    by_contra! h
    have he:fatouComponent d A.center 0=univ:=by simpa using h
    exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  obtain ⟨hME,hOnly⟩:=center_closed_chart_only_mark hd A.center_exact B
  let F:BasinRayFrame:=⟨fatouComponent d A.center 0,0,B,fatouComponent_isOpen _ _ _,
    hUn,cycleMarkSet d A.center 0 n,cycleMarkSet_finite _ _ _ _,hME,hOnly,u,hu,y,R,hAvoid⟩
  let N:=rotateMotion M ξ hξ
  have hMu(a:ℝ)(ha:a∈Icc (0:ℝ) r):((a:ℂ)*ξ)∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_of_nonneg ha.1]
    exact ha.2.trans_lt hr1
  have hD' : ∀ a∈Icc (0:ℝ) r,Nonempty (ClosedBasinDisc (N.H a '' F.U) (N.H a F.z)):=by
    intro a ha
    obtain ⟨hF,hNon⟩:=hD _ (hMu a ha)
    change Nonempty (ClosedBasinDisc (M.H ((a:ℂ)*ξ) '' fatouComponent d A.center 0) (M.H ((a:ℂ)*ξ) 0))
    rw [hF,hZ _ (hMu a ha)]
    exact hNon
  obtain ⟨G,hG0,hG⟩:=actual_radial_basin_family_exists N hr hr1 F hD'
  have hFinal:=hPoly N r hr hr1 F G hG0 hG ℓ hℓ hShort
  have hStep:=hG r ⟨hr,le_rfl⟩
  have hGz:(G r).z=Z ((r:ℂ)*ξ):=by
    rw [←closedDisc_zero (G r).D,←hStep.mark,closedDisc_zero]
    exact hZ _ (hMu r ⟨hr,le_rfl⟩)
  refine ⟨G r,hGz,?_,?_,?_,hFinal⟩
  · rw [←hStep.domain]
    exact (hD _ (hMu r ⟨hr,le_rfl⟩)).1
  · rw [←hStep.marks]
    exact center_cycleMarkSet_motion _ (hMark _ (hMu r ⟨hr,le_rfl⟩))
  · intro t ht
    rw [hStep.ray,(hR t ht).2]
    exact hRay _ (hMu r ⟨hr,le_rfl⟩) _ (hR t ht).1


end GeneralMultibrot.ActualMotionQuasisymmetry
