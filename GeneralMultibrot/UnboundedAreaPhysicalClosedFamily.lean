/- The critical-value closed conformal chart has true joint parameter
continuity, using the actual Julia/ray motion and the moving attracting
mark (not the critical point). -/
module
public import GeneralMultibrot.UnboundedAreaMovingBaseClosed
public import GeneralMultibrot.MultiplierDiskBasinFamily
public import GeneralMultibrot.ActualHyperbolicPhaseGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.CriticalValueBasinMotion
open GeneralMultibrot.MultiplierDiskBasinFamily GeneralMultibrot.UnboundedAreaMovingBaseClosed
open GeneralMultibrot.SatelliteMovingClosedChart
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualOrbitHighRayMotion
namespace GeneralMultibrot.UnboundedAreaPhysicalClosedFamily
set_option maxHeartbeats 2200000

/-- Genuine closed critical-value basin family, normalized by the given
physical Family's open Riemann maps. All phases are matched to actual motion. -/
theorem actual_critical_value_closed_family {d n:ℕ}(hd:2≤d)(hn:1<n){c:ℂ}
    (A:HyperbolicMultiplierChart d n c)
    (F:CriticalValueBlaschkeMotion.Family d n (H d c)):
    ∃ B:∀s:D,ClosedBasinDisc (fatouComponent d (parameter A s) (parameter A s)) (F.a (parameter A s)),
      (∀s,(B s).toBasinDisc=F.G (parameter A s))∧
      Continuous (fun p:D × closedBall (0:ℂ) 1=>(B p.1).Ψ p.2)∧
      ∃ M:Motion,(∀s:D,∀ζ,0<ζ.re→M.H s (logRay d hd A.center ζ)=logRay d hd (parameter A s) ζ)∧
        (∀s:D,M.H s '' fatouComponent d A.center A.center=fatouComponent d (parameter A s) (parameter A s))∧
        ∀s:D,M.H s A.center=F.a (parameter A s):=by
  obtain ⟨Z,M,hZa,hZ0,hPer,hMark,hRay⟩:=actual_hyperbolic_cycle_ray_motion hd A
  have hAttr:=center_branch_contains_critical hd A Z hZa hZ0 hPer
  have hCenter:orbitPoint d A.center 0 1=A.center:=by simp [orbitPoint,criticalIter,zero_pow (by omega:d≠0)]
  have hCI:A.center∈interior (filledJuliaSet d A.center):=by
    have hInt:orbitPoint d A.center 0 1∈interior (filledJuliaSet d A.center):=
      center_orbit_interior hd A.center_exact.1 A.center_exact.periodic.2 1
    rwa [hCenter] at hInt
  have hJ:TauCeti.IsJordanCurve (frontier (fatouComponent d A.center A.center)):=by
    have hh:=center_phase_jordan_curves hd A.center_exact 1 hn
    change TauCeti.IsJordanCurve (frontier (fatouComponent d A.center (orbitPoint d A.center 0 1))) at hh
    simpa only [hCenter] using hh
  have hcM:A.center∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ A.center_mem)
  have hA0(s:D):F.a (parameter A s)=orbitPoint d (parameter A s) (Z s) 1:=by
    let x:ℂ:=parameter A s
    let b:=orbitPoint d x (Z s) 1
    have hB:ExactPeriodicPoint d x b n:=exact_periodic_shift (hPer s s.2) 1
    have hM:‖cycleMultiplier d x b n‖<1:=by
      dsimp [x,b,parameter]
      rw [cycleMultiplier_periodic_shift (hPer s s.2).periodic]
      exact (hAttr s s.2).1
    have hZI:Z s∈interior (filledJuliaSet d x):=ActualPeriodicParameterLanding.attracting_point_interior_filled hd (hPer s s.2).periodic (hAttr s s.2).1
    have h0I:(0:ℂ)∈interior (filledJuliaSet d x):=connectedComponentIn_subset _ _ (hAttr s s.2).2
    have he:fatouComponent d x (Z s)=fatouComponent d x 0:=connectedComponentIn_eq (hAttr s s.2).2
    have hComp:fatouComponent d x b=fatouComponent d x x:=by
      have hb: b=criticalIter d x (Z s):=by simp [b,orbitPoint]
      rw [hb,←image_fatouComponent hd hZI,he,image_fatouComponent hd h0I]
      congr 1 <;> simp [criticalIter,zero_pow (by omega:d≠0)]
    exact actual_attracting_return_fixed_unique hd hB.1 hB.periodic.2 hM
      (hComp.symm ▸ (F.a_spec (parameter A s)).1) (F.a_spec (parameter A s)).2.1.periodic.2
  have hMoved(s:D):M.H s A.center=F.a (parameter A s):=by
    rw [hA0 s]
    simpa only [hCenter,parameter] using hMark s s.2 1 hn
  -- retain the actual marked label and full moving domains
  have hDom(s:D):M.H s '' fatouComponent d A.center A.center=fatouComponent d (parameter A s) (parameter A s):=by
    have hSM: (parameter A s:ℂ)∈multibrotSet d:=
      attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps s.2))
    obtain ⟨_,hEq⟩:=actual_exterior_preserving_motion_filled hd hcM hSM (M.H s) (hRay s s.2)
    rw [hEq A.center hCI,hMoved s]
    exact (connectedComponentIn_eq (F.a_spec (parameter A s)).1).symm
  let U:D→Set ℂ:=fun s=>fatouComponent d (parameter A s) (parameter A s)
  have hUb(s:D):Bornology.IsBounded (U s):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  have hJ'(s:D):TauCeti.IsJordanCurve (frontier (U s)):=by
    change TauCeti.IsJordanCurve (frontier (fatouComponent d (parameter A s) (parameter A s)))
    rw [←hDom s,←(M.H s).image_frontier]
    exact hJ.image_homeomorph (M.H s)
  -- Choose continuous closed extension of this very normalized open chart.
  have hB(s:D):∃ B:ClosedBasinDisc (U s) (F.a (parameter A s)),B.toBasinDisc=F.G (parameter A s):=by
    let G:=F.G (parameter A s)
    have hImg:G.ψ '' ball 0 1=U s:=G.ψbij.image_eq
    haveI:LocallyConnectedSpace (frontier (G.ψ '' ball 0 1)):=hImg.symm ▸ (hJ' s).locallyConnectedSpace
    obtain ⟨Ψ,hc,he⟩:=TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
      G.ψholo G.ψbij.injOn (hImg.symm ▸ hUb s)
    have hi:=TauCeti.injOn_closedBall_of_isJordanCurve_frontier G.ψholo G.ψbij.injOn
      (hImg.symm ▸ hUb s) (hImg.symm ▸ hJ' s) hc he
    have hc':ContinuousOn Ψ (closure (ball (0:ℂ) 1)):=by rwa [closure_ball _ one_ne_zero]
    have hIm:=TauCeti.image_closure_eq_closure_image isBounded_ball hc' he
    rw [hImg,closure_ball _ one_ne_zero] at hIm
    exact ⟨⟨G,Ψ,he,hc,⟨hIm ▸ mapsTo_image _ _,hi,hIm ▸ surjOn_image _ _⟩⟩,rfl⟩
  choose B hB using hB
  have hOpen:Continuous (fun p:D × ball (0:ℂ) 1=>(B p.1).Ψ p.2):=by
    apply continuous_iff_continuousAt.2
    intro p
    let u:D × ball (0:ℂ) 1→H d c:=fun q=>parameter A q.1
    let v:D × ball (0:ℂ) 1→ℂ:=fun q=>q.2
    have hU:Continuous u:=(parameter_continuous A).comp continuous_fst
    have hV:Continuous v:=continuous_subtype_val.comp continuous_snd
    have hTU:=hU.tendsto p
    have hTV:Tendsto v (𝓝 p) (𝓝[ball (0:ℂ) 1] (v p)):=
      tendsto_nhdsWithin_iff.2 ⟨hV.tendsto p,Filter.Eventually.of_forall fun q=>q.2.2⟩
    have hLoc:TendstoLocallyUniformlyOn (fun q=>(F.G (u q)).ψ) (F.G (u p)).ψ (𝓝 p) (ball 0 1):=by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      have hL0:=Metric.tendstoLocallyUniformlyOn_iff.1 (F.chart_motion hd (u p)).1
      intro ε hε w hw
      obtain ⟨V,hV,hB⟩:=hL0 ε hε w hw
      exact ⟨V,hV,hTU.eventually hB⟩
    have hL:=hLoc.tendsto_comp ((F.G (u p)).ψholo.continuousOn _ p.2.2) p.2.2 hTV
    have hEq(q:D × ball (0:ℂ) 1):(B q.1).Ψ q.2=(F.G (u q)).ψ (v q):=by
      rw [(B q.1).eqOpen q.2.2]
      change (B q.1).toBasinDisc.ψ q.2=_
      rw [hB q.1] <;> rfl
    change Tendsto (fun q:D × ball (0:ℂ) 1=>(B q.1).Ψ q.2) (𝓝 p) (𝓝 ((B p.1).Ψ p.2))
    simpa only [hEq] using hL
  have hClosed:=actual_moving_base_closed_chart_joint M continuous_subtype_val (fun s:D=>mem_ball_zero_iff.1 s.2)
    hDom hMoved (fun s=>fatouComponent_isOpen _ _ _) hUb B (fun s=>(B s).jordan)
    (fun s=>closed_chart_open_bij (B s))
    (fun s=>((B s).eqOpen (mem_ball_self one_pos)).trans (B s).ψ0) hOpen
  exact ⟨B,hB,hClosed,M,(fun s=>hRay s s.2),hDom,hMoved⟩
end GeneralMultibrot.UnboundedAreaPhysicalClosedFamily
