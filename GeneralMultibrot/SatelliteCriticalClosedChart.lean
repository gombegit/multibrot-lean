/- SPDX-License-Identifier: Apache-2.0
Actual moving closed critical-centered charts. A disk chart with the
true critical point 0 agrees with the moving physical half-plane
chart on the open disk by an exact rotation. Rebased physical
holomorphic motion yields closed-chart continuity. -/
module
public import GeneralMultibrot.SatelliteMovingClosedChart
public import GeneralMultibrot.ActualCriticalPrefixBasinMotion
public import GeneralMultibrot.SatelliteTwoCoordsCover

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.SatelliteMovingClosedChart GeneralMultibrot.Slod
namespace GeneralMultibrot.SatelliteCriticalClosedChart
noncomputable section
set_option maxHeartbeats 2000000

theorem critical_closed_of_conf {U:Set ℂ}{Φ:ℂ→ℂ}
    (A:Conf Φ U) (hΦ0:Φ I=0) (B:ClosedBasinDisc U 0):
    ∃ Ξ:ℂ→ℂ,JordanChart Ξ ∧ BijOn Ξ (closedBall 0 1) (closure U) ∧
      BijOn Ξ (ball 0 1) U ∧ ∀ w∈ball (0:ℂ) 1,Ξ w=Φ (cay w) := by
  let g:ℂ→ℂ:=fun w=>B.φ (Φ (cay w))
  let k:ℂ→ℂ:=fun w=>chi (Conf.inv Φ (B.ψ w))
  have hgD:DifferentiableOn ℂ g (ball 0 1):=
    B.normφ.differentiableOn.comp (A.diff.comp cay_diff (fun _ hw=>cay_mem hw))
      (fun w hw=>A.mem (cay_mem hw))
  have hkD:DifferentiableOn ℂ k (ball 0 1):=
    chi_diff.comp (A.inv_diff.comp B.ψholo B.ψbij.mapsTo) (fun w hw=>A.inv_mem (B.ψbij.mapsTo hw))
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=fun w hw=>B.normφ.mapsTo (A.mem (cay_mem hw))
  have hkm:MapsTo k (ball 0 1) (ball 0 1):=fun w hw=>chi_mem (A.inv_mem (B.ψbij.mapsTo hw))
  have hkg (w:ℂ)(hw:w∈ball (0:ℂ) 1):k (g w)=w:=by
    dsimp [k,g]
    rw [B.inv.2 (A.mem (cay_mem hw)),A.inv_map (cay_mem hw),chi_cay hw]
  have hgk (w:ℂ)(hw:w∈ball (0:ℂ) 1):g (k w)=w:=by
    dsimp [k,g]
    rw [cay_chi (A.inv_mem (B.ψbij.mapsTo hw)),A.map_inv (B.ψbij.mapsTo hw),B.inv.1 hw]
  have hg0:g 0=0:=by dsimp [g];rw [cay_zero,hΦ0,B.normφ.map_base]
  have hAut:GeneralMultibrot.UnboundedA2.Aut g k:=⟨hgD,hgm,hkD,hkm,hkg,hgk⟩
  obtain ⟨ω,hω,hRot⟩:=hAut.formula
  have hgRot (w:ℂ)(hw:w∈ball (0:ℂ) 1):g w=ω*w:=by simpa [hg0] using hRot w hw
  let Ξ:ℂ→ℂ:=fun w=>B.Ψ (ω*w)
  have hω0:ω≠0:=norm_ne_zero_iff.mp (by rw [hω];norm_num)
  have hM:MapsTo (fun w:ℂ=>ω*w) (closedBall 0 1) (closedBall 0 1):=by
    intro w hw;rw [mem_closedBall_zero_iff,norm_mul,hω,one_mul];exact mem_closedBall_zero_iff.1 hw
  have hMo:MapsTo (fun w:ℂ=>ω*w) (ball 0 1) (ball 0 1):=by
    intro w hw;rw [mem_ball_zero_iff,norm_mul,hω,one_mul];exact mem_ball_zero_iff.1 hw
  have hBi:BijOn (fun w:ℂ=>ω*w) (closedBall 0 1) (closedBall 0 1):=by
    refine ⟨hM,(fun x _ y _ he=>mul_left_cancel₀ hω0 he),?_⟩
    intro y hy
    refine ⟨y/ω,?_,by field_simp [hω0]⟩
    rw [mem_closedBall_zero_iff,norm_div,hω,div_one];exact mem_closedBall_zero_iff.1 hy
  have hBio:BijOn (fun w:ℂ=>ω*w) (ball 0 1) (ball 0 1):=by
    refine ⟨hMo,(fun x _ y _ he=>mul_left_cancel₀ hω0 he),?_⟩
    intro y hy
    refine ⟨y/ω,?_,by field_simp [hω0]⟩
    rw [mem_ball_zero_iff,norm_div,hω,div_one];exact mem_ball_zero_iff.1 hy
  have hEq(w:ℂ)(hw:w∈ball (0:ℂ) 1):Ξ w=Φ (cay w):=by
    change B.Ψ (ω*w)=Φ (cay w)
    rw [B.eqOpen (hMo hw)]
    change B.ψ (ω*w)=Φ (cay w)
    rw [←hgRot w hw]
    exact B.inv.2 (A.mem (cay_mem hw))
  have hCJ:JordanChart Ξ:=
    ⟨B.cont.comp (by fun_prop) hM,B.bij.injOn.comp hBi.injOn hM,
      ((B.ψholo.comp (by fun_prop) hMo).congr fun w hw=>B.eqOpen (hMo hw))⟩
  exact ⟨Ξ,hCJ,B.bij.comp hBi,(closed_chart_open_bij B).comp hBio,hEq⟩

/-- Entire actual moving critical-coordinate chart with genuine closed
disk boundary. The parameter is any continuous slice within a true
hyperbolic component. -/
theorem actual_component_closed_critical_chart {α:Type*} [TopologicalSpace α] {d n:ℕ}
    (hd:2≤d){c:ℂ}(hc:c∈attractingPeriodLocus d n)
    (A:HyperbolicMultiplierChart d n c){μ:α→ℂ}(hμ:Continuous μ)
    (hMem:∀ s,μ s∈ball (0:ℂ) 1)
    {Φ:α→ℂ→ℂ}
    (hΦ:∀ s,Conf (Φ s) (fatouComponent d (A.ψ (μ s)) 0))
    (hΦ0:∀ s,Φ s I=0)
    (hJoint:Continuous (fun p:α × Hp=>Φ p.1 p.2)):
    ∃ Ξ:α→ℂ→ℂ,
      Continuous (fun p:α × closedBall (0:ℂ) 1=>Ξ p.1 p.2) ∧
      (∀ s,JordanChart (Ξ s) ∧
        BijOn (Ξ s) (closedBall 0 1) (closure (fatouComponent d (A.ψ (μ s)) 0)) ∧
        BijOn (Ξ s) (ball 0 1) (fatouComponent d (A.ψ (μ s)) 0)) ∧
      ∀ s,∀ v∈Hp,Ξ s (chi v)=Φ s v := by
  obtain ⟨M,B₀,hM,_,hData⟩:=actual_critical_prefix_basin_motion hd hc A
  let U₀:=fatouComponent d A.center 0
  let U:α→Set ℂ:=fun s=>fatouComponent d (A.ψ (μ s)) 0
  have hImage(s:α):M.H (μ s) '' U₀=U s:=(hData _ (hMem s)).1
  have hMark(s:α):M.H (μ s) 0=0:=by
    simpa [orbitPoint] using hM _ (hMem s) 0 A.center_exact.1
  let B:∀s,ClosedBasinDisc (U s) 0:=fun s=>Classical.choice (hData _ (hMem s)).2
  have hUo(s:α):IsOpen (U s):=fatouComponent_isOpen _ _ _
  have hUb(s:α):Bornology.IsBounded (U s):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  choose Ξ hJ hBi hBio hEq using fun s=>critical_closed_of_conf (hΦ s) (hΦ0 s) (B s)
  have hBase(s:α):Ξ s 0=0:=by rw [hEq s 0 (mem_ball_self one_pos),cay_zero,hΦ0]
  have hOpen:Continuous (fun p:α × ball (0:ℂ) 1=>Ξ p.1 p.2):=by
    have hc:Continuous (fun w:ball (0:ℂ) 1=>(⟨cay w.val,cay_mem w.2⟩:Hp)):=
      ((cay_diff.continuousOn).domRestrict).subtype_mk _
    exact (hJoint.comp (continuous_fst.prodMk (hc.comp continuous_snd))).congr
      (fun p=>(hEq p.1 p.2.val p.2.2).symm)
  have hClosed:=actual_closed_chart_joint M hμ (fun s=>mem_ball_zero_iff.1 (hMem s)) hImage hMark
    hUo hUb B hJ hBio hBase hOpen
  refine ⟨Ξ,hClosed,fun s=>⟨hJ s,hBi s,hBio s⟩,?_⟩
  intro s v hv
  rw [hEq s _ (chi_mem hv),cay_chi hv]

end
end GeneralMultibrot.SatelliteCriticalClosedChart
