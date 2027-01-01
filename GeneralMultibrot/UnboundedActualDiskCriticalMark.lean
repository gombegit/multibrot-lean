/- An actual critical-basin phase stays the critical phase through the true disk. -/
module
public import GeneralMultibrot.UnboundedActualCenterLabelShift
public import GeneralMultibrot.AttractingBasinKernelContinuity
public import GeneralMultibrot.ActualPeriodicParameterLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualDiskCriticalMark
open AttractingBasinKernelContinuity AttractingBasinKernelInterior ActualPeriodicParameterLanding FatouComponentCover AttractingBasinImmediate
open UnboundedCenterOmission UnboundedActualCycLabels
set_option maxHeartbeats 2000000

theorem actual_disk_mark_attracting {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {O : ℂ→ℂ} (hO : AnalyticOnNhd ℂ O (ball 0 1))
    (hOm : ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ζ) (O ζ) n)
    {r : ℂ} (hr : r∈ball (0:ℂ) 1) (hrA : ‖cycleMultiplier d (A.ψ r) (O r) n‖<1) :
    ∀ ζ∈ball (0:ℂ) 1,‖cycleMultiplier d (A.ψ ζ) (O ζ) n‖<1 := by
  let L := fun ζ=>‖cycleMultiplier d (A.ψ ζ) (O ζ) n‖
  have hL : ContinuousOn L (ball 0 1) := (continuous_cycleMultiplier_joint d n).continuousOn.comp
    (A.ψ_analytic.continuousOn.prodMk hO.continuousOn) (mapsTo_univ _ _) |>.norm
  have hLne : ∀ ζ∈ball (0:ℂ) 1,L ζ≠1 := fun ζ hζ=>
    no_unit_multiplier_on_hyperbolic hd (connectedComponentIn_subset _ _ (A.ψ_maps hζ)) (hOm ζ hζ).periodic
  intro ζ hζ
  by_contra! hζN
  have hpre := (isPreconnected_ball.image L hL).ordConnected
  obtain ⟨w,hw,hwL⟩ := hpre.out (mem_image_of_mem L hr) (mem_image_of_mem L hζ) ⟨hrA.le,hζN⟩
  exact hLne w hw hwL

theorem actual_disk_critical_mark_zero {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {O : ℂ→ℂ} (hO : AnalyticOnNhd ℂ O (ball 0 1))
    (hOm : ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ζ) (O ζ) n)
    {r : ℂ} (hr : r∈ball (0:ℂ) 1) (hrA : ‖cycleMultiplier d (A.ψ r) (O r) n‖<1)
    (hrCrit : (0:ℂ)∈fatouComponent d (A.ψ r) (O r)) : O 0=0 := by
  let U := ball (0:ℂ) 1
  let a : U→ℂ := fun ζ=>A.ψ ζ
  let w : Fin n→U→ℂ := fun i ζ=>orbitPoint d (a ζ) (O ζ) i.val
  have hμO := actual_disk_mark_attracting hd A hO hOm hr hrA
  have hμ : ∀ i ζ,‖cycleMultiplier d (a ζ) (w i ζ) n‖<1 := by
    intro i ζ
    unfold w
    rw [cycleMultiplier_periodic_shift (hOm ζ ζ.2).periodic]
    exact hμO ζ ζ.2
  have hn : 0<n := A.center_exact.1
  have hfix : ∀ i ζ,PeriodicPointOfPeriod d (a ζ) (w i ζ) n := fun i ζ=>(hOm ζ ζ.2).periodic.iterate i.val
  have hex : ∀ ζ : U,∃ i : Fin n,(0:ℂ)∈fatouComponent d (a ζ) (w i ζ) := by
    intro ζ
    obtain ⟨i,hi,h0⟩ := actual_attracting_cycle_immediate_critical hd hn (hOm ζ ζ.2).periodic.2 (hμO ζ ζ.2)
    exact ⟨⟨i,hi⟩,h0⟩
  have hUniq : ∀ ζ : U,∀ i j : Fin n,(0:ℂ)∈fatouComponent d (a ζ) (w i ζ)→
      (0:ℂ)∈fatouComponent d (a ζ) (w j ζ)→i=j := by
    intro ζ i j hi hj
    have hiEq : fatouComponent d (a ζ) 0=fatouComponent d (a ζ) (w i ζ) := (connectedComponentIn_eq hi).symm
    have hjEq : fatouComponent d (a ζ) 0=fatouComponent d (a ζ) (w j ζ) := (connectedComponentIn_eq hj).symm
    have hjIn : w j ζ∈fatouComponent d (a ζ) (w j ζ) := mem_connectedComponentIn (attracting_point_interior_filled hd (hfix j ζ) (hμ j ζ))
    have he := actual_attracting_return_fixed_unique hd hn (hfix i ζ).2 (hμ i ζ)
      ((hiEq.symm.trans hjEq).symm ▸ hjIn) (hfix j ζ).2
    have hi' : i.val<minimalPeriod (criticalIter d (a ζ)) (O ζ) := by rw [(hOm ζ ζ.2).2];exact i.isLt
    have hj' : j.val<minimalPeriod (criticalIter d (a ζ)) (O ζ) := by rw [(hOm ζ ζ.2).2];exact j.isLt
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod hj' hi').1 he).symm
  choose i₀ hi₀ using hex
  have ha : Continuous a := continuousOn_iff_continuous_domRestrict.1 A.ψ_analytic.continuousOn
  have hOc : Continuous (fun ζ : U=>O ζ) := continuousOn_iff_continuous_domRestrict.1 hO.continuousOn
  have hWc : ∀ i,Continuous (w i) := fun i=>(continuous_orbitPoint_joint d i.val).comp (ha.prodMk hOc)
  have hLoc : IsLocallyConstant i₀ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ζ
    let i := i₀ ζ
    obtain ⟨r,hr,hKern⟩ := attracting_component_kernel_local hd (hfix i ζ) (hμ i ζ) (ha.tendsto ζ) ((hWc i).tendsto ζ) 0 (hi₀ ζ)
    filter_upwards [hKern] with ζ' hζ'
    exact hUniq ζ' (i₀ ζ') i (hi₀ ζ') (hζ' (mem_ball_self hr))
  let r₀ : U := ⟨r,hr⟩
  let z₀ : U := ⟨0,mem_ball_self one_pos⟩
  let j₀ : Fin n := ⟨0,hn⟩
  have h0r : i₀ r₀=j₀ := hUniq r₀ _ _ (hi₀ r₀) (by simpa [w,a,j₀,r₀] using hrCrit)
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 isPreconnected_ball
  have h0z : i₀ z₀=j₀ := (hLoc.apply_eq_of_preconnectedSpace z₀ r₀).trans h0r
  have hIn : (0:ℂ)∈fatouComponent d (A.ψ 0) (O 0) := by
    have h := hi₀ z₀
    rw [h0z] at h
    simpa [w,a,z₀,j₀] using h
  have hCenter : orbitPoint d (A.ψ 0) 0 n=0 := by rw [A.ψ_zero];exact A.center_exact.periodic.2
  have hh := actual_attracting_return_fixed_unique hd hn (hOm 0 z₀.2).periodic.2 (hμO 0 z₀.2) hIn hCenter
  exact hh.symm

end GeneralMultibrot.UnboundedActualDiskCriticalMark
