/- Actual minimal critical-value attracting basin period. -/
module
public import GeneralMultibrot.CenterBasinChart
public import GeneralMultibrot.ActualFirstReturnLifting
public import GeneralMultibrot.HyperbolicComponents

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ParabolicCriticalBasin
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.AttractingBasinImmediate
set_option maxHeartbeats 1000000

theorem disk_fixed_unique_of_attracting {h:ℂ→ℂ}
    (hh:DifferentiableOn ℂ h (ball 0 1))
    (hm:MapsTo h (ball 0 1) (ball 0 1))
    (h0:h 0=0) (hd:‖deriv h 0‖<1)
    {w:ℂ} (hw:w∈ball (0:ℂ) 1) (hf:h w=w) : w=0 := by
  by_contra hw0
  have hmap : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by rw [h0];exact hm.mono_right ball_subset_closedBall
  have hEq : ‖dslope h 0 w‖=(1:ℝ)/1 := by rw [dslope_of_ne _ hw0,slope_def_field,h0,hf,sub_zero,div_self hw0,norm_one,div_self one_ne_zero]
  have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hh hmap hw hEq
  have hDer : HasDerivAt (fun z : ℂ=>h 0+(z-0) • dslope h 0 w) (dslope h 0 w) 0 := by
    simpa [smul_eq_mul] using ((hasDerivAt_id (0:ℂ)).mul_const (dslope h 0 w)).const_add (h 0)
  have hE : h=ᶠ[𝓝 (0:ℂ)] (fun z=>h 0+(z-0) • dslope h 0 w) :=
    isOpen_ball.eventually_mem (mem_ball_self one_pos) |>.mono he
  have hD' := (hDer.congr_of_eventuallyEq hE).deriv
  rw [←hD',div_one] at hEq
  linarith

/-- The derivative of the actual attracting return in its normalized disk
chart is exactly its physical multiplier. -/
theorem chart_multiplier {U:Set ℂ} (hU:IsOpen U) {a:ℂ}
    (G:BasinDisc U a) {F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F U) (hfix:F a=a) :
    deriv (G.φ∘F∘G.ψ) 0=deriv F a := by
  have ha := G.normφ.base_mem
  have hψ := (G.ψholo.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
  have hφ := (G.normφ.differentiableOn.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hφ' : HasDerivAt G.φ (deriv G.φ a) (G.ψ 0) := by rwa [G.ψ0]
  have hInv := (hφ'.comp 0 hψ).congr_of_eventuallyEq
    (show (fun z:ℂ=>z)=ᶠ[𝓝 0] (G.φ∘G.ψ) from
      (show ∀ᶠ z:ℂ in 𝓝 0,z∈ball 0 1 from ball_mem_nhds _ one_pos).mono fun z hz=>(G.inv.1 hz).symm)
  have he : deriv G.φ a*deriv G.ψ 0=1 := hInv.unique (hasDerivAt_id 0)
  have hD : HasDerivAt F (deriv F a) (G.ψ 0) := by rw [G.ψ0];exact (hF.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hφ'' : HasDerivAt G.φ (deriv G.φ a) ((F∘G.ψ) 0) := by simpa [G.ψ0,hfix] using hφ
  have hR := (hφ''.comp 0 (hD.comp 0 hψ)).deriv
  rw [hR,←mul_assoc,mul_comm (deriv G.φ a) (deriv F a),mul_assoc,he,mul_one]

/-- Actual periodic Fatou component can contain at most one fixed point
of an attracting first or nonminimal return. -/
theorem actual_attracting_return_fixed_unique {d p:ℕ} (hd:2≤d) {c a w:ℂ}
    (hp:0<p) (hfix:(criticalIter d c)^[p] a=a)
    (hm:‖cycleMultiplier d c a p‖<1)
    (hw:w∈fatouComponent d c a)
    (hwFix:(criticalIter d c)^[p] w=w) : w=a := by
  let U := fatouComponent d c a
  let F := (criticalIter d c)^[p]
  have haI := attracting_point_interior_filled hd ⟨hp,hfix⟩ hm
  obtain ⟨G⟩ := fatou_basin_disc hd c a haI
  have hUo : IsOpen U := fatouComponent_isOpen d c a
  have hFfix : F a=a := hfix
  have hF : MapsTo F U U := by
    intro z hz
    have hz' := mem_image_of_mem F hz
    rwa [show F '' U=U from (iterate_image_fatouComponent hd haI p).trans (congrArg (fatouComponent d c) hfix)] at hz'
  let B := G.φ∘F∘G.ψ
  have hBh : DifferentiableOn ℂ B (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hF.comp G.ψbij.mapsTo)
  have hBm : MapsTo B (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  have hB0 : B 0=0 := by change G.φ (F (G.ψ 0))=0;rw [G.ψ0,hFfix,G.normφ.map_base]
  have hBd : ‖deriv B 0‖<1 := by
    rw [show deriv B 0=deriv F a from chart_multiplier hUo G (iterate_holo d c p).differentiableOn hfix,
      show deriv F a=cycleMultiplier d c a p from deriv_iterate_eq_cycleMultiplier _ _ _ _]
    exact hm
  have hBw : B (G.φ w)=G.φ w := by change G.φ (F (G.ψ (G.φ w)))=G.φ w;rw [G.inv.2 hw,show F w=w from hwFix]
  exact G.normφ.injOn hw G.normφ.base_mem
    ((disk_fixed_unique_of_attracting hBh hBm hB0 hBd (G.normφ.mapsTo hw) hBw).trans G.normφ.map_base.symm)

/-- The immediate attracting cycle of an actual unicritical polynomial
contains its unique critical point. -/
theorem actual_attracting_cycle_immediate_critical {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hp:0<p) (hfix:(criticalIter d c)^[p] a=a) (hm:‖cycleMultiplier d c a p‖<1) :
    ∃ i<p,(0:ℂ)∈fatouComponent d c ((criticalIter d c)^[i] a) := by
  classical
  by_contra! hn
  let F := (criticalIter d c)^[p]
  let U := fatouComponent d c a
  have haI := attracting_point_interior_filled hd ⟨hp,hfix⟩ hm
  obtain ⟨B,hBh,hBm,hBL⟩ := exists_inverse_component_iterate hd haI p hn
  rw [hfix] at hBh hBm
  have hFmap : MapsTo F U U := by
    intro z hz
    have hz' := mem_image_of_mem F hz
    rwa [show F '' U=U from (iterate_image_fatouComponent hd haI p).trans (congrArg (fatouComponent d c) hfix)] at hz'
  have hBa : B a=a := by simpa only [hfix] using hBL (mem_connectedComponentIn haI)
  have haU := mem_connectedComponentIn haI
  have hUo : IsOpen U := fatouComponent_isOpen d c a
  have hBd : HasDerivAt B (deriv B a) a := (hBh.differentiableAt (hUo.mem_nhds haU)).hasDerivAt
  have hFd : HasDerivAt F (cycleMultiplier d c a p) a := hasDerivAt_orbitPoint d c a p
  have he : deriv B a*cycleMultiplier d c a p=1 := by
    have h'' : HasDerivAt B (deriv B a) (F a) := by rwa [show F a=a from hfix]
    have hD := h''.comp a hFd
    exact (hD.congr_of_eventuallyEq ((show ∀ᶠ z:ℂ in 𝓝 a,z∈U from hUo.mem_nhds haU).mono fun z hz => (hBL hz).symm)).unique (hasDerivAt_id a)
  have hBig : 1<‖deriv B a‖ := by
    have hnorm := congrArg norm he
    rw [norm_mul,norm_one] at hnorm
    by_contra! hn'
    have hle := mul_le_of_le_one_left (norm_nonneg (cycleMultiplier d c a p)) hn'
    linarith
  obtain ⟨G⟩ := fatou_basin_disc hd c a haI
  let H := G.φ∘B∘G.ψ
  have hHh : DifferentiableOn ℂ H (ball 0 1) := G.normφ.differentiableOn.comp
    (hBh.comp G.ψholo G.ψbij.mapsTo) (hBm.comp G.ψbij.mapsTo)
  have hHm : MapsTo H (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hBm.comp G.ψbij.mapsTo)
  have hH0 : H 0=0 := by change G.φ (B (G.ψ 0))=0;rw [G.ψ0,hBa,G.normφ.map_base]
  have hHd : deriv H 0=deriv B a := chart_multiplier hUo G hBh hBa
  have hm' : MapsTo H (ball 0 1) (closedBall (H 0) 1) := by rw [hH0];exact hHm.mono_right ball_subset_closedBall
  have hBound := Complex.norm_deriv_le_one_of_mapsTo_ball hHh hm' one_pos
  rw [hHd] at hBound
  linarith

/-- The critical-value immediate basin has exactly the period of the
attracting cycle, not a smaller period of components. -/
theorem actual_attracting_criticalValue_period {d p:ℕ} (hd:2≤d) {c b:ℂ}
    (hb:ExactPeriodicPoint d c b p) (hm:‖cycleMultiplier d c b p‖<1) :
    ∃ a∈fatouComponent d c c, ExactPeriodicPoint d c a p ∧
      cycleMultiplier d c a p=cycleMultiplier d c b p ∧
      c∈interior (filledJuliaSet d c) ∧
      (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c ∧
      (∀ j:ℕ,0<j→j<p→(criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c) := by
  let f := criticalIter d c
  obtain ⟨i,hi,hi0⟩ := actual_attracting_cycle_immediate_critical hd hb.periodic.1 hb.periodic.2 hm
  let a := f^[i+1] b
  have haP : PeriodicPointOfPeriod d c a p := hb.periodic.iterate _
  have haExact : ExactPeriodicPoint d c a p := by
    refine ⟨hb.1,?_⟩
    change minimalPeriod f (f^[i+1] b)=p
    rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hb.1 hb.periodic.2),hb.2]
  have haM : cycleMultiplier d c a p=cycleMultiplier d c b p :=
    cycleMultiplier_periodic_shift hb.periodic (i+1)
  have haI := attracting_point_interior_filled hd haP (show ‖cycleMultiplier d c a p‖<1 by rw [haM];exact hm)
  have h0I := connectedComponentIn_subset _ _ hi0
  have hcI : c∈interior (filledJuliaSet d c) := by
    rw [←preimage_interior_filled hd c] at h0I
    change criticalIter d c 0∈interior (filledJuliaSet d c) at h0I
    simpa [criticalIter,zero_pow (by omega:d≠0)] using h0I
  have hiI : f^[i] b∈interior (filledJuliaSet d c) :=
    attracting_point_interior_filled hd (hb.periodic.iterate i)
      ((cycleMultiplier_periodic_shift hb.periodic i).symm ▸ hm)
  have he : fatouComponent d c (f^[i] b)=fatouComponent d c 0 := connectedComponentIn_eq hi0
  have haComp : fatouComponent d c a=fatouComponent d c c := by
    rw [show a=f (f^[i] b) by change f^[i+1] b=f (f^[i] b); exact iterate_succ_apply' f i b,←image_fatouComponent hd hiI,he,image_fatouComponent hd h0I]
    simp [f,criticalIter,zero_pow (by omega:d≠0)]
  have haU : a∈fatouComponent d c c := haComp ▸ mem_connectedComponentIn haI
  have hPer : f^[p] '' fatouComponent d c c=fatouComponent d c c := by
    rw [←haComp,iterate_image_fatouComponent hd haI p,show (criticalIter d c)^[p] a=a from haP.2]
  refine ⟨a,haU,haExact,haM,hcI,hPer,?_⟩
  intro j hj hjp hsmall
  have hw : f^[j] a∈fatouComponent d c a := by
    have h := mem_image_of_mem (f^[j]) (mem_connectedComponentIn haI)
    change f^[j] a∈f^[j] '' fatouComponent d c a at h
    rwa [haComp,show f^[j] '' fatouComponent d c c=fatouComponent d c c from hsmall,←haComp] at h
  have hwFix : f^[p] (f^[j] a)=f^[j] a := (haP.iterate j).2
  have hEq := actual_attracting_return_fixed_unique hd haP.1 haP.2 (haM.symm ▸ hm) hw hwFix
  have hle := (show IsPeriodicPt f j a from hEq).minimalPeriod_le hj
  change minimalPeriod (criticalIter d c) a≤j at hle
  rw [haExact.2] at hle
  omega

end GeneralMultibrot.AttractingBasinImmediate
