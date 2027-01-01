/-
Actual hyperbolic component existence at each nonrepelling exact phase and at each
primitive satellite multiplier. This gives the converse to boundary attachment.
-/
module

public import GeneralMultibrot.HyperbolicBoundaryAttachment
public import GeneralMultibrot.SatelliteChildPeriod

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot
open GeneralMultibrot.LocalPeriodicMultiplier GeneralMultibrot.ParabolicMultiplicity

/-- A continuous path into one exact-period attracting locus gives an actual component
of that same period with the endpoint in its closure. -/
theorem closure_exact_component_of_path {d p : ℕ} {c : ℂ} {P : ℝ→ℂ} {ε : ℝ}
    (hε : 0<ε) (hP0 : P 0=c) (hP : ContinuousOn P (Icc 0 ε))
    (hattr : ∀ t∈Ioc 0 ε,P t∈attractingPeriodLocus d p) :
    ∃ a∈attractingPeriodLocus d p,c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  let a := P ε
  have ha : a∈attractingPeriodLocus d p := hattr ε ⟨hε,le_rfl⟩
  let S := P '' Ioc 0 ε
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ (hP.mono Ioc_subset_Icc_self)
  have haS : a∈S := ⟨ε,⟨hε,le_rfl⟩,rfl⟩
  have hSM : S⊆hyperbolicLocus d := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨w,hw,hμ⟩ := hattr t ht
    exact ⟨p,w,hw.periodic,hμ⟩
  have hsub := hS.subset_connectedComponentIn haS hSM
  refine ⟨a,ha,closure_mono hsub ?_⟩
  have hlim : Tendsto P (𝓝[Ioc (0:ℝ) ε] 0) (𝓝 c) := by
    rw [← hP0]
    exact (hP 0 ⟨le_rfl,hε.le⟩).mono Ioc_subset_Icc_self
  have hcl : (0:ℝ)∈closure (Ioc 0 ε) := by rw [closure_Ioc hε.ne];exact left_mem_Icc.2 hε.le
  have : (𝓝[Ioc (0:ℝ) ε] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨t,ht,rfl⟩

/-- Every actual exact nonrepelling p-cycle lies in the closure of a component of exact
period p, not just an unspecified attracting component. -/
theorem nonrepelling_exact_in_same_period_component_closure {d p : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hm : ‖cycleMultiplier d c z p‖≤1) :
    ∃ a∈attractingPeriodLocus d p,c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  by_cases ha : ‖cycleMultiplier d c z p‖<1
  · have hc : c∈hyperbolicLocus d := ⟨p,z,hz.periodic,ha⟩
    exact ⟨c,⟨z,hz,ha⟩,subset_closure (mem_connectedComponentIn hc)⟩
  have hu : ‖cycleMultiplier d c z p‖=1 := le_antisymm hm (le_of_not_gt ha)
  have hm0 : cycleMultiplier d c z p≠0 := norm_ne_zero_iff.1 (by rw [hu];norm_num)
  by_cases hm1 : cycleMultiplier d c z p=1
  · obtain ⟨χ,hχ0,hχ,hfix⟩ := NonrepellingClosure.exists_analytic_parameter_branch_of_transverse hz.periodic.2
      (LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm1)
    let g : ℂ→ℂ := fun w=>cycleMultiplier d (χ w) w p
    have hg : AnalyticAt ℂ g z := AnalyticAt.comp (f:=fun w=>(χ w,w))
      (analyticAt_cycleMultiplier_joint d p (χ z,z)) (hχ.prod analyticAt_id)
    have hgd := parabolic_branch_multiplier_deriv_ne_zero hd hz hm1 hχ0 hχ hfix
    have hnc : ¬∀ᶠ w in 𝓝 z,g w=g z := by
      intro he
      apply hgd
      have he' : g =ᶠ[𝓝 z] (fun _=>g z) := he
      simpa using he'.deriv_eq
    have hgun : ‖g z‖=1 := by simpa [g,hχ0] using hu
    have hχlim : Tendsto χ (𝓝 z) (𝓝 c) := by rw [← hχ0];exact hχ.continuousAt.tendsto
    have hexact := exact_period_eventually hz hχlim tendsto_id hfix
    let V := {w : ℂ | ExactPeriodicPoint d (χ w) w p ∧ AnalyticAt ℂ χ w}
    have hV : V∈𝓝 z := inter_mem hexact hχ.eventually_analyticAt
    obtain ⟨ε,hε,P,hP0,hP,hpath⟩ := NonrepellingClosure.analytic_germ_inward_path hg hnc hgun hV
    let Q := χ ∘ P
    have hQ0 : Q 0=c := by simp [Q,hP0,hχ0]
    have hPV : MapsTo P (Icc 0 ε) V := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with he|he
      · rw [← he,hP0];exact Filter.Eventually.self_of_nhds (show ∀ᶠ w in 𝓝 z,w∈V from hV)
      · exact (hpath t ⟨he,ht.2⟩).1
    have hχc : ContinuousOn χ V := fun w hw=>hw.2.continuousAt.continuousWithinAt
    exact closure_exact_component_of_path hε hQ0 (hχc.comp hP hPV)
      (fun t ht=>⟨P t,(hpath t ht).1.1,(hpath t ht).2⟩)
  · obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
    let g : ℂ→ℂ := fun t=>cycleMultiplier d t (ψ t) p
    have hg : AnalyticAt ℂ g c := analyticAt_branch_multiplier hψ
    have hgd := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hψ0 hψ hfix hm0 hm1 hm
    have hnc : ¬∀ᶠ t in 𝓝 c,g t=g c := by
      intro he;apply hgd
      have he' : g =ᶠ[𝓝 c] (fun _=>g c) := he
      simpa using he'.deriv_eq
    have hgun : ‖g c‖=1 := by simpa [g,hψ0] using hu
    have hψlim : Tendsto ψ (𝓝 c) (𝓝 z) := by rw [← hψ0];exact hψ.continuousAt.tendsto
    have hexact := exact_period_eventually hz tendsto_id hψlim hfix
    obtain ⟨ε,hε,P,hP0,hP,hpath⟩ := NonrepellingClosure.analytic_germ_inward_path hg hnc hgun hexact
    exact closure_exact_component_of_path hε hP0 hP (fun t ht=>⟨ψ (P t),(hpath t ht).1,(hpath t ht).2⟩)

/-- Every primitive q-th-root multiplier on an actual exact p-cycle creates an actual
adjacent period-pq attracting component. -/
theorem actual_satellite_component_exists {d p q : ℕ} (hd : 2≤d) (hq : 2≤q) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    ∃ a∈attractingPeriodLocus d (p*q),c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  classical
  have hm0 := hμ.ne_zero (by omega : q≠0)
  have hm1 : cycleMultiplier d c z p≠1 := by
    intro he
    have h := (hμ.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) h)
  have hmun := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hder := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hm0 hm1 hmun.le
  obtain ⟨hl,hh⟩ := SatelliteMultiplicity.actual_satellite_coefficients hd hq hz hμ
  have hlow (i : ℕ) (hi : 2 ≤ i) (hij : i ≤ q) :
      UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ i c=0 := by
    unfold UnboundedSatelliteBifurcation.movedCoefficient;rw [hγ0];exact hl i hi hij
  have hhigh : UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ (q+1) c≠0 := by
    unfold UnboundedSatelliteBifurcation.movedCoefficient;rw [hγ0];exact hh
  have hroot : (cycleMultiplier d c (γ c) p)^q=1 := by rw [hγ0];exact hμ.pow_eq_one
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hgraph,hpair,hlim⟩ :=
    UnboundedSatelliteDescent.actual_satellite_parameter_graph_general hd hz.1 (by omega) (by omega)
      hγ hfix hroot hder hlow hhigh
  have hZc : Z 0=z := hZ0.trans hγ0
  let Y := γ ∘ C
  have hCto : Tendsto C (𝓝 (0:ℂ)) (𝓝 c) := by rw [← hC0];exact hC.continuousAt.tendsto
  have hZto : Tendsto Z (𝓝 (0:ℂ)) (𝓝 z) := by rw [← hZc];exact hZ.continuousAt.tendsto
  have hYto : Tendsto Y (𝓝 (0:ℂ)) (𝓝 z) := by rw [← hγ0];exact hγ.continuousAt.tendsto.comp hCto
  have hfixX : ∀ᶠ s : ℂ in 𝓝[≠] 0,orbitPoint d (C s) (Z s) (p*q)=Z s :=
    (hgraph.mono fun _ h=>h.2.1).filter_mono nhdsWithin_le_nhds
  have hfixY : ∀ᶠ s : ℂ in 𝓝[≠] 0,orbitPoint d (C s) (Y s) p=Y s :=
    (hCto.eventually hfix).filter_mono nhdsWithin_le_nhds
  have hXY : ∀ᶠ s : ℂ in 𝓝[≠] 0,Z s≠Y s := by
    filter_upwards [hgraph.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hne
    exact hs.2.2 hne
  have hexact := SatelliteMultiplicity.satellite_child_exact_period_eventually hq hz hμ
    (hCto.mono_left nhdsWithin_le_nhds) (hZto.mono_left nhdsWithin_le_nhds)
    (hYto.mono_left nhdsWithin_le_nhds) hfixX hfixY hXY
  have hevent : ∀ᶠ s : ℂ in 𝓝 0,s≠0→ExactPeriodicPoint d (C s) (Z s) (p*q) :=
    eventually_nhdsWithin_iff.1 hexact
  let L : ℂ→ℂ := fun s=>if s=0 then -(q:ℂ) else (cycleMultiplier d (C s) (Z s) (p*q)-1)/s^q
  have hL0 : L 0=-(q:ℂ) := by simp [L]
  have hLc : ContinuousAt L 0 := by
    rw [continuousAt_iff_punctured_nhds,hL0]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s≠0 := hs
    exact (ite_eq_right hne).symm
  let A : ℝ→ℂ := fun t=>L (t:ℂ)
  have hreal : Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto (x:=(0:ℝ))
  have hA : ContinuousAt A 0 := hLc.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have hAre : (A 0).re<0 := by
    unfold A;rw [ofReal_zero,hL0,neg_re,natCast_re];exact neg_neg_of_pos (by exact_mod_cast (show 0<q by omega))
  have hsmall := eventually_norm_one_add_scaled_lt_one (by omega : 0<q) hA hAre
  have hAll : ∀ᶠ t : ℝ in 𝓝 0,AnalyticAt ℂ C (t:ℂ) ∧
      (0<t→ExactPeriodicPoint d (C (t:ℂ)) (Z (t:ℂ)) (p*q) ∧
        ‖cycleMultiplier d (C (t:ℂ)) (Z (t:ℂ)) (p*q)‖<1) := by
    filter_upwards [hreal.eventually hC.eventually_analyticAt,hreal.eventually hevent,hsmall] with t ha ht hs
    refine ⟨ha,fun ht0=>⟨ht (ofReal_ne_zero.mpr ht0.ne'),?_⟩⟩
    have hne : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht0.ne'
    have hEq : cycleMultiplier d (C (t:ℂ)) (Z (t:ℂ)) (p*q)=1+(t:ℂ)^q*A t := by
      unfold A L
      rw [ite_eq_right hne]
      field_simp [pow_ne_zero _ hne];ring
    rw [hEq]
    exact hs ht0
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.1 hAll
  let ε := δ/2
  have hε : 0<ε := by dsimp [ε];positivity
  have hall (t : ℝ) (ht : t∈Icc 0 ε) : AnalyticAt ℂ C (t:ℂ) ∧
      (0<t→ExactPeriodicPoint d (C (t:ℂ)) (Z (t:ℂ)) (p*q) ∧
        ‖cycleMultiplier d (C (t:ℂ)) (Z (t:ℂ)) (p*q)‖<1) := by
    apply hδall
    rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1]
    dsimp [ε] at ht
    linarith [ht.2]
  let P : ℝ→ℂ := fun t=>C (t:ℂ)
  have hP0 : P 0=c := by simp [P,hC0]
  have hP : ContinuousOn P (Icc 0 ε) := fun t ht=>
    ((hall t ht).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact closure_exact_component_of_path hε hP0 hP (fun t ht=>
    ⟨Z (t:ℂ),(hall t ⟨ht.1.le,ht.2⟩).2 ht.1 |>.1,
      (hall t ⟨ht.1.le,ht.2⟩).2 ht.1 |>.2⟩)

end GeneralMultibrot
