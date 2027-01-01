module
public import GeneralMultibrot.AttractingBasinKernelContinuity
public import GeneralMultibrot.ActualBasinBlaschke
public import GeneralMultibrot.MovingOrbitInverse

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.AttractingBasinKernelInterior
open GeneralMultibrot.AttractingBasinKernelContinuity GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualFirstReturnLifting GeneralMultibrot.MovingOrbitInverse

namespace GeneralMultibrot.CriticalValueBasinMotion

set_option maxHeartbeats 2000000

/-- True chosen attracting phase in the actual critical-value
component is continuous over any parameter subset of fixed period. -/
theorem critical_value_phase_continuous {d p : ℕ} (hd : 2≤d)
    {H : Set ℂ} {a : H→ℂ}
    (ha : ∀ s : H,a s∈fatouComponent d s s ∧
      ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1) :
    Continuous a := by
  apply continuous_iff_continuousAt.2
  intro s
  have h0 := ha s
  have hm1 : cycleMultiplier d s (a s) p≠1 := by
    intro h; have h' := h0.2.2; rw [h,norm_one] at h'; linarith
  obtain ⟨b,hb,hbc,hbper⟩ := exists_exactPeriodic_branch h0.2.1 hm1
  have hC : Tendsto (fun t : H=>(t:ℂ)) (𝓝 s) (𝓝 (s:ℂ)) :=
    continuous_subtype_val.tendsto _
  have hB : Tendsto (fun t : H=>b t) (𝓝 s) (𝓝 (a s)) := by
    rw [←hb]
    exact hbc.tendsto.comp hC
  have hbP : ∀ᶠ t : H in 𝓝 s,ExactPeriodicPoint d t (b t) p := hC.eventually hbper
  have hpair := hC.prodMk_nhds hB
  have hMlim := (continuous_cycleMultiplier_joint d p).continuousAt.tendsto.comp hpair
  have hbM : ∀ᶠ t : H in 𝓝 s,‖cycleMultiplier d t (b t) p‖<1 :=
    hMlim.norm.eventually_lt_const h0.2.2
  obtain ⟨b₀,hb₀,_,_,hcI,_,_⟩ := actual_attracting_criticalValue_period hd h0.2.1 h0.2.2
  have hComp : fatouComponent d s s=fatouComponent d s (a s) := connectedComponentIn_eq h0.1
  have hsC : (s:ℂ)∈fatouComponent d s (a s) := by rw [←hComp]; exact mem_connectedComponentIn hcI
  obtain ⟨r,hr,hKernel⟩ := attracting_component_kernel_local hd h0.2.1.periodic h0.2.2 hC hB s hsC
  have he : ∀ᶠ t : H in 𝓝 s,a t=b t := by
    filter_upwards [hKernel,hC.eventually (ball_mem_nhds _ hr),hbP,hbM] with t ht htB htP htM
    have htC : (t:ℂ)∈fatouComponent d t (b t) := ht htB
    have hcomp : fatouComponent d t (b t)=fatouComponent d t t := connectedComponentIn_eq htC
    apply actual_attracting_return_fixed_unique hd htP.periodic.1 htP.periodic.2 htM
    · rw [hcomp]; exact (ha t).1
    · exact (ha t).2.1.periodic.2
  exact hB.congr' (he.mono fun t ht=>ht.symm)

/-- The genuine noncritical prefix of the moving attracting return
has a continuous unique inverse of the actual critical point. -/
theorem critical_prefix_preimage_continuous {d p : ℕ} (hd : 2≤d)
    {H : Set ℂ} {a b : H→ℂ}
    (ha : ∀ s : H,a s∈fatouComponent d s s ∧
      ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1)
    (hb : ∀ s : H,b s∈fatouComponent d s s ∧ orbitPoint d s (b s) (p-1)=0) :
    Continuous b := by
  have haC := critical_value_phase_continuous hd ha
  have hData (s : H) := actual_attracting_criticalValue_period hd (ha s).2.1 (ha s).2.2
  have hPrefix (s : H) : BijOn (fun z=>orbitPoint d s z (p-1))
      (fatouComponent d s s) (fatouComponent d s 0) := by
    obtain ⟨_,_,_,_,hc,hper,hmin⟩ := hData s
    exact (criticalValue_firstReturn_prefix hd hc (ha s).2.1.1 hper hmin).2.1
  apply continuous_iff_continuousAt.2
  intro s
  have hfd : DifferentiableOn ℂ (fun z=>orbitPoint d s z (p-1)) (fatouComponent d s s) :=
    (iterate_holo d s (p-1)).differentiableOn
  have hμ : cycleMultiplier d s (b s) (p-1)≠0 := by
    have h := TauCeti.deriv_ne_zero_of_injOn hfd (fatouComponent_isOpen _ _ _) (hPrefix s).injOn (hb s).1
    rw [(hasDerivAt_orbitPoint d s (b s) (p-1)).deriv] at h
    exact h
  obtain ⟨g,hg,hgA,hgEq⟩ := exists_analytic_moving_inverse hμ
  rw [(hb s).2] at hg hgA hgEq
  have hC : Tendsto (fun t : H=>(t:ℂ)) (𝓝 s) (𝓝 (s:ℂ)) := continuous_subtype_val.tendsto _
  have hPair : Tendsto (fun t : H=>((t:ℂ),(0:ℂ))) (𝓝 s) (𝓝 ((s:ℂ),0)) := hC.prodMk_nhds tendsto_const_nhds
  have hG : Tendsto (fun t : H=>g (t,0)) (𝓝 s) (𝓝 (b s)) := by
    rw [←hg]
    exact hgA.continuousAt.tendsto.comp hPair
  have hEq : ∀ᶠ t : H in 𝓝 s,orbitPoint d t (g (t,0)) (p-1)=0 := hPair.eventually hgEq
  have hA : Tendsto a (𝓝 s) (𝓝 (a s)) := haC.tendsto s
  have hComp : fatouComponent d s s=fatouComponent d s (a s) := connectedComponentIn_eq (ha s).1
  have hbu : b s∈fatouComponent d s (a s) := hComp ▸ (hb s).1
  obtain ⟨r,hr,hK⟩ := attracting_component_kernel_local hd (ha s).2.1.periodic (ha s).2.2 hC hA (b s) hbu
  have he : ∀ᶠ t : H in 𝓝 s,b t=g (t,0) := by
    filter_upwards [hK,hG.eventually (ball_mem_nhds _ hr),hEq] with t ht htB htEq
    have hcomp : fatouComponent d t t=fatouComponent d t (a t) := connectedComponentIn_eq (ha t).1
    apply (hPrefix t).injOn (hb t).1 (hcomp.symm ▸ ht htB)
    change orbitPoint d t (b t) (p-1)=orbitPoint d t (g (t,0)) (p-1)
    rw [(hb t).2,htEq]
  exact hG.congr' (he.mono fun t ht=>ht.symm)

noncomputable def transportDisc {U V : Set ℂ} {a : ℂ} (h : U=V) (G : BasinDisc U a) : BasinDisc V a := h ▸ G

@[simp] theorem transportDisc_ψ {U V : Set ℂ} {a : ℂ} (h : U=V) (G : BasinDisc U a) : (transportDisc h G).ψ=G.ψ := by cases h; rfl
@[simp] theorem transportDisc_φ {U V : Set ℂ} {a : ℂ} (h : U=V) (G : BasinDisc U a) : (transportDisc h G).φ=G.φ := by cases h; rfl

/-- Both normalized critical-value charts vary continuously along the
true attracting phase. -/
theorem critical_value_chart_motion {d p : ℕ} (hd : 2≤d)
    {H : Set ℂ} {a : H→ℂ}
    (ha : ∀ s : H,a s∈fatouComponent d s s ∧
      ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1)
    (G : ∀ s : H,BasinDisc (fatouComponent d s s) (a s)) (s : H) :
    TendstoLocallyUniformlyOn (fun t=>(G t).ψ) (G s).ψ (𝓝 s) (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun t=>(G t).φ) (G s).φ (𝓝 s) (fatouComponent d s s) := by
  have haC := critical_value_phase_continuous hd ha
  have hcomp (t : H) : fatouComponent d t t=fatouComponent d t (a t) := connectedComponentIn_eq (ha t).1
  let G' (t : H) : BasinDisc (fatouComponent d t (a t)) (a t) :=
    transportDisc (hcomp t) (G t)
  have h := actual_basin_disc_continuity hd (ha s).2.1.periodic (ha s).2.2
    (continuous_subtype_val.tendsto s) (haC.tendsto s) (G' s) G'
  have h1 : TendstoLocallyUniformlyOn (fun t=>(G t).ψ) (G s).ψ (𝓝 s) (ball 0 1) := by
    simpa only [G',transportDisc_ψ] using h.1
  have h2 : TendstoLocallyUniformlyOn (fun t=>(G t).φ) (G s).φ (𝓝 s) (fatouComponent d s (a s)) := by
    simpa only [G',transportDisc_φ] using h.2
  rw [←hcomp s] at h2
  exact ⟨h1,h2⟩

/-- Genuine interior moving input evaluation in the normalized
critical-value chart. -/
theorem critical_value_chart_eval {d p : ℕ} (hd : 2≤d)
    {H : Set ℂ} {a : H→ℂ}
    (ha : ∀ s : H,a s∈fatouComponent d s s ∧ ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1)
    (G : ∀ s : H,BasinDisc (fatouComponent d s s) (a s))
    (s : H) {z : H→ℂ} (hz : ContinuousAt z s)
    (hzU : z s∈fatouComponent d s s) :
    ContinuousAt (fun t=>(G t).φ (z t)) s := by
  have h := (critical_value_chart_motion hd ha G s).2
  have hzW : Tendsto z (𝓝 s) (𝓝[fatouComponent d s s] (z s)) :=
    tendsto_nhdsWithin_iff.2 ⟨hz.tendsto,hz.tendsto.eventually ((fatouComponent_isOpen _ _ _).mem_nhds hzU)⟩
  exact h.tendsto_comp ((G s).normφ.differentiableOn.continuousOn _ hzU) hzU hzW

theorem critical_value_inverse_chart_eval {d p : ℕ} (hd : 2≤d)
    {H : Set ℂ} {a : H→ℂ}
    (ha : ∀ s : H,a s∈fatouComponent d s s ∧ ExactPeriodicPoint d s (a s) p ∧ ‖cycleMultiplier d s (a s) p‖<1)
    (G : ∀ s : H,BasinDisc (fatouComponent d s s) (a s))
    (s : H) {z : H→ℂ} (hz : ContinuousAt z s) (hzD : z s∈ball 0 1) :
    ContinuousAt (fun t=>(G t).ψ (z t)) s := by
  have h := (critical_value_chart_motion hd ha G s).1
  have hzW : Tendsto z (𝓝 s) (𝓝[ball (0:ℂ) 1] (z s)) :=
    tendsto_nhdsWithin_iff.2 ⟨hz.tendsto,hz.tendsto.eventually (isOpen_ball.mem_nhds hzD)⟩
  exact h.tendsto_comp ((G s).ψholo.continuousOn _ hzD) hzD hzW

end GeneralMultibrot.CriticalValueBasinMotion
