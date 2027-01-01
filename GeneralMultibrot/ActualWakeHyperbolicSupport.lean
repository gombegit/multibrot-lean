/-
The genuine hyperbolic component containing a parameter in a
characteristic wake stays wholly in that wake. A continuous periodic
mark on this component equals the actual periodic-ray landing branch
once it agrees at one parameter, without a prescribed analytic lift.
-/
module
public import GeneralMultibrot.ActualWakeNeutralAttachment
public import GeneralMultibrot.LevinUniqueCycle
public import GeneralMultibrot.HyperbolicComponents

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualWakeHyperbolicSupport
set_option maxHeartbeats 1300000

/-- Continuous actual simple periodic branches agreeing at one point of
an open connected domain agree everywhere there. No analyticity of the
second branch is required. -/
theorem continuous_periodic_marks_agree {d n : ℕ} {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) {f g : ℂ→ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hF : ∀ c∈U,orbitPoint d c (f c) n=f c) (hG : ∀ c∈U,orbitPoint d c (g c) n=g c)
    (hM : ∀ c∈U,cycleMultiplier d c (f c) n≠1)
    {c₀ : ℂ} (hc₀ : c₀∈U) (h0 : f c₀=g c₀) : EqOn f g U := by
  let S := U∩{c : ℂ | f c=g c}
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.2
    rintro c ⟨hc,hEq⟩
    have hfT := (hf.continuousAt (hUo.mem_nhds hc)).tendsto
    have hgT : Tendsto g (𝓝 c) (𝓝 (f c)) := by rw [hEq];exact (hg.continuousAt (hUo.mem_nhds hc)).tendsto
    have hnear := (tendsto_id.prodMk_nhds (hfT.prodMk_nhds hgT)).eventually (simplePeriodic_unique_near (hM c hc))
    filter_upwards [hnear,hUo.mem_nhds hc] with t ht htU
    exact ⟨htU,ht (hF t htU) (hG t htU)⟩
  have hCl : closure S∩U⊆S := by
    rintro c ⟨hc,hcU⟩
    refine ⟨hcU,?_⟩
    by_contra hEq
    have hfC := hf.continuousAt (hUo.mem_nhds hcU)
    have hgC := hg.continuousAt (hUo.mem_nhds hcU)
    have hne := ((hfC.sub hgC).tendsto.eventually_ne (sub_ne_zero.2 hEq)).mono (fun _ h=>sub_ne_zero.1 h)
    obtain ⟨t,htN,htS⟩ := mem_closure_iff_nhds.1 hc _ hne
    exact htN htS.2
  have hSub : U⊆S := hUc.subset_of_closure_inter_subset hSo ⟨c₀,hc₀,hc₀,h0⟩ hCl
  exact fun c hc=>(hSub hc).2

/-- An actual neutral multiplier-one parameter cannot lie in a genuine
hyperbolic component, independently of the chosen period. -/
theorem hyperbolic_not_parabolicReturn {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈hyperbolicLocus d) : c∉parabolicReturnParameters d n := by
  rintro ⟨z,hz,hm⟩
  exact attracting_excludes_neutral hd hc ⟨n,z,hz,by rw [hm,norm_one]⟩

/-- The actual hyperbolic component containing a parameter in the
characteristic wake stays on that angular side and avoids all
multiplier-one parameters, so the entire component carries the true
periodic co-landing branch. -/
theorem actual_hyperbolic_component_inside_wake {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) {A B : ℝ} {r c : ℂ} (hc : c∈hyperbolicLocus d)
    (hrP : r∈parabolicReturnParameters d n)
    (hA : Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r))
    (hB : Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r))
    (hcW : c∈connectedComponentIn
      (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))) :
    connectedComponentIn (hyperbolicLocus d) c⊆
      connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d n := by
  let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let W := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let H := connectedComponentIn (hyperbolicLocus d) c
  have hLine : CutTopology.Line (multibrotSet d) G r := by
    dsimp [G]
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact ParameterRaysCore.actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hA hB
  have hHM : H⊆multibrotSet d := subset_closure.trans (hyperbolicComponent_closure_subset_multibrot hd c)
  have hHG : H⊆Gᶜ := by
    intro a ha haG
    have he : a=r := by
      have hh : a∈({r}:Set ℂ) := by rw [← hLine.2];exact ⟨hHM ha,haG⟩
      exact hh
    apply hyperbolic_not_parabolicReturn hd (connectedComponentIn_subset _ _ ha)
    rwa [he]
  have hHW := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc) hHG
  rw [← connectedComponentIn_eq hcW] at hHW
  exact fun a ha=>⟨hHW ha,hyperbolic_not_parabolicReturn hd (connectedComponentIn_subset _ _ ha)⟩

/-- A continuous actual period-n mark on a hyperbolic component in a
characteristic wake is precisely its actual periodic ray landing if it
is that landing at the initial parameter. This gives the persistence
needed along each radial multiplier branch. -/
theorem continuous_hyperbolic_mark_is_wake_landing {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {A B : ℝ} (hn : 0<n) (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    {r c : ℂ} (hc : c∈hyperbolicLocus d) (hrP : r∈parabolicReturnParameters d n)
    (hA : Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r))
    (hB : Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r))
    (hcW : c∈connectedComponentIn
      (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2)))
    (hW : let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B))
    {z : ℂ→ℂ} (hzC : ContinuousOn z (connectedComponentIn (hyperbolicLocus d) c))
    (hzP : ∀ t∈connectedComponentIn (hyperbolicLocus d) c,orbitPoint d t (z t) n=z t)
    (hz0 : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) n) (𝓝[>] 0) (𝓝 (z c))) :
    ∀ t∈connectedComponentIn (hyperbolicLocus d) c,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) t (phaseAngle A) n) (𝓝[>] 0) (𝓝 (z t)) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  let D := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle A) n
  have hHW := actual_hyperbolic_component_inside_wake hd E hc hrP hA hB hcW
  have hHD : H⊆D := fun t ht=>(hW (hHW ht)).1
  obtain ⟨Y,hYa,hYs⟩ := analytic_periodic_landing_actual hd E hE (norm_phaseAngle A) hn hAP
  have hcH : c∈H := mem_connectedComponentIn hc
  have hY0 : Y c=z c := tendsto_nhds_unique (hYs c (hHD hcH)).2.2 hz0
  have hEq := continuous_periodic_marks_agree (d:=d) (n:=n) (isOpen_hyperbolicComponent d c)
    isPreconnected_connectedComponentIn (hYa.continuousOn.mono hHD) hzC
    (fun t ht=>(hYs t (hHD ht)).1.2) hzP
    (fun t ht=>by intro he;have hh := (hYs t (hHD ht)).2.1;rw [he,norm_one] at hh;exact lt_irrefl _ hh)
    hcH hY0
  intro t ht
  rw [← hEq ht]
  exact (hYs t (hHD ht)).2.2
/-- Continuous simple periodic marks over any connected parameter
space agree as soon as they agree at one parameter. -/
theorem continuous_mark_lifts_agree {d n : ℕ} {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {C f g : X→ℂ} (hC : Continuous C) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ t,orbitPoint d (C t) (f t) n=f t) (hG : ∀ t,orbitPoint d (C t) (g t) n=g t)
    (hM : ∀ t,cycleMultiplier d (C t) (f t) n≠1)
    {t₀ : X} (h0 : f t₀=g t₀) : ∀ t,f t=g t := by
  let S := {t : X | f t=g t}
  have hSc : IsClosed S := isClosed_eq hf hg
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.2
    intro t ht
    have he : f t=g t := ht
    have hCT : Tendsto C (𝓝 t) (𝓝 (C t)) := hC.continuousAt.tendsto
    have hfT : Tendsto f (𝓝 t) (𝓝 (f t)) := hf.continuousAt.tendsto
    have hgT : Tendsto g (𝓝 t) (𝓝 (f t)) := by rw [he];exact hg.continuousAt.tendsto
    have hnear := (hCT.prodMk_nhds (hfT.prodMk_nhds hgT)).eventually (simplePeriodic_unique_near (hM t))
    filter_upwards [hnear] with s hs
    exact hs (hF s) (hG s)
  have hSu : S=univ := IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨t₀,h0⟩
  exact fun t=>(show t∈S by rw [hSu];exact mem_univ _)

/-- The actual periodic dynamic ray persists along a continuous marked
periodic branch in any connected set of hyperbolic parameters. The
mark need not be supplied as a holomorphic branch. -/
theorem actual_periodic_ray_continues_along_hyperbolic_path {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {C z : X→ℂ}
    (hC : Continuous C) (hz : Continuous z) (hH : ∀ t,HasAttractingCycle d (C t))
    (hP : ∀ t,orbitPoint d (C t) (z t) n=z t)
    {u : ℂ} (hu : ‖u‖=1) (hn : 0<n) (huP : u^(d^n)=u)
    {t₀ : X} (h0 : Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C t₀) u)
      (𝓝[>] 0) (𝓝 (z t₀))) :
    ∀ t,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C t) u)
      (𝓝[>] 0) (𝓝 (z t)) := by
  let D := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n
  have hCM (t : X) : C t∈multibrotSet d := attracting_mem_multibrotSet hd (hH t)
  have hCD (t : X) : C t∈D :=
    ⟨fun i hi=>(hi.1 (hCM t)), hyperbolic_not_parabolicReturn hd (hH t)⟩
  obtain ⟨Y,hYa,hYs⟩ := analytic_periodic_landing_actual hd E hE hu hn huP
  let f : X→ℂ := fun t=>Y (C t)
  have hf : Continuous f := continuousOn_univ.1 (hYa.continuousOn.comp hC.continuousOn (fun t _=>hCD t))
  have hRayEq (t : X) : actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (C t) u n=
      DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C t) u := by
    funext s;rw [actualPeriodicRay,dite_eq_left (hCM t)]
  have hS0 := (hYs (C t₀) (hCD t₀)).2.2
  rw [hRayEq t₀] at hS0
  have hE0 : f t₀=z t₀ := tendsto_nhds_unique hS0 h0
  have hEq := continuous_mark_lifts_agree (d:=d) (n:=n) hC hf hz
    (fun t=>(hYs (C t) (hCD t)).1.2) hP
    (fun t=>by intro he;have hh := (hYs (C t) (hCD t)).2.1;change 1<‖cycleMultiplier d (C t) (f t) n‖ at hh;rw [he,norm_one] at hh;exact lt_irrefl _ hh)
    hE0
  intro t
  have hL := (hYs (C t) (hCD t)).2.2
  change Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (C t) u n) (𝓝[>] 0) (𝓝 (f t)) at hL
  rw [hRayEq t,hEq t] at hL
  exact hL

/-- Convenient interval form for two periodic-phase rays, both landing
at the same genuine marked fixed point initially. -/
theorem actual_two_rays_continue_along_hyperbolic_radial_path {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {C z : ℝ→ℂ} (hC : ContinuousOn C (Ico 0 1)) (hz : ContinuousOn z (Ico 0 1))
    (hH : ∀ t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hP : ∀ t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) n=z t)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hn : 0<n)
    (huP : u^(d^n)=u) (hvP : v^(d^n)=v)
    (hu0 : Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C 0) u) (𝓝[>] 0) (𝓝 (z 0)))
    (hv0 : Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C 0) v) (𝓝[>] 0) (𝓝 (z 0))) :
    ∀ t∈Ico (0:ℝ) 1,
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C t) u) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) (C t) v) (𝓝[>] 0) (𝓝 (z t)) := by
  let X := Ico (0:ℝ) 1
  have hX : IsConnected X := ⟨⟨0,le_rfl,zero_lt_one⟩,isPreconnected_Ico⟩
  letI : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX
  let C' : X→ℂ := fun t=>C t
  let z' : X→ℂ := fun t=>z t
  have hC' : Continuous C' := continuousOn_iff_continuous_domRestrict.1 hC
  have hz' : Continuous z' := continuousOn_iff_continuous_domRestrict.1 hz
  let t₀ : X := ⟨0,le_rfl,zero_lt_one⟩
  have hu' := actual_periodic_ray_continues_along_hyperbolic_path hd E hE hC' hz'
    (fun t=>hH t t.2) (fun t=>hP t t.2) hu hn huP (t₀:=t₀) hu0
  have hv' := actual_periodic_ray_continues_along_hyperbolic_path hd E hE hC' hz'
    (fun t=>hH t t.2) (fun t=>hP t t.2) hv hn hvP (t₀:=t₀) hv0
  exact fun t ht=>⟨hu' ⟨t,ht⟩,hv' ⟨t,ht⟩⟩
end GeneralMultibrot.ActualWakeHyperbolicSupport
