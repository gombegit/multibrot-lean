module

public import GeneralMultibrot.MisiurewiczParameterAccess

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.MisiurewiczParameterAccess GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding

namespace GeneralMultibrot.MisiurewiczParameterAccess

set_option maxHeartbeats 1000000

/-- Every genuine cluster of a canonical parameter phase on the boundary
must equal the landing of that canonical ray, once the landing is known. -/
theorem actual_phase_cluster_eq_parameter_landing {d : ℕ} (hd : 2≤d)
    {c₀ y u : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hcl : c₀∈closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u))
    (hland : Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) u) (𝓝[>] 0) (𝓝 y)) :
    c₀=y := by
  let S := phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u
  let E := canonicalExteriorData d hd
  let : (𝓝[S] c₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hG : Tendsto (fun c : ℂ=>greenPotential d c 0) (𝓝[S] c₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_ ,?_⟩
    · rw [← greenPotential_zero_of_mem hd hc₀]
      exact (continuous_parameterPotential d hd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact greenPotential_pos_of_not_mem hd hc.1
  have ht := hland.comp hG
  have he : (ParameterRaysCore.rayPt E u ∘ fun c=>greenPotential d c 0)=ᶠ[𝓝[S] c₀] id := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hsrc : c∈E.chart.source := by rw [E.source_eq]; exact hc.1
    change E.chart.symm ((Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u)=c
    have hφ := hc.2
    change parameterPhi d hd c = _ at hφ
    rw [← canonicalExteriorData_eq d hd c] at hφ
    rw [← hφ]
    exact E.chart.left_inv hsrc
  exact tendsto_nhds_unique (show Tendsto (id:ℂ→ℂ) (𝓝[S] c₀) (𝓝 c₀) from nhdsWithin_le_nhds) (ht.congr' he)

/-- Genuine converse at every repelling preperiodic critical-value
landing: the actual parameter ray at that phase lands at c₀ itself. -/
theorem actual_critical_value_parameter_ray_lands {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c₀ w u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hphase : (u^(d^m))^(d^n)=u^(d^m))
    (hw : orbitPoint d c₀ c₀ m=w) (hm : cycleMultiplier d c₀ c₀ m≠0)
    (hfix : orbitPoint d c₀ w n=w) (hrep : 1<‖cycleMultiplier d c₀ w n‖)
    (hland : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u) (𝓝[>] 0) (𝓝 c₀))
    (hwland : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ (u^(d^m))) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) u) (𝓝[>] 0) (𝓝 c₀) := by
  have hcl := critical_value_phase_cluster hd hn (globalChart d hd) hc₀ hu hphase hw hm hfix hrep hland hwland
  obtain ⟨y,_,_,hy⟩ := eventual_parameter_ray_lands hd (canonicalExteriorData d hd)
    (canonicalExteriorData_eq d hd) hu hn hphase
  have he := actual_phase_cluster_eq_parameter_landing hd hc₀ hcl hy
  exact he.symm ▸ hy

/-- Every genuinely repelling preperiodic critical value admits a
canonical eventually-periodic parameter ray. Neither its phase nor
parameter landing is assumed in the hypotheses. -/
theorem exists_misiurewicz_parameter_ray {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c₀ w : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hw : orbitPoint d c₀ c₀ m=w) (hm : cycleMultiplier d c₀ c₀ m≠0)
    (hfix : orbitPoint d c₀ w n=w) (hrep : 1<‖cycleMultiplier d c₀ w n‖) :
    ∃ u : ℂ,‖u‖=1 ∧ (∃ k : ℕ,0<k ∧ (u^(d^m))^(d^k)=u^(d^m)) ∧
      Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) u) (𝓝[>] 0) (𝓝 c₀) := by
  let C := globalChart d hd
  have hfix' : orbitPoint d c₀ (orbitPoint d c₀ c₀ m) n=orbitPoint d c₀ c₀ m := by rw [hw]; exact hfix
  have hrep' : 1<‖cycleMultiplier d c₀ (orbitPoint d c₀ c₀ m) n‖ := by rwa [hw]
  obtain ⟨u,hu,⟨k,hk,hphase⟩,hland⟩ :=
    GeneralMultibrot.PreperiodicAccessibility.preperiodic_point_accessible hd hn C hc₀ hfix' hrep'
  have hv : ‖u^(d^m)‖=1 := by rw [norm_pow,hu,one_pow]
  obtain ⟨w',hwfix,_,hwland⟩ := periodic_ray_lands hd C hc₀ hv hk hphase
  obtain ⟨z,hz,_,hzland⟩ := ray_landing_pullback_iterate hd C hc₀ hu m hwland
  have he : z=c₀ := tendsto_nhds_unique hzland hland
  have hww : w'=w := by rw [← hz,he]; exact hw
  have hwfixK : orbitPoint d c₀ w k=w := by rw [← hww]; exact hwfix
  have hwlandK : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ (u^(d^m))) (𝓝[>] 0) (𝓝 w) :=
    hww ▸ hwland
  have hnk : cycleMultiplier d c₀ w n ^ k=cycleMultiplier d c₀ w k ^ n := by
    rw [← cycleMultiplier_period_mul (show PeriodicPointOfPeriod d c₀ w n from ⟨hn,hfix⟩),
      Nat.mul_comm,cycleMultiplier_period_mul (show PeriodicPointOfPeriod d c₀ w k from ⟨hk,hwfixK⟩)]
  have hrepK : 1<‖cycleMultiplier d c₀ w k‖ := by
    by_contra! h
    have heq := congrArg norm hnk
    rw [norm_pow,norm_pow] at heq
    have hle : ‖cycleMultiplier d c₀ w k‖^n≤1 := pow_le_one₀ (norm_nonneg _) h
    rw [← heq] at hle
    exact not_lt_of_ge hle (one_lt_pow₀ hrep hk.ne')
  exact ⟨u,hu,⟨k,hk,hphase⟩,
    actual_critical_value_parameter_ray_lands hd hk hc₀ hu hphase hw hm hwfixK hrepK hland hwlandK⟩


end GeneralMultibrot.MisiurewiczParameterAccess
