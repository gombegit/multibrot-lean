/- Exact periods of actual periodic parameter rays at a parabolic
parameter are determined by the genuine parabolic cycle and
multiplier order. This ties cardinality estimates to finite phase sets. -/
module
public import GeneralMultibrot.SatelliteTwoParameterRays
public import GeneralMultibrot.StrictPreperiodicParabolicExclusion
public import GeneralMultibrot.ParabolicBasinMultiplierOne

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParabolicPhasePeriod GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.SatelliteTwoParameterRays GeneralMultibrot.ParabolicBasinMultiplierOne
open GeneralMultibrot.UnbrokenPeriodicProfile

namespace GeneralMultibrot.ParabolicParameterPhaseExact
set_option maxHeartbeats 1000000

/-- Exact positive angular period of every actual periodic ray
landing at a given rationally indifferent parameter is p*q,
including q=1 and any unicritical degree. -/
theorem parabolic_parameter_landed_phase_exact_period {d p q : ℕ} (hd : 2≤d) (hq : 0<q)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c b u : ℂ} (hb : ExactPeriodicPoint d c b p)
    (hPrim : IsPrimitiveRoot (cycleMultiplier d c b p) q)
    (hRay : PeriodicLanded E c u) :
    u^(d^(p*q))=u ∧ ∀ j : ℕ,0<j→u^(d^j)=u→p*q∣j := by
  obtain ⟨hu,⟨m,hm,hper⟩,hland⟩ := hRay
  have hc : c∈multibrotSet d := ray_landing_mem hd E hu hland
  let F : ℂ→ℂ := fun z=>z^d
  have hP : IsPeriodicPt F m u := by
    change (fun z : ℂ=>z^d)^[m] u=u
    rw [iterate_phase_power,hper]
  let n := minimalPeriod F u
  have hn : 0<n := hP.minimalPeriod_pos hm
  have hnPer : u^(d^n)=u := by
    have h := Function.iterate_minimalPeriod (f:=F) (x:=u)
    simpa only [F,iterate_phase_power] using h
  have hmin (j : ℕ) (hj : 0<j) (hjn : j<n) : u^(d^(0+j))≠u^(d^0) := by
    intro he
    have hJ : IsPeriodicPt F j u := by
      change (fun z : ℂ=>z^d)^[j] u=u
      rw [iterate_phase_power]
      simpa using he
    exact (not_le_of_gt hjn) (Nat.le_of_dvd hj hJ.minimalPeriod_dvd)
  have hcl : c∈closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u) := by
    apply mem_closure_of_tendsto hland
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE hu ht
  have hN : 0<p*q := Nat.mul_pos hb.1 hq
  have hFix : orbitPoint d c b (p*q)=b :=
    (show IsPeriodicPt (criticalIter d c) p b from hb.periodic.2).mul_const q
  have hMu : cycleMultiplier d c b (p*q)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨_,hPeriod⟩ := actual_parabolic_cluster_has_exact_basin_period hd (globalChart d hd) hc hu hcl
    hN hFix hMu hn (l:=0) (by simpa using hnPer) hmin
  obtain ⟨_,hTrue⟩ := actual_parabolic_basin_period_eq hd hq hb hPrim
  have hdiv : n∣p*q := (hPeriod _).mp ((hTrue _).mpr dvd_rfl)
  have hdiv' : p*q∣n := (hTrue _).mp ((hPeriod _).mpr dvd_rfl)
  have hEq : n=p*q := Nat.dvd_antisymm hdiv hdiv'
  refine ⟨hEq ▸ hnPer,?_⟩
  intro j _ hj
  have hJ : IsPeriodicPt F j u := by
    change (fun z : ℂ=>z^d)^[j] u=u
    rw [iterate_phase_power,hj]
  exact hEq ▸ hJ.minimalPeriod_dvd

/-- At least two distinct actual satellite parameter phases of
the exact required period p*q, not just an unspecified period. -/
theorem satellite_parabolic_has_two_exact_parameter_rays {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c b : ℂ} (hb : ExactPeriodicPoint d c b p)
    (hPrim : IsPrimitiveRoot (cycleMultiplier d c b p) q) :
    ∃ u v : ℂ,u≠v ∧ ‖u‖=1 ∧ ‖v‖=1 ∧
      u^(d^(p*q))=u ∧ v^(d^(p*q))=v ∧
      (∀ j : ℕ,0<j→u^(d^j)=u→p*q∣j) ∧
      (∀ j : ℕ,0<j→v^(d^j)=v→p*q∣j) ∧
      Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (rayPt E v) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨u,v,huv,hu,hv⟩ := satellite_parabolic_has_two_parameter_rays hd hq E hE hb hPrim
  obtain ⟨huP,huMin⟩ := parabolic_parameter_landed_phase_exact_period hd (by omega : 0<q) E hE hb hPrim hu
  obtain ⟨hvP,hvMin⟩ := parabolic_parameter_landed_phase_exact_period hd (by omega : 0<q) E hE hb hPrim hv
  exact ⟨u,v,huv,hu.1,hv.1,huP,hvP,huMin,hvMin,hu.2.2,hv.2.2⟩

end GeneralMultibrot.ParabolicParameterPhaseExact
