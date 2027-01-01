/-
Private GeneralMultibrot research development.
The exact local ramified marking in the physical multiplier coordinate:
the analytic graph parameter can be reparameterized so that the true
child multiplier is 1+t^k, while primitive power turns are unchanged.
-/
module
public import GeneralMultibrot.UnboundedMarkedTurnShift
public import GeneralMultibrot.UnboundedSatelliteChildChart

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedMultiplierPowerCoordinate
open UnboundedSatelliteDescent UnboundedSatelliteChildChart UnboundedDirectedParabolicLimit
set_option maxHeartbeats 1300000

/-- Normalize an analytic function of a power without choosing a
discontinuous principal root. The local inverse preserves all
primitive power turns. -/
theorem analytic_power_coordinate {k : ℕ} (hk : 0<k) {g : ℂ→ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0=1) (hgd : deriv g 0≠0) :
    ∃ A : ℂ→ℂ,AnalyticAt ℂ A 0 ∧ A 0=0 ∧
      Tendsto A (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) ∧
      (∀ᶠ t in 𝓝 (0:ℂ),g ((A t)^k)=1+t^k) ∧
      (∀ ω : ℂ,ω^k=1→∀ᶠ t in 𝓝 (0:ℂ),A (ω*t)=ω*A t) := by
  let a := dslope g 0
  have ha : AnalyticAt ℂ a 0 := hg.dslope 0
  have ha0 : a 0=deriv g 0 := dslope_same g 0
  let b := powerRoot k hk (a 0)
  have hb : b^k=a 0 := powerRoot_pow k hk _
  have hb0 : b≠0 := by
    intro h;rw [h,zero_pow hk.ne',ha0] at hb
    exact hgd hb.symm
  let P := fun u : ℂ=>u^k
  have hP : AnalyticAt ℂ P b := analyticAt_id.fun_pow k
  have hPd : deriv P b≠0 := by
    rw [(hasDerivAt_pow k b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (pow_ne_zero _ hb0)
  let B := hP.hasStrictDerivAt.localInverse P (deriv P b) b hPd
  have hB : AnalyticAt ℂ B (a 0) := hb ▸ hP.analyticAt_localInverse hPd
  have hB0 : B (a 0)=b := hb ▸ (hP.hasStrictDerivAt.eventually_left_inverse hPd).self_of_nhds
  have hBpow : ∀ᶠ v in 𝓝 (a 0),(B v)^k=v := hb ▸ hP.hasStrictDerivAt.eventually_right_inverse hPd
  let β := fun s : ℂ=>B (a (s^k))
  have hβ : AnalyticAt ℂ β 0 := hB.comp_of_eq (ha.comp_of_eq (analyticAt_id.fun_pow k) (zero_pow hk.ne')) (by rw [zero_pow hk.ne'])
  have hβ0 : β 0=b := by unfold β;rw [zero_pow hk.ne',hB0]
  let V := fun s : ℂ=>s*β s
  have hV : AnalyticAt ℂ V 0 := analyticAt_id.fun_mul hβ
  have hV0 : V 0=0 := by simp [V]
  have hVd : deriv V 0=b := by
    have he := (hasDerivAt_id (0:ℂ)).mul hβ.differentiableAt.hasDerivAt
    have he' := he.deriv
    change deriv V 0=1*β 0+0*deriv β 0 at he'
    simpa [hβ0] using he'
  have hVne : deriv V 0≠0 := hVd ▸ hb0
  have hPowA : Tendsto (fun s : ℂ=>a (s^k)) (𝓝 0) (𝓝 (a 0)) := by
    have hT : Tendsto (fun s : ℂ=>s^k) (𝓝 0) (𝓝 0) := by
      have ht := (show ContinuousAt (fun s : ℂ=>s^k) 0 by fun_prop).tendsto
      rwa [zero_pow hk.ne'] at ht
    exact ha.continuousAt.tendsto.comp hT
  have hVpow : ∀ᶠ s in 𝓝 (0:ℂ),(V s)^k=g (s^k)-1 := by
    filter_upwards [hPowA.eventually hBpow] with s hs
    rw [show (V s)^k=s^k*(β s)^k by unfold V;rw [mul_pow]]
    change (B (a (s^k)))^k=a (s^k) at hs
    rw [show (β s)^k=a (s^k) from hs,UnboundedSatelliteBifurcation.function_eq_zero_add_dslope g 0 (s^k),hg0,sub_zero]
    unfold a
    ring
  have hVturn (ω : ℂ) (hω : ω^k=1) (s : ℂ) : V (ω*s)=ω*V s := by
    unfold V β
    rw [mul_pow,hω,one_mul,mul_assoc]
  let A := hV.hasStrictDerivAt.localInverse V (deriv V 0) 0 hVne
  have hA : AnalyticAt ℂ A 0 := hV0 ▸ hV.analyticAt_localInverse hVne
  have hA0 : A 0=0 := by
    have he : A (V 0)=0 := (hV.hasStrictDerivAt.eventually_left_inverse hVne).self_of_nhds
    rwa [hV0] at he
  have hAto : Tendsto A (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    have he := hA.continuousAt.tendsto
    rwa [hA0] at he
  have hVA : ∀ᶠ t in 𝓝 (0:ℂ),V (A t)=t := hV0 ▸ hV.hasStrictDerivAt.eventually_right_inverse hVne
  have hAV : ∀ᶠ s in 𝓝 (0:ℂ),A (V s)=s := hV.hasStrictDerivAt.eventually_left_inverse hVne
  have hApunct : Tendsto A (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hAto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,hVA.filter_mono nhdsWithin_le_nhds] with t ht he
    intro hn
    change A t=0 at hn
    rw [hn,hV0] at he
    exact ht he.symm
  refine ⟨A,hA,hA0,hApunct,?_,?_⟩
  · filter_upwards [hVA,hAto.eventually hVpow] with t hv hp
    rw [hv] at hp
    linear_combination -hp
  · intro ω hω
    have hT : Tendsto (fun t : ℂ=>ω*A t) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using hAto.const_mul ω
    filter_upwards [hVA,hT.eventually hAV] with t ht ht'
    rw [hVturn ω hω,ht] at ht'
    exact ht'

/-- Actual complex graph reparameterization, leaving the geometric
directed limit and exact cycle turn intact. -/
theorem actual_multiplier_power_marking_moving {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    ∃ C Z : ℂ→ℂ,∃ h : ℕ,AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c₀ ∧ Z 0=z₀ ∧
      h<p*k ∧ p∣h ∧ p*k∣k*h ∧ (∀ j : ℕ,0<j→j<k→¬p*k∣j*h) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), ExactPeriodicPoint d (C t) (Z t) (p*k) ∧
        cycleMultiplier d (C t) (Z t) (p*k)=1+t^k ∧
        C (ω*t)=C t ∧ Z (ω*t)=orbitPoint d (C t) (Z t) h ∧ Z (ω*t)≠Z t) ∧
      ∀ x : ℂ,Tendsto (fun v : ℂ × ℂ=>
        let δ := Z (ω*v.1)-Z v.1
        let y := Z v.1+δ*v.2
        (orbitPoint d (C v.1) y (p*k)-y)/(δ*v.1^k))
        ((𝓝[≠] (0:ℂ)) ×ˢ (𝓝 x)) (𝓝 (directedPetal k ω x)) := by
  have hk0 : 0<k := by omega
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hExact,hFiber,hRatio,hLim⟩ :=
    actual_satellite_directed_parabolic_limit_moving_graph hd hk hz hξ hω
  have hPer : ∀ᶠ s in 𝓝 (0:ℂ),orbitPoint d (C s) (Z s) (p*k)=Z s := by
    have he := eventually_nhdsWithin_iff.1 (hExact.mono (fun _ h=>h.2.2.1.periodic.2))
    filter_upwards [he] with s hs
    by_cases hz' : s=0
    · rw [hz',hC0,hZ0]
      exact (show IsPeriodicPt (criticalIter d c₀) p z₀ from hz.periodic.2).mul_const k
    · exact hs hz'
  have hp : 0<p := hz.1
  have hFiberC : ∃ r : ℝ,0<r ∧ ∀ x y : ℂ,‖x‖<r→‖y‖<r→x^k=y^k→ C x=C y := by
    obtain ⟨r,hr,Hr⟩ := hFiber
    exact ⟨r,hr,fun x y hx hy he=>(Hr x y hx hy he).1⟩
  obtain ⟨h,hh,hph,hkh,hord,hTurn⟩ := UnboundedMarkedTurnShift.local_power_turn_cycle_shift hd hk hz hω hC hZ hC0 hZ0
    (hExact.mono (fun _ h=>h.2.2.1)) hFiber hRatio
  let f := fun s : ℂ=>cycleMultiplier d (C s) (Z s) (p*k)
  have hf : AnalyticAt ℂ f 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>cycleMultiplier d v.1 v.2 (p*k))
    (analyticAt_cycleMultiplier_joint d (p*k) (C 0,Z 0)) (hC.prod hZ) rfl
  have hf0 : f 0=1 := by unfold f;rw [hC0,hZ0,cycleMultiplier_period_mul hz.periodic,hξ.pow_eq_one]
  obtain ⟨r,hr,Hr⟩ := actual_multiplier_power_fiber_invariance hd hp hk0 hk0 hC hZ hPer hFiberC hRatio
  obtain ⟨g,hg,hg0,hEq⟩ := analytic_descend_power hk0 hf ⟨r,hr,Hr⟩
  have hg0' : g 0=1 := hg0.trans hf0
  have hRatio' : Tendsto (fun s : ℂ=>(f s-f 0)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ))) := by
    simpa [hf0] using hRatio
  have hgd := analytic_descended_derivative hk0 hg hg0 hEq hRatio'
  have hgdn : deriv g 0≠0 := hgd.deriv ▸ neg_ne_zero.2 (Nat.cast_ne_zero.2 hk0.ne')
  obtain ⟨A,hA,hA0,hAp,hAeq,hAt⟩ := analytic_power_coordinate hk0 hg hg0' hgdn
  have hAc := hA.continuousAt.tendsto
  rw [hA0] at hAc
  let C' := C ∘ A
  let Z' := Z ∘ A
  have hC' : AnalyticAt ℂ C' 0 := hC.comp_of_eq hA hA0
  have hZ' : AnalyticAt ℂ Z' 0 := hZ.comp_of_eq hA hA0
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℂ),cycleMultiplier d (C' t) (Z' t) (p*k)=1+t^k := by
    filter_upwards [(hAeq.filter_mono nhdsWithin_le_nhds),(hAp.eventually (hEq.filter_mono nhdsWithin_le_nhds))] with t ht he
    exact he.symm.trans ht
  refine ⟨C',Z',h,hC',hZ',?_,?_,hh,hph,hkh,hord,?_,?_⟩
  · simpa [C',hA0] using hC0
  · simpa [Z',hA0] using hZ0
  · filter_upwards [hAp.eventually hExact,hm,(hAt ω hω.pow_eq_one).filter_mono nhdsWithin_le_nhds,
      hAp.eventually (hTurn.filter_mono nhdsWithin_le_nhds)] with t he ht ha hw
    change A (ω*t)=ω*A t at ha
    simp only [C',Z',Function.comp_apply,ha]
    exact ⟨he.2.2.1,ht,he.1,hw.symm,he.2.1⟩
  · intro x
    have hf : Tendsto Prod.fst ((𝓝[≠] (0:ℂ)) ×ˢ (𝓝 x)) (𝓝[≠] (0:ℂ)) := tendsto_fst
    have hs : Tendsto Prod.snd ((𝓝[≠] (0:ℂ)) ×ˢ (𝓝 x)) (𝓝 x) := tendsto_snd
    apply ((hLim x).comp ((hAp.comp hf).prodMk hs)).congr'
    filter_upwards [hf.eventually hm,hf.eventually ((hAt ω hω.pow_eq_one).filter_mono nhdsWithin_le_nhds)] with v ht ha
    simp only [Function.comp_apply,C',Z',ha]
    change cycleMultiplier d (C (A v.1)) (Z (A v.1)) (p*k)=1+v.1^k at ht
    rw [ht,show (1+v.1^k:ℂ)-1=v.1^k by ring]

theorem actual_multiplier_power_marking {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    ∃ C Z : ℂ→ℂ,∃ h : ℕ,AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c₀ ∧ Z 0=z₀ ∧
      h<p*k ∧ p∣h ∧ p*k∣k*h ∧ (∀ j : ℕ,0<j→j<k→¬p*k∣j*h) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), ExactPeriodicPoint d (C t) (Z t) (p*k) ∧
        cycleMultiplier d (C t) (Z t) (p*k)=1+t^k ∧
        C (ω*t)=C t ∧ Z (ω*t)=orbitPoint d (C t) (Z t) h ∧ Z (ω*t)≠Z t) ∧
      ∀ x : ℂ,Tendsto (fun t : ℂ=>
        let δ := Z (ω*t)-Z t
        let y := Z t+δ*x
        (orbitPoint d (C t) y (p*k)-y)/(δ*t^k))
        (𝓝[≠] (0:ℂ)) (𝓝 (directedPetal k ω x)) := by
  obtain ⟨C,Z,h,hC,hZ,hC0,hZ0,hh,hph,hkh,hord,hData,hLim⟩ :=
    actual_multiplier_power_marking_moving hd hk hz hξ hω
  refine ⟨C,Z,h,hC,hZ,hC0,hZ0,hh,hph,hkh,hord,hData,?_⟩
  intro x
  exact (hLim x).comp (tendsto_id.prodMk (tendsto_const_nhds : Tendsto (fun _ : ℂ=>x) (𝓝[≠] (0:ℂ)) (𝓝 x)))

end GeneralMultibrot.UnboundedMultiplierPowerCoordinate
