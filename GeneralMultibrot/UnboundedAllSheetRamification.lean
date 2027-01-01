/-
Private GeneralMultibrot research development.
Every actual multiplier-one sheet is either regular satellite or
quadratically ramified genuine parabolic; arbitrary sheet rotation.
-/
module
public import GeneralMultibrot.UnboundedRamifiedChart
public import GeneralMultibrot.HyperbolicBoundaryAttachment

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedAllSheetRamification
open UnboundedParameterChart UnboundedSatelliteChildChart LocalPeriodicMultiplier
open UnboundedRamifiedChart

/-- Actual regular inverse multiplier germ at a satellite root of
period p*q over parent exact period p and primitive rotation q.
It covers all nearby exact-period p*q roots. -/
theorem actual_satellite_inverse_germ {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    (hm : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    ∃ Q : ℂ→ℂ,AnalyticAt ℂ Q 1 ∧ Q 1=c ∧ deriv Q 1≠0 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),ExactPeriodicPoint d v.1 v.2 (p*q) →
        Q (cycleMultiplier d v.1 v.2 (p*q))=v.1) := by
  have hm1 : cycleMultiplier d c z p≠1 := by
    intro he
    have h := (hm.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) h)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  obtain ⟨M,hM,hM0,hMd,hMne,hEval⟩ := actual_satellite_child_multiplier hd hq hz hm hγ0 hγ hfix
  let Q := hM.hasStrictDerivAt.localInverse M (deriv M c) c hMne
  have hQ : AnalyticAt ℂ Q 1 := hM0 ▸ hM.analyticAt_localInverse hMne
  have hQ0 : Q 1=c := hM0 ▸ (hM.hasStrictDerivAt.eventually_left_inverse hMne).self_of_nhds
  have hQd : HasDerivAt Q (deriv M c)⁻¹ 1 := hM0 ▸ (hM.hasStrictDerivAt.to_localInverse hMne).hasDerivAt
  have hQne : deriv Q 1≠0 := by rw [hQd.deriv];exact inv_ne_zero hMne
  have hfix' : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 (γ v.1) p=γ v.1 :=
    (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually hfix
  have hInv : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),Q (M v.1)=v.1 :=
    (show Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 c) from continuous_fst.continuousAt.tendsto).eventually
      (hM.hasStrictDerivAt.eventually_left_inverse hMne)
  refine ⟨Q,hQ,hQ0,hQne,?_⟩
  filter_upwards [hEval,hfix',hInv] with v hev hf hi hv
  have hne : v.2≠γ v.1 := by
    intro he
    have hper : IsPeriodicPt (criticalIter d v.1) p v.2 := by rw [he];exact hf
    have hle := hper.minimalPeriod_le hz.1
    rw [hv.2] at hle
    have hlt : p<p*q := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1<q) hz.1
    exact (not_lt_of_ge hle) hlt
  rw [hev hne hv.periodic.2]
  exact hi

/-- A local actual multiplier inverse which covers nearby exact
period-n marks through the unique nonrepelling orbit is the same
analytic germ as any wide inverse chart matching the component
interior. This works for every boundary sheet ζ and any shorter
parent period p, without rotating labels of the component chart. -/
theorem marked_inverse_germ_chart_alignment {d n p : ℕ} (hd : 2≤d)
    {c c0 z ζ : ℂ} (hc : c∈attractingPeriodLocus d n)
    (A : HyperbolicMultiplierChart d n c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball 0 1)) (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hF0 : F ζ=c0) (hz : ExactPeriodicPoint d c0 z p) (hm : ‖cycleMultiplier d c0 z p‖≤1)
    {r : ℝ} (hr : 0<r) {P Q : ℂ→ℂ}
    (hP : AnalyticAt ℂ P 1) (hQ : AnalyticAt ℂ Q 1)
    (hMatch : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1))
    (hEval : ∀ᶠ v : ℂ × ℂ in 𝓝 (c0,z),ExactPeriodicPoint d v.1 v.2 n →
      Q (cycleMultiplier d v.1 v.2 n)=v.1) :
    P=ᶠ[𝓝 (1:ℂ)] Q := by
  obtain ⟨z0,hz0,hm0,hmark⟩ := boundary_tracked_periodic_mark hd hc A hF hEq hζ
  rw [hF0] at hz0 hm0 hmark
  rw [hζpow] at hm0
  let m := minimalPeriod (criticalIter d c0) z0
  have hz0m : ExactPeriodicPoint d c0 z0 m := periodicPoint_minimalPeriod hz0
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c0) n z0 from hz0.2).minimalPeriod_dvd
  have hk0 : 0<k := by
    by_contra! hn
    have hek : k=0 := Nat.eq_zero_of_le_zero hn
    rw [hek,mul_zero] at hk
    exact hz0.1.ne' hk
  have hpowm : (cycleMultiplier d c0 z0 m)^k=1 := by rw [← cycleMultiplier_period_mul hz0m.periodic,← hk,hm0]
  have hnm : ‖cycleMultiplier d c0 z0 m‖=1 := Complex.norm_eq_one_of_pow_eq_one hpowm hk0.ne'
  obtain ⟨j,hj⟩ := LevinMixed.nonrepelling_cycles_same_orbit hd hz0m hz hnm.le hm
  let G := interiorMarkGraph A
  let l : Filter (ℂ × ℂ × ℂ) := 𝓝[G] (ζ,c0,z0)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmark
  have hG : ∀ᶠ v in l,v∈G := self_mem_nhdsWithin
  have hwlim : Tendsto (Prod.fst : ℂ × ℂ × ℂ→ℂ) l (𝓝 ζ) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have halim : Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.1) l (𝓝 c0) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzlim : Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.2) l (𝓝 z0) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let Y := fun v : ℂ × ℂ × ℂ=>orbitPoint d v.2.1 v.2.2 j
  have hYlim : Tendsto Y l (𝓝 z) := by
    rw [← hj]
    exact (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp (halim.prodMk_nhds hzlim)
  have hEval' := (halim.prodMk_nhds hYlim).eventually hEval
  have hWnear := hwlim.eventually (ball_mem_nhds ζ hr)
  let μ := fun v : ℂ × ℂ × ℂ=>v.1^(d-1)
  have hμlim : Tendsto μ l (𝓝 (1:ℂ)) := by
    rw [← hζpow]
    exact ((continuous_id.pow (d-1)).continuousAt (x:=ζ)).tendsto.comp hwlim
  have hμne : ∀ᶠ v in l,μ v∈({1}:Set ℂ)ᶜ := hG.mono fun v hv=>by
    have hn1 : ‖μ v‖<1 := by unfold μ;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hv.1) (by omega)
    intro he
    change μ v=1 at he
    rw [he,norm_one] at hn1
    exact (lt_irrefl _) hn1
  have hμpunct : Tendsto μ l (𝓝[≠] (1:ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hμlim,hμne⟩
  have hE : ∀ᶠ v in l,P (μ v)=Q (μ v) := by
    filter_upwards [hG,hEval',hWnear] with v hv he hw
    have hy : ExactPeriodicPoint d v.2.1 (Y v) n := by
      refine ⟨hv.2.2.1.1,?_⟩
      change minimalPeriod (criticalIter d v.2.1) ((criticalIter d v.2.1)^[j] v.2.2)=n
      rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hv.2.2.1.1 hv.2.2.1.periodic.2),hv.2.2.1.2]
    have hmy : cycleMultiplier d v.2.1 (Y v) n=μ v := by
      unfold Y μ
      rw [cycleMultiplier_periodic_shift hv.2.2.1.periodic]
      exact hv.2.2.2
    rw [hmy] at he
    exact (hMatch ⟨hw,hv.1⟩).trans (hv.2.1.symm.trans (he hy).symm)
  have hFreq : ∃ᶠ w in 𝓝[≠] (1:ℂ),P w=Q w := hμpunct.frequently (p:=fun w=>P w=Q w) hE.frequently
  exact (hP.frequently_eq_iff_eventually_eq hQ).1 hFreq

/-- Satellite regularity at an arbitrary multiplier-one sheet, not
assuming that the actual root is already at coordinate 1. -/
theorem actual_satellite_sheet_regular {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    {c c0 z ζ : ℂ} (hc : c∈attractingPeriodLocus d (p*q))
    (A : HyperbolicMultiplierChart d (p*q) c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball 0 1)) (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hF0 : F ζ=c0) (hz : ExactPeriodicPoint d c0 z p)
    (hm : IsPrimitiveRoot (cycleMultiplier d c0 z p) q)
    {r : ℝ} (hr : 0<r) {P : ℂ→ℂ} (hP : AnalyticAt ℂ P 1)
    (hMatch : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1)) :
    deriv P 1≠0 := by
  obtain ⟨Q,hQ,hQ0,hQne,hEval⟩ := actual_satellite_inverse_germ hd hq hz hm
  have hnorm : ‖cycleMultiplier d c0 z p‖=1 := Complex.norm_eq_one_of_pow_eq_one hm.pow_eq_one (by omega)
  have he := marked_inverse_germ_chart_alignment hd hc A hF hEq hζ hζpow hF0 hz hnorm.le hr hP hQ hMatch hEval
  have hder := (hP.differentiableAt.hasDerivAt.congr_of_eventuallyEq he.symm).deriv
  exact fun hn=>hQne (hder.trans hn)

/-- Census of all actual multiplier-one boundary sheets by their
true inverse chart ramification, using the independently proved
boundary-period alternatives. No arbitrary local branch assumption. -/
theorem actual_neutral_sheet_ramification {d n : ℕ} (hd : 2≤d)
    {c ζ : ℂ} (hc : c∈attractingPeriodLocus d n)
    (A : HyperbolicMultiplierChart d n c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball 0 1)) (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hBdy : F ζ∈frontier (connectedComponentIn (hyperbolicLocus d) c))
    {r : ℝ} (hr : 0<r) {P : ℂ→ℂ} (hP : AnalyticAt ℂ P 1)
    (hMatch : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1)) :
    deriv P 1≠0 ∨ analyticOrderAt (fun μ=>P μ-P 1) 1=2 := by
  obtain ⟨z,hz,hm,hmark⟩ := boundary_tracked_periodic_mark hd hc A hF hEq hζ
  rw [hζpow] at hm
  let p := minimalPeriod (criticalIter d (F ζ)) z
  have hp : ExactPeriodicPoint d (F ζ) z p := periodicPoint_minimalPeriod hz
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d (F ζ)) n z from hz.2).minimalPeriod_dvd
  have hk0 : 0<k := by
    by_contra! hn
    have hek : k=0 := Nat.eq_zero_of_le_zero hn
    rw [hek,mul_zero] at hk
    exact hz.1.ne' hk
  have hpowm : (cycleMultiplier d (F ζ) z p)^k=1 := by rw [← cycleMultiplier_period_mul hp.periodic,← hk,hm]
  have hnm : ‖cycleMultiplier d (F ζ) z p‖=1 := Complex.norm_eq_one_of_pow_eq_one hpowm hk0.ne'
  rcases hyperbolic_boundary_period_options hd hc hBdy hp hnm.le with he | ⟨q,hq,hmq,hn⟩
  · have hp' : ExactPeriodicPoint d (F ζ) z n := he.symm ▸ hp
    obtain ⟨hP0,hOrder⟩ := actual_genuine_root_chart_order hd hc A hF hEq hζ hζpow rfl hp' hm hr hP hMatch
    right
    rwa [hP0]
  · cases hn
    left
    exact actual_satellite_sheet_regular hd hq hc A hF hEq hζ hζpow rfl hp hmq hr hP hMatch

end GeneralMultibrot.UnboundedAllSheetRamification
