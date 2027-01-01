/-
Private GeneralMultibrot research development.
Exact quadratic inverse-multiplier ramification at genuine primitive
and co-root parabolic points, with actual marked chart alignment.
-/
module
public import GeneralMultibrot.UnboundedSatelliteUniformDistortion

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedRamifiedChart
open UnboundedParameterChart UnboundedSatelliteChildChart LocalPeriodicMultiplier
open ParabolicMultiplicity

/-- Actual analytic multiplier coordinate at a genuine exact
multiplier-one periodic point; its inverse parameter has ramification
two and covers every nearby actual solution of the periodic equation. -/
theorem actual_parabolic_inverse_germ {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z n) (hm : cycleMultiplier d c z n=1) :
    ∃ Q : ℂ→ℂ,AnalyticAt ℂ Q 1 ∧ Q 1=c ∧
      analyticOrderAt (fun μ=>Q μ-c) 1=2 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 v.2 n=v.2 →
        Q (cycleMultiplier d v.1 v.2 n)=v.1) := by
  obtain ⟨χ,hχ0,hχ,hfix,hOrder⟩ := exists_quadratic_parabolic_parameter_branch hd hz hm
  let g := fun w : ℂ=>cycleMultiplier d (χ w) w n
  have hg : AnalyticAt ℂ g z := AnalyticAt.comp (f:=fun w=>(χ w,w))
    (analyticAt_cycleMultiplier_joint d n (χ z,z)) (hχ.prod analyticAt_id)
  have hg0 : g z=1 := by unfold g;rw [hχ0,hm]
  have hgd : deriv g z≠0 := parabolic_branch_multiplier_deriv_ne_zero hd hz hm hχ0 hχ hfix
  let I := hg.hasStrictDerivAt.localInverse g (deriv g z) z hgd
  have hI : AnalyticAt ℂ I 1 := hg0 ▸ hg.analyticAt_localInverse hgd
  have hI0 : I 1=z := hg0 ▸ (hg.hasStrictDerivAt.eventually_left_inverse hgd).self_of_nhds
  have hId : HasDerivAt I (deriv g z)⁻¹ 1 := hg0 ▸ (hg.hasStrictDerivAt.to_localInverse hgd).hasDerivAt
  let Q := χ ∘ I
  have hQ : AnalyticAt ℂ Q 1 := hχ.comp_of_eq hI hI0
  have hQ0 : Q 1=c := by change χ (I 1)=c;rw [hI0,hχ0]
  have hQOrder : analyticOrderAt (fun μ=>Q μ-c) 1=2 := by
    change analyticOrderAt ((fun w=>χ w-c) ∘ I) 1=2
    rw [analyticOrderAt_comp_of_deriv_ne_zero hI (by rw [hId.deriv];exact inv_ne_zero hgd),hI0,hOrder]
  have hχeq := eventual_parameter_eq_branch hχ0 hχ.continuousAt hfix
    (LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm)
  have hInverse := hg.hasStrictDerivAt.eventually_left_inverse hgd
  have hGet : ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),I (g v.2)=v.2 :=
    (show Tendsto (Prod.snd : ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 z) from continuous_snd.continuousAt.tendsto).eventually hInverse
  refine ⟨Q,hQ,hQ0,hQOrder,?_⟩
  filter_upwards [hχeq,hGet] with v hv hi hperiod
  have hc := hv hperiod
  change χ (I (cycleMultiplier d v.1 v.2 n))=v.1
  rw [hc,show cycleMultiplier d (χ v.2) v.2 n=g v.2 from rfl,hi]

/-- The broad actual inverse chart at a genuine exact period-n
multiplier-one root has precisely quadratic ramification at
multiplier 1. No a priori assumption of primitive/co-root
analytic geometry is needed. -/
theorem actual_genuine_root_chart_order {d n : ℕ} (hd : 2≤d)
    {c c0 z ζ : ℂ} (hc : c∈attractingPeriodLocus d n)
    (A : HyperbolicMultiplierChart d n c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball 0 1)) (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hF0 : F ζ=c0) (hz : ExactPeriodicPoint d c0 z n) (hm : cycleMultiplier d c0 z n=1)
    {r : ℝ} (hr : 0<r) {P : ℂ→ℂ} (hP : AnalyticAt ℂ P 1)
    (hMatch : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1)) :
    P 1=c0 ∧ analyticOrderAt (fun μ=>P μ-c0) 1=2 := by
  obtain ⟨Q,hQ,hQ0,hOrder,hEval⟩ := actual_parabolic_inverse_germ hd hz hm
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
  obtain ⟨j,hj⟩ := LevinMixed.nonrepelling_cycles_same_orbit hd hz0m hz hnm.le (by rw [hm,norm_one])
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
    have hy : PeriodicPointOfPeriod d v.2.1 (Y v) n := by
      refine ⟨hv.2.2.1.1,?_⟩
      change (criticalIter d v.2.1)^[n] ((criticalIter d v.2.1)^[j] v.2.2)=_
      rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
      rw [show (criticalIter d v.2.1)^[n] v.2.2=v.2.2 from hv.2.2.1.periodic.2]
      rfl
    have hmy : cycleMultiplier d v.2.1 (Y v) n=μ v := by
      unfold Y μ
      rw [cycleMultiplier_periodic_shift hv.2.2.1.periodic]
      exact hv.2.2.2
    rw [hmy] at he
    exact (hMatch ⟨hw,hv.1⟩).trans (hv.2.1.symm.trans (he hy.2).symm)
  have hFreq : ∃ᶠ w in 𝓝[≠] (1:ℂ),P w=Q w := hμpunct.frequently (p:=fun w=>P w=Q w) hE.frequently
  have heq := (hP.frequently_eq_iff_eventually_eq hQ).1 hFreq
  exact ⟨heq.self_of_nhds.trans hQ0,(analyticOrderAt_congr (heq.mono (fun v hv=>by rw [hv]))).trans hOrder⟩


open UnboundedMarkedMultiplierCover UnboundedChartDistortion

/-- The exact order-two analytic parameter germ has a first-order
derivative zero and nonzero second derivative. -/
theorem order_two_derivative {P : ℂ→ℂ} {x : ℂ} (hP : AnalyticAt ℂ P x)
    (hOrder : analyticOrderAt (fun μ=>P μ-P x) x=2) :
    deriv P x=0 ∧ deriv (deriv P) x≠0 := by
  have h := hP.analyticOrderAt_deriv_add_one
  rw [hOrder] at h
  have hnt : analyticOrderAt (deriv P) x≠⊤ := by
    intro he
    rw [he,top_add] at h
    exact ENat.natCast_ne_top 2 h.symm
  let k := (analyticOrderAt (deriv P) x).toNat
  have hk : (k:ℕ∞)=analyticOrderAt (deriv P) x := ENat.natCast_toNat_eq_self.2 hnt
  have hk1 : k=1 := by rw [← hk,← Nat.cast_succ] at h; norm_cast at h;omega
  have hOrder' : analyticOrderAt (deriv P) x=1 := by rw [← hk,hk1];rfl
  have h0 : deriv P x=0 := hP.deriv.analyticOrderAt_ne_zero.1 (by rw [hOrder'];norm_num)
  have h' := hP.deriv.analyticOrderAt_deriv_add_one
  simp only [h0,sub_zero,hOrder'] at h'
  have hne : analyticOrderAt (deriv (deriv P)) x=0 := by
    have ht : analyticOrderAt (deriv (deriv P)) x≠⊤ := by
      intro he;rw [he,top_add] at h'
      exact ENat.natCast_ne_top 1 h'.symm
    let j := (analyticOrderAt (deriv (deriv P)) x).toNat
    have hj : (j:ℕ∞)=analyticOrderAt (deriv (deriv P)) x := ENat.natCast_toNat_eq_self.2 ht
    rw [← hj,← Nat.cast_succ] at h'
    have hj0 : j=0 := by norm_cast at h';omega
    rw [← hj,hj0,Nat.cast_zero]
  exact ⟨h0,fun hzero=>hP.deriv.deriv.analyticOrderAt_ne_zero.2 hzero hne⟩

/-- Uniform normalized derivative bounds at a genuine quadratic
ramification. This is the complementary primitive/co-root estimate
to the unramified satellite theorem. No period, component, or
boundary sheet enters the constants l,C. -/
theorem uniform_ramified_distortion_of_bounded {d : ℕ} (hd : 2≤d) {R K : ℝ} (hR : 0<R) (hK : 0<K) :
    ∃ l C : ℝ,0<l ∧ 0<C ∧
      ∀ n : ℕ,∀ c : ℂ,∀ A : HyperbolicMultiplierChart d n c,∀ ζ : ℂ,‖ζ‖=1→ζ^(d-1)=1→
      ∀ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) →
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
          (ball ζ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) →
        (∀ μ : ℂ,‖μ-1‖≤R/2→‖P μ-A.ψ 0‖≤K*‖deriv A.ψ 0‖) →
        (∀ μ∈ball (1:ℂ) R,μ≠1→deriv P μ≠0) →
        analyticOrderAt (fun μ=>P μ-P 1) 1=2 →
        (∀ μ : ℂ,‖μ-1‖≤R/16→
          l*‖deriv A.ψ 0‖*‖μ-1‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤C*‖deriv A.ψ 0‖*‖μ-1‖) := by
  let N : ℝ := ((d-1:ℕ):ℝ)
  have hN : 0<N := Nat.cast_pos.2 (by omega)
  let B : ℝ := N*2^(d-1)
  have hB : 0<B := by unfold B;positivity
  let δ := min (1/4:ℝ) (R/(32*B))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hR (by positivity))
  have hδ4 : δ≤1/4 := min_le_left _ _
  let r := min (1/2:ℝ) (R/B)
  have hδr : δ<r := by
    apply lt_min
    · linarith
    · exact (min_le_right _ _).trans_lt (div_lt_div_of_pos_left hR hB (by linarith))
  let ρ := 1-δ
  have hρ : 0≤ρ := by unfold ρ;linarith
  have hρ1 : ρ<1 := by unfold ρ;linarith
  obtain ⟨a,ha,hSchlicht⟩ := schlicht_derivative_lower hρ hρ1
  let M := 8*K/R
  have hM : 0<M := by unfold M;positivity
  let C := max 1 (16*M/R)
  have hC1 : 1≤C := le_max_left _ _
  have hC : 0<C := one_pos.trans_le hC1
  let m := a/(N*(R/32))
  have hm : 0<m := by unfold m;positivity
  let l := Real.exp (-(5*(1+Real.log m⁻¹-Real.log C⁻¹)))
  have hl : 0<l := Real.exp_pos _
  refine ⟨l,C,hl,hC,?_⟩
  intro n c A ζ hζ hζp P hP hMatch hBound hne hOrder
  obtain ⟨hP1,hP2⟩ := order_two_derivative (hP 1 (mem_ball_self hR)) hOrder
  let w := ((ρ:ℝ):ℂ)*ζ
  have hwN : ‖w‖=ρ := by unfold w;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ,hζ,mul_one]
  have hwD : ‖w-ζ‖=δ := by
    unfold w ρ
    rw [show ((1-δ:ℝ):ℂ)*ζ-ζ=(-((δ:ℝ):ℂ))*ζ by push_cast;ring,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,hζ,mul_one]
  have hw01 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hwN ▸ hρ1)
  have hwCap : w∈ball ζ r∩ball (0:ℂ) 1 := ⟨mem_ball_iff_norm.2 (hwD ▸ hδr),hw01⟩
  let u := w^(d-1)
  have huN : ‖u-1‖≤R/32 := by
    have he := norm_pow_sub_pow_le_two (show ‖w‖≤2 by rw [hwN];linarith) (show ‖ζ‖≤2 by rw [hζ];norm_num) (d-1)
    rw [hζp,hwD] at he
    change ‖u-1‖≤R/32
    calc
      _≤B*δ := he
      _≤B*(R/(32*B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _=R/32 := by field_simp
  have hune : u≠1 := by
    have hn : ‖u‖<1 := by unfold u;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (hwN ▸ hρ1) (by omega)
    intro hh;rw [hh,norm_one] at hn;exact (lt_irrefl _) hn
  have hPu : AnalyticAt ℂ P u := hP u (mem_ball_iff_norm.2 (by linarith))
  have hInj : InjOn A.ψ (ball (0:ℂ) 1) := fun x hx y hy h=>by rw [← A.left_inverse hx,← A.left_inverse hy,h]
  let D := deriv A.ψ 0
  have hD : D≠0 := A.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDn : 0<‖D‖ := norm_pos_iff.2 hD
  have hAnchor0 : a*‖D‖≤‖deriv A.ψ w‖ := hSchlicht A.ψ A.ψ_analytic hInj w hwN.le
  have hEqw : (fun v : ℂ=>P (v^(d-1)))=ᶠ[𝓝 w] A.ψ :=
    ((isOpen_ball.inter isOpen_ball).eventually_mem hwCap).mono hMatch
  have hDerivw : deriv A.ψ w=deriv P u*(((d-1:ℕ):ℂ)*w^(d-1-1)) := by
    symm
    exact ((hPu.differentiableAt.hasDerivAt.comp w (hasDerivAt_pow (d-1) w)).congr_of_eventuallyEq hEqw.symm).deriv.symm
  have hAnchor1 : a*‖D‖≤‖deriv P u‖*N := by
    rw [hDerivw,norm_mul,norm_mul,norm_pow,Complex.norm_natCast] at hAnchor0
    refine hAnchor0.trans ?_
    have hwp : ‖w‖^(d-1-1)≤1 := pow_le_one₀ (norm_nonneg _) (hwN ▸ hρ1.le)
    change ‖deriv P u‖*(N*‖w‖^(d-1-1))≤_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN.le hwp) (norm_nonneg _)
  have hPa : AnalyticOnNhd ℂ P (ball (1:ℂ) (R/2)) := hP.mono (ball_subset_ball (by linarith))
  have hB' : ∀ v∈ball (1:ℂ) (R/2),‖P v-A.ψ 0‖≤K*‖D‖ :=
    fun v hv=>hBound v (mem_ball_iff_norm.1 hv).le
  have hUpper : ∀ v : ℂ,‖v-1‖≤R/4→‖deriv P v‖≤M*‖D‖ := by
    intro v hv
    have hder := analytic_derivative_bound_on_subdisk (half_pos hR) (norm_nonneg D) hK.le hPa hB'
      (w:=v) (show ‖v-1‖≤R/2/2 by linarith)
    exact hder.trans_eq (by unfold M;ring)
  have hGder : ∀ v∈closedBall (1:ℂ) (R/8),‖deriv (deriv P) v‖≤C*‖D‖ := by
    intro v hv
    have hGa := (hP.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (show R/4≤R by linarith))
    have hgb : ∀ v∈ball (1:ℂ) (R/4),‖deriv P v-0‖≤M*‖D‖ := by
      intro v hv;simpa only [sub_zero] using hUpper v (mem_ball_iff_norm.1 hv).le
    have h := analytic_derivative_bound_on_subdisk (show 0<R/4 by positivity) (norm_nonneg _) hM.le hGa hgb
      (w:=v) (show ‖v-1‖≤R/4/2 by have hh := mem_closedBall_iff_norm.1 hv;linarith)
    exact h.trans (mul_le_mul_of_nonneg_right ((show 4*M/(R/4)=16*M/R by ring) ▸ le_max_right 1 (16*M/R)) (norm_nonneg _))
  have hDiffDer : ∀ v∈closedBall (1:ℂ) (R/8),DifferentiableAt ℂ (deriv P) v := fun v hv=>
    ((hP.deriv_of_isOpen isOpen_ball) v (closedBall_subset_ball (by linarith) hv)).differentiableAt
  have hGnorm : ∀ v∈closedBall (1:ℂ) (R/8),‖deriv P v‖≤C*‖D‖*‖v-1‖ := by
    intro v hv
    have hh := (convex_closedBall (1:ℂ) (R/8)).norm_image_sub_le_of_norm_deriv_le hDiffDer hGder
      (mem_closedBall_self (by positivity)) hv
    simpa only [hP1,sub_zero] using hh
  let g := fun v:ℂ=>dslope (deriv P) 1 v/D
  have hg : AnalyticOnNhd ℂ g (ball (1:ℂ) (R/8)) := by
    intro v hv
    have hder := (hP.deriv_of_isOpen isOpen_ball)
    by_cases h : v=1
    · subst v
      exact ((hder 1 (mem_ball_self hR)).dslope 1).fun_div analyticAt_const hD
    · have hh : AnalyticAt ℂ (fun s : ℂ => (deriv P s-deriv P 1)/(s-1)/D) v :=
        (((hder v (ball_subset_ball (by linarith) hv)).fun_sub analyticAt_const).fun_div
          (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.2 h)).fun_div analyticAt_const hD
      apply hh.congr
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      unfold g
      rw [dslope_of_ne _ hy,slope_def_field]
  have hgEq : ∀ v : ℂ,v≠1→deriv P v=(v-1)*(g v*D) := by
    intro v hv
    unfold g
    rw [dslope_of_ne _ hv,slope_def_field,hP1,sub_zero,div_mul_cancel₀ _ hD,mul_comm (v-1),div_mul_cancel₀ _ (sub_ne_zero.2 hv)]
  have hgne : ∀ v∈ball (1:ℂ) (R/8),g v≠0 := by
    intro v hv
    by_cases h : v=1
    · subst v;unfold g;rw [dslope_same];exact div_ne_zero hP2 hD
    · intro hz
      have hh := hgEq v h
      rw [hz,zero_mul,mul_zero] at hh
      exact hne v (ball_subset_ball (by linarith) hv) h hh
  have hgUpper : ∀ v∈ball (1:ℂ) (R/8),‖g v‖≤C := by
    intro v hv
    by_cases h : v=1
    · subst v
      unfold g;rw [dslope_same,norm_div]
      exact (div_le_iff₀ hDn).2 (hGder 1 (mem_closedBall_self (by positivity)))
    · have hh := hGnorm v (ball_subset_closedBall hv)
      rw [hgEq v h,norm_mul,norm_mul] at hh
      have hpos : 0<‖v-1‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
      have hmul : ‖g v‖*‖D‖≤C*‖D‖ := by
        apply (mul_le_mul_iff_of_pos_left hpos).1
        simpa [mul_comm,mul_left_comm,mul_assoc] using hh
      exact (mul_le_mul_iff_of_pos_right hDn).1 hmul
  have hAnchor : m≤‖g u‖ := by
    rw [hgEq u hune,norm_mul,norm_mul] at hAnchor1
    have hAux : a*‖D‖≤(N*(R/32))*(‖g u‖*‖D‖) := hAnchor1.trans (by
      calc
        _≤(R/32)*(‖g u‖*‖D‖)*N := by gcongr
        _=_ := by ring)
    have hh : a≤N*(R/32)*‖g u‖ := (mul_le_mul_iff_of_pos_right hDn).1 (by simpa [mul_assoc] using hAux)
    exact (div_le_iff₀ (show 0<N*(R/32) by positivity)).2 (by simpa [mul_comm] using hh)
  intro μ hμ
  have hlower := nonvanishing_lower_of_upper_anchor (show 0<R/8 by positivity) hC1 hm hg hgne hgUpper
    (u:=u) (z:=μ) (show ‖u-1‖≤R/8/4 by linarith) hAnchor (show ‖μ-1‖≤R/8/2 by linarith)
  have hupp := hGnorm μ (mem_closedBall_iff_norm.2 (by linarith))
  refine ⟨?_,hupp⟩
  by_cases he : μ=1
  · subst μ;simp [hP1]
  · rw [hgEq μ he,norm_mul,norm_mul]
    change l≤‖g μ‖ at hlower
    calc
      _=‖μ-1‖*(l*‖D‖) := by ring
      _≤_ := by gcongr


open UnboundedFiniteOrbitArea UnboundedCenterOmission

/-- Genuine primitive or co-root chart: a fixed degree admits a
common multiplier-one extension radius and two-sided derivative
bound proportional to |μ−1|. The exact marked period-n
multiplier-one point, arbitrary sheet and component all occur only
after the uniform constants. The same explicit cusp/noncriticality
inputs as the satellite-root theorem are used. -/
theorem actual_uniform_genuine_root_chart
    (hU : CuspUniformization) (hGB : GaussBonnet) {d : ℕ} (hd : 2≤d)
    (hNoncrit : ∃ R : ℝ,0<R ∧ ∀ n : ℕ,0<n →
      ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}),∀ γ : ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    ∃ R l C : ℝ,0<R ∧ 0<l ∧ 0<C ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n→∀ A : HyperbolicMultiplierChart d n c,
      ∀ F : ℂ→ℂ,ContinuousOn F (closedBall (0:ℂ) 1)→ EqOn F A.ψ (ball 0 1)→
      ∀ ζ : ℂ,‖ζ‖=1→ζ^(d-1)=1→
      ∀ z : ℂ,ExactPeriodicPoint d (F ζ) z n→cycleMultiplier d (F ζ) z n=1→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
          (ball ζ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        (∀ μ∈ball (1:ℂ) R, μ≠1→∃ z' : ℂ,ExactPeriodicPoint d (P μ) z' n ∧ cycleMultiplier d (P μ) z' n=μ) ∧
        analyticOrderAt (fun μ=>P μ-P 1) 1=2 ∧
        (∀ μ : ℂ,‖μ-1‖≤R/16→
          l*‖deriv A.ψ 0‖*‖μ-1‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤C*‖deriv A.ψ 0‖*‖μ-1‖) := by
  obtain ⟨η,hη,hGap⟩ := actual_uniform_repelling_center_gap hU hGB
  obtain ⟨R0,hR0,hN⟩ := hNoncrit
  let E := Real.exp (Real.log (1+η)/3)
  have hE : 1<E := Real.one_lt_exp_iff.2 (div_pos (Real.log_pos (by linarith)) (by norm_num))
  let R := min R0 (min (1/2:ℝ) (E-1))
  have hR : 0<R := lt_min hR0 (lt_min (by norm_num) (sub_pos.2 hE))
  have hRsmall : R≤1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRgap : 1+R≤E := by have h := (min_le_right R0 _).trans (min_le_right (1/2:ℝ) (E-1));linarith
  let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  let δ := min (1/4:ℝ) (R/(8*(((d-1:ℕ):ℝ)*2^(d-1))))
  let B := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
  let K := Real.exp (5*(1+Real.log B-Real.log (1/8:ℝ)))
  have hDen : 0<((d-1:ℕ):ℝ)*2^(d-1) := by have hh : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  have hr : 0<r := lt_min (by norm_num) (div_pos hR hDen)
  obtain ⟨l,C,hl,hC,hDistort⟩ := uniform_ramified_distortion_of_bounded hd hR (Real.exp_pos _ : 0<K)
  refine ⟨R,l,C,hR,hl,hC,?_⟩
  intro n c hc A F hF hEq ζ hζ hζpow z hz hm
  have hn : 0<n := hz.1
  have hRoot : F ζ∉connectedComponentIn (hyperbolicLocus d) c := by
    intro h
    have hcH : F ζ∈hyperbolicLocus d := connectedComponentIn_subset _ _ h
    exact no_unit_multiplier_on_hyperbolic hd hcH hz.periodic (by rw [hm,norm_one])
  have hCenter : ∀ v : ℂ,ExactPeriodicPoint d (A.ψ 0) v n →
      1<‖cycleMultiplier d (A.ψ 0) v n‖→1+η≤‖cycleMultiplier d (A.ψ 0) v n‖ :=
    fun v hv h=>hGap d n hd (A.ψ 0) v (A.ψ_zero.symm ▸ A.center_exact) hv h
  have hcrit : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}),∀ γ' : ℂ→ℂ,
      γ' v.1=v.2→AnalyticAt ℂ γ' v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ' a) n=γ' a) →
      deriv (fun a=>cycleMultiplier d a (γ' a) n) v.1≠0 :=
    fun v hv=>hN n hn v ⟨hv.1,ball_subset_ball (min_le_left _ _) hv.2.1,hv.2.2⟩
  obtain ⟨P,hP,hP1,hMatch,hMarks,hPne⟩ :=
    actual_neutral_component_chart_continuation_regular hd hR hc A hF hEq hζ hζpow hcrit
  have hOm := actual_neutral_chart_omits_inner_center hd A hη hR hRsmall hRgap hCenter (hP1 ▸ hRoot) hMarks
  have hBound0 := actual_neutral_chart_upper_of_center_omission hd hR A hζ hζpow hP hMatch hOm
  have hBound : ∀ μ : ℂ,‖μ-1‖≤R/2→‖P μ-A.ψ 0‖≤K*‖deriv A.ψ 0‖ :=
    fun μ h=> (hBound0 μ h).trans_eq (mul_comm _ _)
  have hOrder := (actual_genuine_root_chart_order hd hc A hF hEq hζ hζpow rfl hz hm hr
    (hP 1 (mem_ball_self hR)) hMatch).2
  rw [← hP1] at hOrder
  exact ⟨P,hP,hP1,hMatch,hMarks,hOrder,hDistort n c A ζ hζ hζpow P hP hMatch hBound hPne hOrder⟩

end GeneralMultibrot.UnboundedRamifiedChart
