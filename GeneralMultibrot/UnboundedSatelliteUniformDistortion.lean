/-
Private GeneralMultibrot research development.
Quantitative univalence of genuine satellite root charts from an
actual normalized bounded extension and regular multiplier projection.
-/
module
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.UnboundedSatelliteChildChart
public import GeneralMultibrot.UnboundedFiniteOrbitArea

@[expose] public section

noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedSatelliteUniformDistortion
open UnboundedChartDistortion UnboundedMarkedMultiplierCover

/-- The genuine local child chart identifies the value of the
derivative of any wider inverse-multiplier continuation at its marked
root. In particular this derivative is nonzero. -/
theorem wide_satellite_chart_regular_at_root {d : ℕ} (_hd : 2≤d) {r R : ℝ} (hr : 0<r) (hR : 0<R)
    {P L f : ℂ→ℂ} (hP : AnalyticOnNhd ℂ P (ball (1:ℂ) R))
    (hL : AnalyticAt ℂ L 1) (hLd : deriv L 1≠0)
    (hMatch : EqOn (fun w : ℂ=>P (w^(d-1))) f (ball 1 r∩ball 0 1))
    {s : ℝ} (hs : 0<s) (hLocal : EqOn L f (ball 1 s∩ball 0 1)) :
    deriv P 1≠0 := by
  let Q := fun w : ℂ=>P (w^(d-1))
  have h1P : AnalyticAt ℂ P 1 := hP 1 (mem_ball_self hR)
  have hpAt : AnalyticAt ℂ P ((1:ℂ)^(d-1)) := by simpa using h1P
  have hpow : AnalyticAt ℂ (fun w : ℂ=>w^(d-1)) 1 := analyticAt_id.fun_pow _
  have hQ : AnalyticAt ℂ Q 1 := hpAt.comp (f:=fun w : ℂ=>w^(d-1)) hpow
  obtain ⟨u,hu,hA⟩ := Metric.eventually_nhds_iff_ball.1 (hQ.eventually_analyticAt.and hL.eventually_analyticAt)
  let t := min (1/2:ℝ) (min r (min s u))
  have ht : 0<t := lt_min (by norm_num) (lt_min hr (lt_min hs hu))
  have htr : t≤r := (min_le_right _ _).trans (min_le_left _ _)
  have hts : t≤s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htu : t≤u := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht2 : t≤1/2 := min_le_left _ _
  let x : ℂ:= ((1-t/2:ℝ):ℂ)
  have hx1 : ‖x-1‖=t/2 := by
    unfold x
    rw [show ((1-t/2:ℝ):ℂ)-1=(-((t/2:ℝ):ℂ)) by push_cast;ring,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos ht)]
  have hx0 : ‖x‖=1-t/2 := by unfold x;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hxt : x∈ball (1:ℂ) t := mem_ball_iff_norm.2 (hx1 ▸ by linarith)
  have hxB : x∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hx0 ▸ by linarith)
  have hxOpen : IsOpen (ball (1:ℂ) t∩ball 0 1) := isOpen_ball.inter isOpen_ball
  have he : Q=ᶠ[𝓝 x] L := by
    filter_upwards [hxOpen.eventually_mem ⟨hxt,hxB⟩] with v hv
    exact (hMatch ⟨ball_subset_ball htr hv.1,hv.2⟩).trans (hLocal ⟨ball_subset_ball hts hv.1,hv.2⟩).symm
  have haQ : AnalyticOnNhd ℂ Q (ball (1:ℂ) t) := fun v hv=>(hA v (ball_subset_ball htu hv)).1
  have haL : AnalyticOnNhd ℂ L (ball (1:ℂ) t) := fun v hv=>(hA v (ball_subset_ball htu hv)).2
  have heq := haQ.eqOn_of_preconnected_of_eventuallyEq haL (convex_ball _ _).isPreconnected hxt he
  have heq1 : Q=ᶠ[𝓝 (1:ℂ)] L := (isOpen_ball.eventually_mem (mem_ball_self ht)).mono heq
  have hdQ : HasDerivAt Q (deriv P 1*((d-1:ℕ):ℂ)) 1 := by
    have hdp : HasDerivAt (fun w : ℂ=>w^(d-1)) ((d-1:ℕ):ℂ) 1 := by
      simpa using hasDerivAt_pow (d-1) (1:ℂ)
    have hh : HasDerivAt P (deriv P 1) ((1:ℂ)^(d-1)) := by simpa using h1P.differentiableAt.hasDerivAt
    exact hh.comp 1 hdp
  have hval := (hdQ.congr_of_eventuallyEq heq1.symm).deriv
  intro hn
  rw [hn,zero_mul] at hval
  exact hLd hval

/-- A genuine satellite root continuation has normalized lower and
upper derivative estimates on a common disk, and a quantitative
uniform injectivity radius. The constants depend on d,R,K only.
Every actual component and every period is quantified *after* them. -/
theorem uniform_satellite_distortion_of_bounded {d : ℕ} (hd : 2≤d) {R K : ℝ} (hR : 0<R) (hK : 0<K) :
    ∃ l M t : ℝ,0<l ∧ 0<M ∧ 0<t ∧ t≤R/8 ∧
      ∀ n : ℕ,∀ c : ℂ,∀ A : HyperbolicMultiplierChart d n c,∀ ζ : ℂ,‖ζ‖=1→ζ^(d-1)=1→
      ∀ P : ℂ→ℂ, AnalyticOnNhd ℂ P (ball 1 R) →
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
        (ball ζ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) →
      (∀ μ : ℂ,‖μ-1‖≤R/2→‖P μ-A.ψ 0‖≤K*‖deriv A.ψ 0‖) →
      (∀ μ∈ball (1:ℂ) R,deriv P μ≠0) →
      (∀ μ : ℂ,‖μ-1‖≤R/8→l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖) ∧
      (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
        l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
      InjOn P (closedBall (1:ℂ) t) := by
  let N : ℝ := ((d-1:ℕ):ℝ)
  have hN : 0<N := Nat.cast_pos.2 (by omega)
  let B : ℝ := N*2^(d-1)
  have hB : 0<B := by unfold B;positivity
  let δ := min (1/4:ℝ) (R/(16*B))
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
  let M := max 1 (8*K/R)
  have hM1 : 1≤M := le_max_left _ _
  have hM : 0<M := one_pos.trans_le hM1
  let m := a/N
  have hm : 0<m := div_pos ha hN
  let l := Real.exp (-(5*(1+Real.log m⁻¹-Real.log M⁻¹)))
  have hl : 0<l := Real.exp_pos _
  let C := 16*M/R
  have hC : 0<C := by unfold C; positivity
  let t := min (R/8) (l/(2*C))
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have ht8 : t≤R/8 := min_le_left _ _
  have htC : C*t≤l/2 := by
    have h := min_le_right (R/8) (l/(2*C))
    unfold t
    calc
      _≤C*(l/(2*C)) := mul_le_mul_of_nonneg_left h hC.le
      _=l/2 := by field_simp
  refine ⟨l,M,t,hl,hM,ht,ht8,?_⟩
  intro n c A ζ hζ hζp P hP hMatch hBound hne
  let w := ((ρ:ℝ):ℂ)*ζ
  have hwN : ‖w‖=ρ := by unfold w;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ,hζ,mul_one]
  have hwD : ‖w-ζ‖=δ := by
    unfold w ρ
    rw [show ((1-δ:ℝ):ℂ)*ζ-ζ=(-((δ:ℝ):ℂ))*ζ by push_cast;ring,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,hζ,mul_one]
  have hw01 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hwN ▸ hρ1)
  have hwCap : w∈ball ζ r∩ball (0:ℂ) 1 := ⟨mem_ball_iff_norm.2 (hwD ▸ hδr),hw01⟩
  let u := w^(d-1)
  have huN : ‖u-1‖≤R/16 := by
    have he := norm_pow_sub_pow_le_two (show ‖w‖≤2 by rw [hwN];linarith) (show ‖ζ‖≤2 by rw [hζ];norm_num) (d-1)
    rw [hζp,hwD] at he
    change ‖u-1‖≤R/16
    calc
      _≤B*δ := he
      _≤B*(R/(16*B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _=R/16 := by field_simp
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
  have hAnchor : m≤‖deriv P u/D‖ := by
    rw [norm_div]
    apply (le_div_iff₀ hDn).2
    unfold m
    calc
      _=a*‖D‖/N := by ring
      _≤‖deriv P u‖ := (div_le_iff₀ hN).2 hAnchor1
  have hPa : AnalyticOnNhd ℂ P (ball (1:ℂ) (R/2)) := hP.mono (ball_subset_ball (by linarith))
  have hB' : ∀ v∈ball (1:ℂ) (R/2),‖P v-A.ψ 0‖≤K*‖D‖ :=
    fun v hv=>hBound v (mem_ball_iff_norm.1 hv).le
  have hUpper : ∀ v : ℂ,‖v-1‖≤R/4→‖deriv P v‖≤M*‖D‖ := by
    intro v hv
    have hder := analytic_derivative_bound_on_subdisk (half_pos hR) (norm_nonneg D) hK.le hPa hB'
      (w:=v) (show ‖v-1‖≤R/2/2 by linarith)
    exact hder.trans (mul_le_mul_of_nonneg_right ((show 4*K/(R/2)=8*K/R by ring) ▸ le_max_right 1 (8*K/R)) (norm_nonneg _))
  let g := fun μ : ℂ=>deriv P μ/D
  have hg : AnalyticOnNhd ℂ g (ball (1:ℂ) (R/4)) := fun v hv=>
    ((hP.deriv_of_isOpen isOpen_ball) v (ball_subset_ball (by linarith) hv)).fun_div analyticAt_const hD
  have hgne : ∀ v∈ball (1:ℂ) (R/4),g v≠0 := fun v hv=>
    div_ne_zero (hne v (ball_subset_ball (by linarith) hv)) hD
  have hgUpper : ∀ v∈ball (1:ℂ) (R/4),‖g v‖≤M := by
    intro v hv
    unfold g
    rw [norm_div]
    exact (div_le_iff₀ hDn).2 (hUpper v (mem_ball_iff_norm.1 hv).le)
  have hLower : ∀ v : ℂ,‖v-1‖≤R/8→l*‖D‖≤‖deriv P v‖ ∧ ‖deriv P v‖≤M*‖D‖ := by
    intro v hv
    have h := nonvanishing_lower_of_upper_anchor (show 0<R/4 by positivity) hM1 hm hg hgne hgUpper
      (u:=u) (z:=v) (show ‖u-1‖≤R/4/4 by linarith) hAnchor (show ‖v-1‖≤R/4/2 by linarith)
    change l≤‖deriv P v/D‖ at h
    rw [norm_div] at h
    exact ⟨(le_div_iff₀ hDn).1 h,hUpper v (by linarith)⟩
  refine ⟨hLower,?_⟩
  have hGder : ∀ v∈closedBall (1:ℂ) (R/8),‖deriv (deriv P) v‖≤C*‖D‖ := by
    intro v hv
    have hGa := (hP.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (show R/4≤R by linarith))
    have hgb : ∀ v∈ball (1:ℂ) (R/4),‖deriv P v-0‖≤M*‖D‖ := by
      intro v hv;simpa only [sub_zero] using hUpper v (mem_ball_iff_norm.1 hv).le
    have h := analytic_derivative_bound_on_subdisk (show 0<R/4 by positivity) (norm_nonneg _) hM.le hGa hgb
      (w:=v) (show ‖v-1‖≤R/4/2 by have hh := mem_closedBall_iff_norm.1 hv;linarith)
    exact h.trans_eq (by unfold C;ring)
  have hDiffDer : ∀ v∈closedBall (1:ℂ) (R/8),DifferentiableAt ℂ (deriv P) v := fun v hv=>
    ((hP.deriv_of_isOpen isOpen_ball) v (closedBall_subset_ball (by linarith) hv)).differentiableAt
  have hDerClose : ∀ v∈closedBall (1:ℂ) t,‖deriv P v-deriv P 1‖≤l/2*‖D‖ := by
    intro v hv
    have hh := (convex_closedBall (1:ℂ) (R/8)).norm_image_sub_le_of_norm_deriv_le hDiffDer hGder
      (mem_closedBall_self (by positivity)) (closedBall_subset_closedBall ht8 hv)
    have hvn := mem_closedBall_iff_norm.1 hv
    exact hh.trans (calc
      _≤C*‖D‖*t := mul_le_mul_of_nonneg_left hvn (by positivity)
      _=C*t*‖D‖ := by ring
      _≤l/2*‖D‖ := mul_le_mul_of_nonneg_right htC (norm_nonneg _))
  have hDiff : ∀ v∈closedBall (1:ℂ) t,DifferentiableAt ℂ P v := fun v hv=>
    (hP v (closedBall_subset_ball (by linarith) hv)).differentiableAt
  let E := deriv P 1
  let L := fun v : ℂ=>P v-E*v
  have hLder : ∀ v∈closedBall (1:ℂ) t,HasDerivAt L (deriv P v-E) v :=
    fun v hv=>(hP v (closedBall_subset_ball (by linarith : t<R) hv)).differentiableAt.hasDerivAt.sub
      (by simpa only [id_eq,mul_one] using (hasDerivAt_id v).const_mul E)
  have hLdiff : ∀ v∈closedBall (1:ℂ) t,DifferentiableAt ℂ L v :=
    fun v hv=>(hLder v hv).differentiableAt
  have hLbound : ∀ v∈closedBall (1:ℂ) t,‖deriv L v‖≤l/2*‖D‖ := by
    intro v hv
    rw [(hLder v hv).deriv]
    exact hDerClose v hv
  have hPbound : ∀ v∈closedBall (1:ℂ) t,‖deriv P v‖≤M*‖D‖ :=
    fun v hv=>hUpper v ((mem_closedBall_iff_norm.1 hv).trans (by linarith))
  have hSecant : ∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
      l/2*‖D‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖D‖*‖x-y‖ := by
    intro x hx y hy
    have hU := (convex_closedBall (1:ℂ) t).norm_image_sub_le_of_norm_deriv_le hDiff hPbound hy hx
    have hL := (convex_closedBall (1:ℂ) t).norm_image_sub_le_of_norm_deriv_le hLdiff hLbound hy hx
    refine ⟨?_,hU⟩
    have hE := (hLower 1 (by rw [sub_self,norm_zero];positivity)).1
    have he : ‖E*(x-y)‖≤‖P x-P y‖+‖L x-L y‖ := by
      have h := norm_sub_le (P x-P y) (L x-L y)
      convert h using 2; unfold L; ring
    rw [norm_mul] at he
    have hmul := mul_le_mul_of_nonneg_right hE (norm_nonneg (x-y))
    change l*‖D‖≤‖E‖ at hE
    nlinarith
  refine ⟨hSecant,?_⟩
  intro x hx y hy hxy
  have h := (hSecant x hx y hy).1
  rw [hxy,sub_self,norm_zero] at h
  by_contra hne'
  have hh := norm_pos_iff.2 (sub_ne_zero.2 hne')
  have hPos : 0<l/2*‖D‖*‖x-y‖ := by positivity
  linarith


open UnboundedFiniteOrbitArea UnboundedCenterOmission

/-- Uniform actual satellite-root chart theorem. The universal
repelling-center gap, true periodic-root monodromy, actual inner
center omission, genuine local child multiplier equality, and
uniform two-sided derivative estimates are assembled. Only
classical cusp uniformization/Gauss-Bonnet and the specified
uniform near-one multiplier noncriticality remain hypotheses. -/
theorem actual_uniform_satellite_root_chart
    (hU : CuspUniformization) (hGB : GaussBonnet) {d : ℕ} (hd : 2≤d)
    (hNoncrit : ∃ R : ℝ,0<R ∧ ∀ n : ℕ,0<n →
      ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}),∀ γ : ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    ∃ R l M t : ℝ,0<R ∧ 0<l ∧ 0<M ∧ 0<t ∧ t≤R/8 ∧
      ∀ p q : ℕ,2≤q → ∀ c0 z : ℂ,ExactPeriodicPoint d c0 z p →
      IsPrimitiveRoot (cycleMultiplier d c0 z p) q →
      ∀ c : ℂ,c∈attractingPeriodLocus d (p*q) → ∀ A : HyperbolicMultiplierChart d (p*q) c,
      ∀ F : ℂ→ℂ, ContinuousOn F (closedBall (0:ℂ) 1) → EqOn F A.ψ (ball 0 1) →
      F 1=c0 →
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=c0 ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        (∀ μ∈ball (1:ℂ) R, μ≠1→∃ z' : ℂ,ExactPeriodicPoint d (P μ) z' (p*q) ∧ cycleMultiplier d (P μ) z' (p*q)=μ) ∧
        (∀ μ : ℂ,‖μ-1‖≤R/8→l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖) ∧
        (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
          l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
        InjOn P (closedBall (1:ℂ) t) := by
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
  obtain ⟨l,M,t,hl,hM,ht,htR,hDistort⟩ := uniform_satellite_distortion_of_bounded hd hR (Real.exp_pos _ : 0<K)
  refine ⟨R,l,M,t,hR,hl,hM,ht,htR,?_⟩
  intro p q hq c0 z hz hμ c hc A F hF hEq hF1
  have hn : 0<p*q := Nat.mul_pos hz.1 (by omega)
  have hμne : cycleMultiplier d c0 z p≠1 := by
    intro he
    have h := (hμ.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) h)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hμne
  have hRoot : F 1∉connectedComponentIn (hyperbolicLocus d) c := by
    intro h
    have hcH : c0∈hyperbolicLocus d := hF1 ▸ connectedComponentIn_subset _ _ h
    exact no_unit_multiplier_on_hyperbolic hd hcH hz.periodic (Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega))
  have hCenter : ∀ v : ℂ,ExactPeriodicPoint d (A.ψ 0) v (p*q) →
      1<‖cycleMultiplier d (A.ψ 0) v (p*q)‖→1+η≤‖cycleMultiplier d (A.ψ 0) v (p*q)‖ :=
    fun v hv h=>hGap d (p*q) hd (A.ψ 0) v (A.ψ_zero.symm ▸ A.center_exact) hv h
  have hcrit : ∀ v∈exactMarkedLocus d (p*q) (ball (1:ℂ) R\{1}),∀ γ' : ℂ→ℂ,
      γ' v.1=v.2→AnalyticAt ℂ γ' v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ' a) (p*q)=γ' a) →
      deriv (fun a=>cycleMultiplier d a (γ' a) (p*q)) v.1≠0 :=
    fun v hv=>hN (p*q) hn v ⟨hv.1,ball_subset_ball (min_le_left _ _) hv.2.1,hv.2.2⟩
  obtain ⟨P,hP,hP1,hMatch,hMarks,hPne⟩ :=
    actual_neutral_component_chart_continuation_regular hd hR hc A hF hEq (ζ:=1) (by simp) (by simp) hcrit
  have hOm := actual_neutral_chart_omits_inner_center hd A hη hR hRsmall hRgap hCenter (hP1 ▸ hRoot) hMarks
  have hBound0 := actual_neutral_chart_upper_of_center_omission hd hR A (ζ:=1) (by simp) (by simp) hP hMatch hOm
  have hBound : ∀ μ : ℂ,‖μ-1‖≤R/2→‖P μ-A.ψ 0‖≤K*‖deriv A.ψ 0‖ :=
    fun μ h=> (hBound0 μ h).trans_eq (mul_comm _ _)
  obtain ⟨L,Psmall,s,hs,hL,hL0,hLd,hPsmall0,hPsmall,hPsmalld,hval,hlocal,hSat⟩ :=
    UnboundedSatelliteChildChart.actual_satellite_child_chart_matches hd hq hz hμ hγ0 hγ hfix hc A hF hEq hF1
  have hAtone := wide_satellite_chart_regular_at_root hd hr hR hP
    (hPsmall 1 (mem_ball_self hs)) hPsmalld hMatch hs hlocal
  have hAll : ∀ μ∈ball (1:ℂ) R,deriv P μ≠0 := by
    intro μ hμb
    by_cases h : μ=1
    · rwa [h]
    · exact hPne μ hμb h
  obtain ⟨hDer,hSec,hInj⟩ :=
    hDistort (p*q) c A 1 (by simp) (by simp) P hP hMatch hBound hAll
  exact ⟨P,hP,hP1.trans hF1,hMatch,hMarks,hDer,hSec,hInj⟩

end GeneralMultibrot.UnboundedSatelliteUniformDistortion
