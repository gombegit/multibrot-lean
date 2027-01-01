/- Quantitative uniform univalence at arbitrary unit multiplier, not just multiplier one. -/
module
public import GeneralMultibrot.UnboundedSatelliteUniformDistortion
public import GeneralMultibrot.UnboundedOffOneCollar

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedOffOneUniformInjectivity
open UnboundedChartDistortion UnboundedMarkedMultiplierCover UnboundedSatelliteUniformDistortion UnboundedOffOneCollar

/-- A genuine satellite root continuation has normalized lower and
upper derivative estimates on a common disk, and a quantitative
uniform injectivity radius. The constants depend on d,R,K only.
Every actual component and every period is quantified *after* them. -/
theorem uniform_unit_distortion_of_bounded {d : ℕ} (hd : 2≤d) {R K : ℝ} (hR : 0<R) (hK : 0<K) :
    ∃ l M t : ℝ,0<l ∧ 0<M ∧ 0<t ∧ t≤R/8 ∧
      ∀ n : ℕ,∀ c : ℂ,∀ A : HyperbolicMultiplierChart d n c,∀ ζ ξ : ℂ,‖ζ‖=1→ζ^(d-1)=ξ→
      ∀ P : ℂ→ℂ, AnalyticOnNhd ℂ P (ball ξ R) →
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
        (ball ζ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) →
      (∀ μ : ℂ,‖μ-ξ‖≤R/2→‖P μ-A.ψ 0‖≤K*‖deriv A.ψ 0‖) →
      (∀ μ∈ball ξ R,deriv P μ≠0) →
      (∀ μ : ℂ,‖μ-ξ‖≤R/8→l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖) ∧
      (∀ x∈closedBall ξ t,∀ y∈closedBall ξ t,
        l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
      InjOn P (closedBall ξ t) := by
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
  intro n c A ζ ξ hζ hζp P hP hMatch hBound hne
  let w := ((ρ:ℝ):ℂ)*ζ
  have hwN : ‖w‖=ρ := by unfold w;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ,hζ,mul_one]
  have hwD : ‖w-ζ‖=δ := by
    unfold w ρ
    rw [show ((1-δ:ℝ):ℂ)*ζ-ζ=(-((δ:ℝ):ℂ))*ζ by push_cast;ring,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,hζ,mul_one]
  have hw01 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hwN ▸ hρ1)
  have hwCap : w∈ball ζ r∩ball (0:ℂ) 1 := ⟨mem_ball_iff_norm.2 (hwD ▸ hδr),hw01⟩
  let u := w^(d-1)
  have huN : ‖u-ξ‖≤R/16 := by
    have he := norm_pow_sub_pow_le_two (show ‖w‖≤2 by rw [hwN];linarith) (show ‖ζ‖≤2 by rw [hζ];norm_num) (d-1)
    rw [hζp,hwD] at he
    change ‖u-ξ‖≤R/16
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
  have hPa : AnalyticOnNhd ℂ P (ball ξ (R/2)) := hP.mono (ball_subset_ball (by linarith))
  have hB' : ∀ v∈ball ξ (R/2),‖P v-A.ψ 0‖≤K*‖D‖ :=
    fun v hv=>hBound v (mem_ball_iff_norm.1 hv).le
  have hUpper : ∀ v : ℂ,‖v-ξ‖≤R/4→‖deriv P v‖≤M*‖D‖ := by
    intro v hv
    have hder := analytic_derivative_bound_on_subdisk (half_pos hR) (norm_nonneg D) hK.le hPa hB'
      (w:=v) (show ‖v-ξ‖≤R/2/2 by linarith)
    exact hder.trans (mul_le_mul_of_nonneg_right ((show 4*K/(R/2)=8*K/R by ring) ▸ le_max_right 1 (8*K/R)) (norm_nonneg _))
  let g := fun μ : ℂ=>deriv P μ/D
  have hg : AnalyticOnNhd ℂ g (ball ξ (R/4)) := fun v hv=>
    ((hP.deriv_of_isOpen isOpen_ball) v (ball_subset_ball (by linarith) hv)).fun_div analyticAt_const hD
  have hgne : ∀ v∈ball ξ (R/4),g v≠0 := fun v hv=>
    div_ne_zero (hne v (ball_subset_ball (by linarith) hv)) hD
  have hgUpper : ∀ v∈ball ξ (R/4),‖g v‖≤M := by
    intro v hv
    unfold g
    rw [norm_div]
    exact (div_le_iff₀ hDn).2 (hUpper v (mem_ball_iff_norm.1 hv).le)
  have hLower : ∀ v : ℂ,‖v-ξ‖≤R/8→l*‖D‖≤‖deriv P v‖ ∧ ‖deriv P v‖≤M*‖D‖ := by
    intro v hv
    have h := nonvanishing_lower_of_upper_anchor (show 0<R/4 by positivity) hM1 hm hg hgne hgUpper
      (u:=u) (z:=v) (show ‖u-ξ‖≤R/4/4 by linarith) hAnchor (show ‖v-ξ‖≤R/4/2 by linarith)
    change l≤‖deriv P v/D‖ at h
    rw [norm_div] at h
    exact ⟨(le_div_iff₀ hDn).1 h,hUpper v (by linarith)⟩
  refine ⟨hLower,?_⟩
  have hGder : ∀ v∈closedBall ξ (R/8),‖deriv (deriv P) v‖≤C*‖D‖ := by
    intro v hv
    have hGa := (hP.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (show R/4≤R by linarith))
    have hgb : ∀ v∈ball ξ (R/4),‖deriv P v-0‖≤M*‖D‖ := by
      intro v hv;simpa only [sub_zero] using hUpper v (mem_ball_iff_norm.1 hv).le
    have h := analytic_derivative_bound_on_subdisk (show 0<R/4 by positivity) (norm_nonneg _) hM.le hGa hgb
      (w:=v) (show ‖v-ξ‖≤R/4/2 by have hh := mem_closedBall_iff_norm.1 hv;linarith)
    exact h.trans_eq (by unfold C;ring)
  have hDiffDer : ∀ v∈closedBall ξ (R/8),DifferentiableAt ℂ (deriv P) v := fun v hv=>
    ((hP.deriv_of_isOpen isOpen_ball) v (closedBall_subset_ball (by linarith) hv)).differentiableAt
  have hDerClose : ∀ v∈closedBall ξ t,‖deriv P v-deriv P ξ‖≤l/2*‖D‖ := by
    intro v hv
    have hh := (convex_closedBall ξ (R/8)).norm_image_sub_le_of_norm_deriv_le hDiffDer hGder
      (mem_closedBall_self (by positivity)) (closedBall_subset_closedBall ht8 hv)
    have hvn := mem_closedBall_iff_norm.1 hv
    exact hh.trans (calc
      _≤C*‖D‖*t := mul_le_mul_of_nonneg_left hvn (by positivity)
      _=C*t*‖D‖ := by ring
      _≤l/2*‖D‖ := mul_le_mul_of_nonneg_right htC (norm_nonneg _))
  have hDiff : ∀ v∈closedBall ξ t,DifferentiableAt ℂ P v := fun v hv=>
    (hP v (closedBall_subset_ball (by linarith) hv)).differentiableAt
  let E := deriv P ξ
  let L := fun v : ℂ=>P v-E*v
  have hLder : ∀ v∈closedBall ξ t,HasDerivAt L (deriv P v-E) v :=
    fun v hv=>(hP v (closedBall_subset_ball (by linarith : t<R) hv)).differentiableAt.hasDerivAt.sub
      (by simpa only [id_eq,mul_one] using (hasDerivAt_id v).const_mul E)
  have hLdiff : ∀ v∈closedBall ξ t,DifferentiableAt ℂ L v :=
    fun v hv=>(hLder v hv).differentiableAt
  have hLbound : ∀ v∈closedBall ξ t,‖deriv L v‖≤l/2*‖D‖ := by
    intro v hv
    rw [(hLder v hv).deriv]
    exact hDerClose v hv
  have hPbound : ∀ v∈closedBall ξ t,‖deriv P v‖≤M*‖D‖ :=
    fun v hv=>hUpper v ((mem_closedBall_iff_norm.1 hv).trans (by linarith))
  have hSecant : ∀ x∈closedBall ξ t,∀ y∈closedBall ξ t,
      l/2*‖D‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖D‖*‖x-y‖ := by
    intro x hx y hy
    have hU := (convex_closedBall ξ t).norm_image_sub_le_of_norm_deriv_le hDiff hPbound hy hx
    have hL := (convex_closedBall ξ t).norm_image_sub_le_of_norm_deriv_le hLdiff hLbound hy hx
    refine ⟨?_,hU⟩
    have hE := (hLower ξ (by rw [sub_self,norm_zero];positivity)).1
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

end GeneralMultibrot.UnboundedOffOneUniformInjectivity
