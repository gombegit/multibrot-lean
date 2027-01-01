/-
Private GeneralMultibrot research development.
Global uniform extension of actual all-degree hyperbolic charts.
The annular actual noncriticality theorem and classical cusp
uniformization/Gauss-Bonnet remain explicit analytic inputs.
-/
module
public import GeneralMultibrot.UnboundedOffOneCollar
public import GeneralMultibrot.UnboundedChartCollarGlue
public import GeneralMultibrot.UnboundedAllSheetRamification

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedGlobalCollar
open UnboundedFiniteOrbitArea UnboundedCenterOmission UnboundedMarkedMultiplierCover
open UnboundedChartDistortion UnboundedOffOneCollar UnboundedChartCollarGlue
open UnboundedRamifiedChart UnboundedAllSheetRamification

/-- The explicit analytic input for continuation about the entire
unit-multiplier circle. Multiplier one itself is allowed to ramify.
Every period is quantified after the common annular width. -/
def UniformAnnularNoncriticality (d : ℕ) : Prop :=
  ∃ a : ℝ,0<a ∧ ∀ n : ℕ,0<n →
    ∀ v∈exactMarkedLocus d n ({μ : ℂ | |‖μ‖-1|<a}\{1}),∀ γ : ℂ→ℂ,
      γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ c in 𝓝 v.1,orbitPoint d c (γ c) n=γ c) →
      deriv (fun c=>cycleMultiplier d c (γ c) n) v.1≠0

/-- Global true hyperbolic-component chart: common annular radius,
normalized value and derivative bounds, all uniform over component
and period. The local inverse charts are the actual marked periodic
projection lifts, matched to the interior normalization and glued
by identity on overlaps, including ramified co-roots. -/
theorem actual_uniform_global_component_collar_regular
    (hU : CuspUniformization) (hGB : GaussBonnet) {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n→∀ A : HyperbolicMultiplierChart d n c,
      ∃ Ψ : ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε)) ∧
        EqOn Ψ A.ψ (ball 0 1) ∧
        (∀ w∈ball (0:ℂ) (1+ε),‖Ψ w-A.ψ 0‖≤C*‖deriv A.ψ 0‖) ∧
        (∀ w : ℂ,‖w‖≤1+ε/2→‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖) ∧
        (∀ x∈connectedComponentIn (hyperbolicLocus d) c,∀ y∈connectedComponentIn (hyperbolicLocus d) c,
          ‖x-y‖≤2*C*‖deriv A.ψ 0‖) ∧
        (∀ w∈ball (0:ℂ) (1+ε),deriv Ψ w=0→w^(d-1)=1 ∧ deriv (deriv Ψ) w≠0) := by
  classical
  obtain ⟨η,hη,hGap⟩ := actual_uniform_repelling_center_gap hU hGB
  obtain ⟨a,ha,hN⟩ := hAnn
  let E := Real.exp (Real.log (1+η)/3)
  have hE : 1<E := Real.one_lt_exp_iff.2 (div_pos (Real.log_pos (by linarith)) (by norm_num))
  let R0 := min a (min (1/2:ℝ) (E-1))
  have hR0 : 0<R0 := lt_min ha (lt_min (by norm_num) (sub_pos.2 hE))
  have hR0a : R0≤a := min_le_left _ _
  have hR0small : R0≤1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hR0gap : 1+R0≤E := by have h := (min_le_right a _).trans (min_le_right (1/2:ℝ) (E-1));linarith
  let X := {ζ : ℂ // ‖ζ‖=1}
  let B : ℝ := ((d-1:ℕ):ℝ)*2^(d-1)
  have hB : 0<B := by unfold B;have hh : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  let R : X→ℝ := fun ζ=>if ζ.1^(d-1)=1 then R0 else min R0 (‖ζ.1^(d-1)-1‖/2)
  have hR : ∀ ζ,0<R ζ := by
    intro ζ
    unfold R
    split_ifs with h
    · exact hR0
    · exact lt_min hR0 (half_pos (norm_pos_iff.2 (sub_ne_zero.2 h)))
  have hRR0 : ∀ ζ,R ζ≤R0 := by
    intro ζ;unfold R;split_ifs
    · rfl
    · exact min_le_left _ _
  let r : X→ℝ := fun ζ=>min (1/2:ℝ) (R ζ/(4*B))
  let δ : X→ℝ := fun ζ=>min (1/4:ℝ) (R ζ/(8*B))
  let K : X→ℝ := fun ζ=>Real.exp (((2-δ ζ)/(δ ζ))*(1-Real.log (1/4:ℝ)))
  let Cζ : X→ℝ := fun ζ=>Real.exp (5*(1+Real.log (K ζ)-Real.log (1/8:ℝ)))
  have hr : ∀ ζ,0<r ζ := fun ζ=>lt_min (by norm_num) (div_pos (hR ζ) (by positivity))
  have hCζ : ∀ ζ,0≤Cζ ζ := fun _=>(Real.exp_pos _).le
  obtain ⟨ε0,C,hε0,hC,hGlue⟩ := uniform_schlicht_collar_glue r Cζ hr hCζ
  let S := sphere (0:ℂ) 1
  let W := ⋃ ζ : X,ball ζ.1 (r ζ)
  have hCover : S⊆W := by
    intro w hw
    let ζ : X := ⟨w,by simpa [S,mem_sphere,dist_zero_right] using hw⟩
    exact mem_iUnion.2 ⟨ζ,mem_ball_self (hr ζ)⟩
  obtain ⟨e,he,hThick⟩ := (isCompact_sphere (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_iUnion fun _=>isOpen_ball) hCover
  let ε := min ε0 (e/2)
  have hε : 0<ε := lt_min hε0 (half_pos he)
  have hεle : ε≤ε0 := min_le_left _ _
  have hεe : ε<e := (min_le_right _ _).trans_lt (by linarith)
  have hCoverage : ∀ w∈ball (0:ℂ) (1+ε),w∈ball (0:ℂ) 1 ∨ w∈W := by
    intro w hw
    by_cases h : w∈ball (0:ℂ) 1
    · exact Or.inl h
    · right
      have hwn : 1≤‖w‖ := le_of_not_gt (fun hh=>h (mem_ball_zero_iff.2 hh))
      have hwne : w≠0 := norm_ne_zero_iff.1 (by linarith)
      obtain ⟨ζ,hζ,hdist⟩ := radial_unit_distance hwne
      apply hThick
      refine mem_thickening_iff.2 ⟨ζ,by rwa [mem_sphere,dist_zero_right],?_⟩
      rw [dist_eq_norm,hdist,abs_of_nonneg (by linarith)]
      have hh := mem_ball_zero_iff.1 hw
      linarith
  refine ⟨ε,C,hε,hC,?_⟩
  intro n c hc A
  have hn : 0<n := by obtain ⟨z,hz,_⟩ := hc;exact hz.1
  have hCenter : ∀ v : ℂ,ExactPeriodicPoint d (A.ψ 0) v n →
      1<‖cycleMultiplier d (A.ψ 0) v n‖→1+η≤‖cycleMultiplier d (A.ψ 0) v n‖ :=
    fun v hv h=>hGap d n hd (A.ψ 0) v (A.ψ_zero.symm ▸ A.center_exact) hv h
  obtain ⟨F,hF,hEq,_,hfront,_⟩ := A.continuous_closedDisk_extension hd hc
  have hInj : InjOn A.ψ (ball (0:ℂ) 1) := fun x hx y hy h=>by rw [← A.left_inverse hx,← A.left_inverse hy,h]
  have hLocal : ∀ ζ : X,∃ G : ℂ→ℂ,AnalyticOnNhd ℂ G (ball ζ.1 (r ζ)) ∧
      EqOn G A.ψ (ball ζ.1 (r ζ)∩ball 0 1) ∧
      (∀ w∈ball ζ.1 (r ζ),‖G w-A.ψ 0‖≤Cζ ζ*‖deriv A.ψ 0‖) ∧
      (∀ w∈ball ζ.1 (r ζ),w^(d-1)≠1→deriv G w≠0) ∧
      (ζ.1^(d-1)=1→deriv G ζ.1≠0 ∨ deriv (deriv G) ζ.1≠0) := by
    intro ζ
    let κ := ζ.1^(d-1)
    have hκ : ‖κ‖=1 := by unfold κ;rw [norm_pow,ζ.2,one_pow]
    have hsmall : R ζ≤1/2 := (hRR0 ζ).trans hR0small
    have hgap : 1+R ζ≤E := by have h := hRR0 ζ;linarith
    have hAnnIn : ball κ (R ζ)⊆{μ : ℂ | |‖μ‖-1|<a} := by
      intro μ hμ
      have hh := mem_ball_iff_norm.1 hμ
      have ht := (hRR0 ζ).trans hR0a
      have hn := abs_norm_sub_norm_le μ κ
      rw [hκ] at hn
      exact hn.trans_lt (hh.trans_le ht)
    have hcrit : ∀ v∈exactMarkedLocus d n (ball κ (R ζ)\{1}),∀ γ : ℂ→ℂ,
        γ v.1=v.2→AnalyticAt ℂ γ v.1→
        (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a)→
        deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0 :=
      fun v hv=>hN n hn v ⟨hv.1,hAnnIn hv.2.1,hv.2.2⟩
    have hL : ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball κ (R ζ)) ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ.1 (r ζ)∩ball 0 1) ∧
        (∀ μ : ℂ,‖μ-κ‖≤R ζ/2→‖P μ-A.ψ 0‖≤Cζ ζ*‖deriv A.ψ 0‖) ∧
        (∀ μ∈ball κ (R ζ),μ≠1→deriv P μ≠0) ∧
        (κ=1→deriv P 1≠0 ∨ analyticOrderAt (fun μ=>P μ-P 1) 1=2) := by
      by_cases h : κ=1
      · have hc1 : ζ.1^(d-1)=1 := h
        have hcrit1 : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) (R ζ)\{1}),∀ γ : ℂ→ℂ,
            γ v.1=v.2→AnalyticAt ℂ γ v.1 →
            (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
            deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0 := by rwa [h] at hcrit
        obtain ⟨P,hP,hP1,hMatch,hMarks,hPne⟩ :=
          actual_neutral_component_chart_continuation_regular hd (hR ζ) hc A hF hEq ζ.2 hc1 hcrit1
        have hb : F ζ.1∈frontier (connectedComponentIn (hyperbolicLocus d) c) := by
          rw [← hfront]
          exact ⟨ζ.1,by rw [mem_sphere,dist_zero_right];exact ζ.2,rfl⟩
        have hbdy : F ζ.1∉connectedComponentIn (hyperbolicLocus d) c := by
          have hh := hb
          rw [frontier,(isOpen_hyperbolicComponent d c).interior_eq] at hh
          exact hh.2
        have hOm := actual_neutral_chart_omits_inner_center hd A hη (hR ζ) hsmall hgap hCenter
          (hP1 ▸ hbdy) hMarks
        have hBnd := actual_neutral_chart_upper_of_center_omission hd (hR ζ) A ζ.2 hc1 hP hMatch hOm
        have hsubR : r ζ≤min (1/2:ℝ) (R ζ/B) := by
          unfold r
          exact min_le_min_left _ ((div_le_div_of_nonneg_left (hR ζ).le hB (by linarith)))
        have hRam := actual_neutral_sheet_ramification hd hc A hF hEq ζ.2 hc1 hb
          (hr ζ) (hP 1 (mem_ball_self (hR ζ))) (hMatch.mono (inter_subset_inter_left _ (ball_subset_ball hsubR)))
        refine ⟨P,h ▸ hP,hMatch.mono (inter_subset_inter_left _ (ball_subset_ball hsubR)),?_,h ▸ hPne,fun _=>hRam⟩
        intro μ hμ
        rw [h] at hμ
        exact (hBnd μ hμ).trans_eq (mul_comm _ _)
      · have hRLe : R ζ≤‖κ-1‖/2 := by unfold R;rw [ite_eq_right (show ζ.1^(d-1)≠1 from h)];exact min_le_right _ _
        have hAvoid : (1:ℂ)∉ball κ (R ζ) := by
          intro h1
          have hd1 := mem_ball_iff_norm.1 h1
          rw [norm_sub_rev] at hd1
          linarith [norm_nonneg (κ-1)]
        have hcrit' : ∀ v∈exactMarkedLocus d n (ball κ (R ζ)),∀ γ : ℂ→ℂ,
            γ v.1=v.2→AnalyticAt ℂ γ v.1 →
            (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
            deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0 :=
          fun v hv=>hcrit v ⟨hv.1,hv.2,(fun hmem=>hAvoid (hmem ▸ hv.2))⟩
        obtain ⟨P,Z,hP,hZ,hMark,hNe,hMatch,hBound⟩ :=
          actual_off_one_component_chart hd hc A hη (hR ζ) hsmall hgap hCenter ζ.2 hAvoid hcrit'
        exact ⟨P,hP,hMatch,fun μ hμ=>(hBound μ hμ).trans_eq (mul_comm _ _),
          fun μ hμ _=>hNe μ hμ,fun hh=>False.elim (h hh)⟩
    obtain ⟨P,hP,hMatch,hBound,hPne,hRam⟩ := hL
    have hPow : ∀ w∈ball ζ.1 (r ζ),‖w^(d-1)-κ‖≤R ζ/2 := by
      intro w hw
      have hwr := mem_ball_iff_norm.1 hw
      have hwN : ‖w‖≤2 := by
        have hh := norm_add_le (w-ζ.1) ζ.1
        rw [sub_add_cancel,ζ.2] at hh
        have hrl : r ζ≤1/2 := min_le_left _ _
        linarith
      have hh := norm_pow_sub_pow_le_two hwN (by rw [ζ.2];norm_num) (d-1)
      calc
        _≤B*‖w-ζ.1‖ := hh
        _≤B*r ζ := mul_le_mul_of_nonneg_left hwr.le hB.le
        _≤B*(R ζ/(4*B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
        _=R ζ/4 := by field_simp
        _≤R ζ/2 := by linarith [hR ζ]
    let G := fun w : ℂ=>P (w^(d-1))
    have hGa : AnalyticOnNhd ℂ G (ball ζ.1 (r ζ)) := by
      intro w hw
      exact (hP _ (mem_ball_iff_norm.2 ((hPow w hw).trans_lt (by linarith [hR ζ])))).comp_of_eq
        (analyticAt_id.fun_pow (d-1)) rfl
    have hGder : ∀ w∈ball ζ.1 (r ζ),deriv G w=deriv P (w^(d-1))*(((d-1:ℕ):ℂ)*w^(d-1-1)) := by
      intro w hw
      exact (((hP _ (mem_ball_iff_norm.2 ((hPow w hw).trans_lt (by linarith [hR ζ])))).differentiableAt.hasDerivAt).comp w
        (hasDerivAt_pow (d-1) w)).deriv
    have hWne : ∀ w∈ball ζ.1 (r ζ),w≠0 := by
      intro w hw h
      have hh := mem_ball_iff_norm.1 hw
      rw [h,zero_sub,norm_neg,ζ.2] at hh
      have hr2 : r ζ≤1/2 := min_le_left _ _
      linarith
    refine ⟨G,hGa,hMatch,fun w hw=>hBound _ (hPow w hw),?_,?_⟩
    · intro w hw hwne
      rw [hGder w hw]
      exact mul_ne_zero (hPne _ (mem_ball_iff_norm.2 ((hPow w hw).trans_lt (by linarith [hR ζ]))) hwne)
        (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ (hWne w hw)))
    · intro hκ1
      rcases hRam hκ1 with hreg | hord
      · left
        rw [hGder ζ.1 (mem_ball_self (hr ζ)),hκ1]
        exact mul_ne_zero hreg (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ (hWne ζ.1 (mem_ball_self (hr ζ)))))
      · right
        let pow := fun w : ℂ=>w^(d-1)
        have hpow : AnalyticAt ℂ pow ζ.1 := analyticAt_id.fun_pow (d-1)
        have hpowd : deriv pow ζ.1≠0 := by
          rw [show deriv pow ζ.1=((d-1:ℕ):ℂ)*ζ.1^(d-1-1) from (hasDerivAt_pow _ _).deriv]
          exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ (hWne ζ.1 (mem_ball_self (hr ζ))))
        have hOrdG : analyticOrderAt (fun w=>G w-G ζ.1) ζ.1=2 := by
          have he : pow ζ.1=1 := hκ1
          have hh := analyticOrderAt_comp_of_deriv_ne_zero (f:=fun μ=>P μ-P 1) hpow hpowd
          rw [he,hord] at hh
          change analyticOrderAt (fun w=>P (pow w)-P (pow ζ.1)) ζ.1=2
          rw [he]
          exact hh
        exact (order_two_derivative (hGa _ (mem_ball_self (hr ζ))) hOrdG).2
  choose G hGa hGe hGb hGreg hGroot using hLocal
  have hLocal0 : ∀ ζ : X,∃ J : ℂ→ℂ,AnalyticOnNhd ℂ J (ball ζ.1 (r ζ)) ∧
      EqOn J A.ψ (ball ζ.1 (r ζ)∩ball 0 1) ∧ ∀ w∈ball ζ.1 (r ζ),‖J w-A.ψ 0‖≤Cζ ζ*‖deriv A.ψ 0‖ :=
    fun ζ=>⟨G ζ,hGa ζ,hGe ζ,hGb ζ⟩
  obtain ⟨Ψ,hΨ0,hΨeq,hΨB0,hGlueLocal⟩ := hGlue A.ψ A.ψ_analytic hInj hLocal0
  have hΨ : AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε)) := hΨ0.mono (ball_subset_ball (by linarith))
  have hΨB : ∀ w∈ball (0:ℂ) (1+ε),‖Ψ w-A.ψ 0‖≤C*‖deriv A.ψ 0‖ :=
    fun w hw=>hΨB0 w (ball_subset_ball (by linarith) hw)
  refine ⟨Ψ,hΨ,hΨeq,hΨB,?_,?_,?_⟩
  · intro w hw
    have hwB : w∈ball (0:ℂ) (1+ε) := mem_ball_zero_iff.2 (by linarith)
    have hsub : ball w (ε/2)⊆ball (0:ℂ) (1+ε) := by
      intro v hv
      have hh := norm_add_le (v-w) w
      rw [sub_add_cancel] at hh
      have hv' := mem_ball_iff_norm.1 hv
      exact mem_ball_zero_iff.2 (by linarith)
    have hMaps : MapsTo Ψ (ball w (ε/2)) (closedBall (Ψ w) (2*C*‖deriv A.ψ 0‖)) := by
      intro v hv
      have hh := norm_sub_le (Ψ v-A.ψ 0) (Ψ w-A.ψ 0)
      rw [show Ψ v-A.ψ 0-(Ψ w-A.ψ 0)=Ψ v-Ψ w by ring] at hh
      exact mem_closedBall_iff_norm.2 (hh.trans (by nlinarith [hΨB v (hsub hv),hΨB w hwB]))
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball (hΨ.differentiableOn.mono hsub) hMaps (half_pos hε)).trans_eq (by ring)
  · intro x hx y hy
    have hx' := A.χ_maps hx
    have hy' := A.χ_maps hy
    have hX : A.χ x∈ball (0:ℂ) (1+ε) := ball_subset_ball (by linarith) hx'
    have hY : A.χ y∈ball (0:ℂ) (1+ε) := ball_subset_ball (by linarith) hy'
    have h1 := hΨB _ hX
    have h2 := hΨB _ hY
    rw [hΨeq hx',A.right_inverse hx] at h1
    rw [hΨeq hy',A.right_inverse hy] at h2
    calc
      ‖x-y‖=‖(x-A.ψ 0)-(y-A.ψ 0)‖ := by congr 1;ring
      _≤‖x-A.ψ 0‖+‖y-A.ψ 0‖ := norm_sub_le _ _
      _≤2*C*‖deriv A.ψ 0‖ := by linarith

  · intro w hw hzero
    have hInner : w∉ball (0:ℂ) 1 := by
      intro hwb
      have he : Ψ=ᶠ[𝓝 w] A.ψ := (isOpen_ball.eventually_mem hwb).mono hΨeq
      exact A.ψ_deriv_ne w hwb (he.deriv_eq.symm.trans hzero)
    have hwW := (hCoverage w hw).resolve_left hInner
    obtain ⟨ζ,hζw⟩ := mem_iUnion.1 hwW
    have hEqG : Ψ=ᶠ[𝓝 w] G ζ := by
      have hh : w∈ball (0:ℂ) (1+ε0)∩ball ζ.1 (r ζ) :=
        ⟨ball_subset_ball (by linarith) hw,hζw⟩
      exact ((isOpen_ball.inter isOpen_ball).eventually_mem hh).mono (hGlueLocal ζ (G ζ) (hGa ζ) (hGe ζ))
    have hzpow : w^(d-1)=1 := by
      by_contra h
      exact hGreg ζ w hζw h (hEqG.deriv_eq.symm.trans hzero)
    refine ⟨hzpow,?_⟩
    have hnorm : ‖w‖=1 := Complex.norm_eq_one_of_pow_eq_one hzpow (by omega)
    let ξ : X := ⟨w,hnorm⟩
    have he : Ψ=ᶠ[𝓝 w] G ξ := by
      have hh : w∈ball (0:ℂ) (1+ε0)∩ball ξ.1 (r ξ) := ⟨ball_subset_ball (by linarith) hw,mem_ball_self (hr ξ)⟩
      exact ((isOpen_ball.inter isOpen_ball).eventually_mem hh).mono (hGlueLocal ξ (G ξ) (hGa ξ) (hGe ξ))
    have hsecond := (hGroot ξ hzpow).resolve_left (by exact not_not_intro (he.deriv_eq.symm.trans hzero))
    exact fun h=>hsecond (he.deriv.deriv_eq.symm.trans h)

/-- Original global collar interface, now a consequence of the
stronger actual simple-critical-collar theorem. -/
theorem actual_uniform_global_component_collar
    (hU : CuspUniformization) (hGB : GaussBonnet) {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n→∀ A : HyperbolicMultiplierChart d n c,
      ∃ Ψ : ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε)) ∧
        EqOn Ψ A.ψ (ball 0 1) ∧
        (∀ w∈ball (0:ℂ) (1+ε),‖Ψ w-A.ψ 0‖≤C*‖deriv A.ψ 0‖) ∧
        (∀ w : ℂ,‖w‖≤1+ε/2→‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖) ∧
        (∀ x∈connectedComponentIn (hyperbolicLocus d) c,∀ y∈connectedComponentIn (hyperbolicLocus d) c,
          ‖x-y‖≤2*C*‖deriv A.ψ 0‖) := by
  obtain ⟨ε,C,hε,hC,h⟩ := actual_uniform_global_component_collar_regular hU hGB hd hAnn
  refine ⟨ε,C,hε,hC,?_⟩
  intro n c hc A
  obtain ⟨Ψ,hΨ,hEq,hBound,hDer,hDiam,_⟩ := h n c hc A
  exact ⟨Ψ,hΨ,hEq,hBound,hDer,hDiam⟩

end GeneralMultibrot.UnboundedGlobalCollar
