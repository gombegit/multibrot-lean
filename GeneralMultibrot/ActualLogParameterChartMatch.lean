/- Private research development.
The genuine global logarithmic marks and the actual marked child
hyperbolic root chart have the SAME parameter function on the
entire common half-plane, from local multiplier uniqueness. -/
module
public import GeneralMultibrot.ActualSatelliteChartEval
public import GeneralMultibrot.ActualPositiveRadialRoot
public import GeneralMultibrot.UnboundedLogSatelliteMarking
@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
open GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.ActualSatelliteChartEval GeneralMultibrot.ActualPositiveRadialRoot
namespace GeneralMultibrot.ActualLogParameterChartMatch
set_option maxHeartbeats 1200000

theorem actual_log_parameter_chart_match {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    {c₀ z₀ c:ℂ} (hz:ExactPeriodicPoint d c₀ z₀ p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    (hc:c∈attractingPeriodLocus d (p*k)) (A:HyperbolicMultiplierChart d (p*k) c)
    {F:ℂ→ℂ} (hF:ContinuousOn F (closedBall (0:ℂ) 1)) (hFA:EqOn F A.ψ (ball 0 1)) (hF0:F 1=c₀)
    {R s₀:ℝ} (hR:0<R) (hs₀:0<s₀) {P C Z:ℂ→ℂ}
    (hP:AnalyticOnNhd ℂ P (ball 1 R)) (hP0:P 1=c₀)
    (hPA:EqOn (fun ζ:ℂ=>P (ζ^(d-1))) A.ψ (ball 1 s₀∩ball 0 1))
    (hC:AnalyticOnNhd ℂ C (logHalfPlane R))
    (hMark:∀ w∈logHalfPlane R,ExactPeriodicPoint d (C w) (Z w) (p*k) ∧
      cycleMultiplier d (C w) (Z w) (p*k)=1+exp w)
    (hCto:Tendsto C (comap re atBot) (𝓝 c₀))
    (hZto:Tendsto Z (comap re atBot) (𝓝 z₀)) :
    EqOn C (fun w=>P (1+exp w)) (logHalfPlane R) := by
  have hμne : cycleMultiplier d c₀ z₀ p≠1 := by
    intro h
    have he := hPrim.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (not_le_of_gt (show 1<k by omega)) (Nat.le_of_dvd (by norm_num) he)
  obtain ⟨γ,hγ0,hγ,hγfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hμne
  obtain ⟨M,Q,r,hr,hM,hM0,hMne,hQ0,hQ,hQne,hMQ,hQA,hSat,hEval⟩ :=
    actual_satellite_child_chart_matches_eval hd hk hz hPrim hγ0 hγ hγfix hc A hF hFA hF0
  have hMP : AnalyticAt ℂ (M∘P) 1 :=
    hM.comp_of_eq (hP 1 (mem_ball_self hR)) hP0
  obtain ⟨η,hη,hηhalf,H⟩ := uniform_positive_radial_root hd (s:=min s₀ r) (lt_min hs₀ hr)
  have hScale : Tendsto (fun ε:ℝ=>(1:ℂ)-(ε:ℂ)) (𝓝[>] 0) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hT : Tendsto (fun ε:ℝ=>(1:ℂ)-(ε:ℂ)) (𝓝 0) (𝓝 (1-(0:ℂ))) :=
        tendsto_const_nhds.sub (Complex.continuous_ofReal.tendsto _)
      simpa using hT.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      intro he
      have he' : (1:ℂ)-(ε:ℂ)=1 := he
      have : ε=0 := Complex.ofReal_eq_zero.mp (by linear_combination -he')
      exact (show ε≠0 from (show 0<ε from hε).ne') this
  have hEqRad : ∀ᶠ ε:ℝ in 𝓝[>] 0, (M∘P) (1-(ε:ℂ))=(1-(ε:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ ε:ℝ in 𝓝 0, ε<η from Iio_mem_nhds hη).filter_mono nhdsWithin_le_nhds] with ε hε hεη
    obtain ⟨hζ0,hζ1,hζS,hζP⟩ := H ε hε hεη
    let ζ : ℂ := ((1-ε)^((1:ℝ)/((d-1:ℕ):ℝ)):ℝ)
    have hζD : ζ∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hζ0.le];exact hζ1
    have hζs : ζ∈ball (1:ℂ) s₀ := ball_subset_ball (min_le_left _ _) hζS
    have hζr : ζ∈ball (1:ℂ) r := ball_subset_ball (min_le_right _ _) hζS
    have hζPow : ζ^(d-1)=1-(ε:ℂ) := by simpa [ζ] using hζP
    have heP := hPA ⟨hζs,hζD⟩
    have heQ := hQA ⟨hζr,hζD⟩
    change P (ζ^(d-1))=A.ψ ζ at heP
    rw [hζPow] at heP
    change M (P (1-(ε:ℂ)))=1-(ε:ℂ)
    rw [heP,←heQ,hMQ ζ hζr,hζPow]
  have hEqM : (M∘P)=ᶠ[𝓝 (1:ℂ)] id := by
    apply (hMP.frequently_eq_iff_eventually_eq analyticAt_id).1
    exact hScale.frequently hEqRad.frequently
  let l : Filter ℂ := comap re atBot
  have hEnd : ∀ᶠ w in l,w∈logHalfPlane R := tendsto_comap.eventually_lt_atBot _
  have hM_C : ∀ᶠ w in l,M (C w)=1+exp w := by
    filter_upwards [(hCto.prodMk_nhds hZto).eventually hEval,hEnd,hCto.eventually hγfix] with w he hw hfix
    have hzex := (hMark w hw).1
    have hZne : Z w≠γ (C w) := by
      intro heq
      have hper : IsPeriodicPt (criticalIter d (C w)) p (Z w) := by rw [heq];exact hfix
      have hdv := hper.minimalPeriod_dvd
      rw [hzex.2] at hdv
      have hh := Nat.le_of_dvd hz.1 hdv
      have hlt : p<p*k := by simpa using Nat.mul_lt_mul_of_pos_left (show 1<k by omega) hz.1
      exact (not_le_of_gt hlt) hh
    exact (he hZne hzex.periodic.2).symm.trans (hMark w hw).2
  have hμto : Tendsto (fun w:ℂ=>1+exp w) l (𝓝 (1:ℂ)) := by
    simpa using (tendsto_exp_comap_re_atBot.const_add (1:ℂ))
  have hPto : Tendsto (fun w:ℂ=>P (1+exp w)) l (𝓝 c₀) :=
    hP0 ▸ ((hP 1 (mem_ball_self hR)).continuousAt.tendsto.comp hμto)
  let I := hM.hasStrictDerivAt.localInverse M (deriv M c₀) c₀ hMne
  have hLeft : ∀ᶠ a in 𝓝 c₀,I (M a)=a := hM.hasStrictDerivAt.eventually_left_inverse hMne
  have hEqEnd : ∀ᶠ w in l,C w=P (1+exp w) := by
    filter_upwards [hM_C,hμto.eventually hEqM,hCto.eventually hLeft,hPto.eventually hLeft] with w h1 h2 h3 h4
    change M (P (1+exp w))=1+exp w at h2
    exact h3.symm.trans ((congrArg I (h1.trans h2.symm)).trans h4)
  have hPOn : AnalyticOnNhd ℂ (fun w=>P (1+exp w)) (logHalfPlane R) := by
    intro w hw
    have hB : 1+exp w∈ball (1:ℂ) R := by
      rw [mem_ball_iff_norm,add_sub_cancel_left]
      exact (logHalfPlane_mem_iff hR w).1 hw
    have hInner : AnalyticAt ℂ (fun v:ℂ=>1+exp v) w := by fun_prop
    exact (hP _ hB).comp_of_eq hInner rfl
  obtain ⟨a,ha⟩ := eventually_atBot.1 (eventually_comap.1 hEqEnd)
  let w₀ : ℂ := ((min a (Real.log R)-1:ℝ):ℂ)
  have hw₀ : w₀∈logHalfPlane R := by
    change w₀.re<Real.log R
    dsimp [w₀];linarith [min_le_right a (Real.log R)]
  apply hC.eqOn_of_preconnected_of_eventuallyEq hPOn (logHalfPlane_convex R).isPreconnected hw₀
  have hw₀a : w₀.re<a := by
    dsimp [w₀];linarith [min_le_left a (Real.log R)]
  filter_upwards [((continuous_re.continuousAt).eventually_lt continuousAt_const hw₀a)] with w hw
  exact ha w.re hw.le w rfl

end GeneralMultibrot.ActualLogParameterChartMatch
