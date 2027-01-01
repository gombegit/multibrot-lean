/- Private research development. Positive physical time
is determined by the exact real multiplier power, not a quadratic
model exchange of limits. -/
module
public import GeneralMultibrot.BasinCriticalRadius
public import GeneralMultibrot.UnboundedPhaseVisits

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BasinCriticalRadius
namespace GeneralMultibrot.ActualVisitPhysicalTime
set_option maxHeartbeats 600000

theorem physical_time_of_multiplier_power {ι : Type*} {F:Filter ι}
    {μ:ι→ℝ} {m:ι→ℕ} {q:ℝ} (hq:0<q)
    (hμ:Tendsto μ F (𝓝 1)) (hμpos:∀ᶠ j in F,0<μ j ∧ μ j<1)
    (hqLim:Tendsto (fun j=>μ j^m j) F (𝓝 q)) :
    Tendsto (fun j=>(m j:ℝ)*(1-μ j)) F (𝓝 (-Real.log q)) := by
  have hμ' : Tendsto μ F (𝓝[≠] (1:ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨hμ,hμpos.mono fun j hj=> by simpa using hj.2.ne⟩
  have hlogD : HasDerivAt Real.log 1 (1:ℝ) := by
    simpa using Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)
  have hlogQ : Tendsto (fun j=>Real.log (μ j)/(μ j-1)) F (𝓝 1) := by
    have h := hlogD.tendsto_slope.comp hμ'
    simpa [slope_fun_def_field,Real.log_one,sub_zero,Function.comp_def] using h
  have hpowerLog : Tendsto (fun j=>(m j:ℝ)*Real.log (μ j)) F (𝓝 (Real.log q)) := by
    have h := (Real.continuousAt_log hq.ne').tendsto.comp hqLim
    apply h.congr'
    filter_upwards with j
    exact Real.log_pow (μ j) (m j)
  have h := (hpowerLog.div hlogQ one_ne_zero).neg
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hμpos] with j hj
  have hne : Real.log (μ j)≠0 := (Real.log_neg hj.1 hj.2).ne
  have hne' : μ j-1≠0 := sub_ne_zero.mpr hj.2.ne
  change -(↑(m j)*Real.log (μ j)/(Real.log (μ j)/(μ j-1)))=↑(m j)*(1-μ j)
  field_simp [hne,hne']
  ring

theorem criticalRadius_tendsto_of_actual_multiplier {ι:Type*} {F:Filter ι} [F.NeBot]
    {d:ℕ} (hd:2≤d) {r μ:ι→ℝ} (hμ:Tendsto μ F (𝓝 1))
    (hr:∀ᶠ j in F,0≤r j ∧ r j<1 ∧ deriv (UnboundedReturnModel.returnMap d (r j)) 0=μ j) :
    Tendsto r F (𝓝[<] (1:ℝ)) := by
  apply criticalRadius_tends_one hd _ hμ
  filter_upwards [hr] with j hj
  refine ⟨hj.1,hj.2.1,?_⟩
  rw [←hj.2.2,UnboundedReturnModel.returnMap_deriv_zero (by omega) hj.1 hj.2.1]
  rw [show r j^(2*d)=(r j^d)^2 by rw [mul_comm 2 d,pow_mul]]
  have h1 : r j^d<1 := pow_lt_one₀ hj.1 hj.2.1 (by omega)
  have h0 : 0≤r j^d := pow_nonneg hj.1 _
  have hn : 1-(r j^d)^2≠0 := by nlinarith
  field_simp [hn]

theorem sigma_square_tendsto_of_radius {ι:Type*} {F:Filter ι} {r:ι→ℝ}
    (hr:Tendsto r F (𝓝 (1:ℝ))) :
    Tendsto (fun j=>(UnboundedReturnModel.sigma (r j))^2) F (𝓝 0) := by
  have hn : Tendsto (fun j=>1-r j) F (𝓝 (1-1)) := tendsto_const_nhds.sub hr
  have hd : Tendsto (fun j=>1+r j) F (𝓝 (1+1)) := tendsto_const_nhds.add hr
  simpa [UnboundedReturnModel.sigma] using (hn.div hd (by norm_num : (1+1:ℝ)≠0)).pow 2

end GeneralMultibrot.ActualVisitPhysicalTime
