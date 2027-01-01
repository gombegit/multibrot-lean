/- Private research development.
Retain the actual nearby periodic-point multiplier evaluation in
the already verified true satellite child-chart matching theorem.
It is a genuine local evaluation theorem, not a new assumption. -/
module
public import GeneralMultibrot.UnboundedSatelliteChildChart
@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
open GeneralMultibrot.UnboundedSatelliteDescent GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedSatelliteChildChart
namespace GeneralMultibrot.ActualSatelliteChartEval
set_option maxHeartbeats 1700000

theorem actual_satellite_child_chart_matches_eval {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    {c0 z c : ℂ} (hz : ExactPeriodicPoint d c0 z p)
    (hμ : IsPrimitiveRoot (cycleMultiplier d c0 z p) q)
    {γ : ℂ→ℂ} (hγ0 : γ c0=z) (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ a in 𝓝 c0,orbitPoint d a (γ a) p=γ a)
    (hc : c∈attractingPeriodLocus d (p*q)) (A : HyperbolicMultiplierChart d (p*q) c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1)) (hEq : EqOn F A.ψ (ball (0:ℂ) 1))
    (hF0 : F 1=c0) :
    ∃ M P : ℂ→ℂ, ∃ r : ℝ, 0<r ∧ AnalyticAt ℂ M c0 ∧ M c0=1 ∧ deriv M c0≠0 ∧
      P 1=c0 ∧ AnalyticOnNhd ℂ P (ball 1 r) ∧ deriv P 1≠0 ∧
      (∀ w∈ball 1 r,M (P w)=w^(d-1)) ∧ EqOn P A.ψ (ball 1 r ∩ ball 0 1) ∧
      (q:ℂ)^2*(deriv (fun a=>cycleMultiplier d a (γ a) p) c0*deriv P 1)/
        (cycleMultiplier d c0 z p*((d-1:ℕ):ℂ))=-1 ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c0,z), v.2≠γ v.1 →
        orbitPoint d v.1 v.2 (p*q)=v.2 → cycleMultiplier d v.1 v.2 (p*q)=M v.1) := by
  obtain ⟨M,P,hM,hM0,hMne,hP0,hP,hPne,hPeq,hPd,hSat,hEval⟩ :=
    satellite_child_inverse_parameter_chart hd hq hz hμ hγ0 hγ hfix
  let I := hM.hasStrictDerivAt.localInverse M (deriv M c0) c0 hMne
  have hleft : ∀ᶠ a in 𝓝 c0,I (M a)=a := hM.hasStrictDerivAt.eventually_left_inverse hMne
  have hPconv : Tendsto P (𝓝 1) (𝓝 c0) := hP0 ▸ hP.continuousAt.tendsto
  obtain ⟨rP,hrP,HP⟩ := Metric.eventually_nhds_iff_ball.1 (hP.eventually_analyticAt.and (hPeq.and (hPconv.eventually hleft)))
  have hFconv : Tendsto F (𝓝[closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 c0) := by
    rw [← hF0]
    exact (hF 1 (mem_closedBall_zero_iff.2 (by simp))).tendsto
  have hFD := hFconv.eventually (hM.eventually_analyticAt.and (hγ.eventually_analyticAt.and (hfix.and hleft)))
  obtain ⟨rF,hrF,HF⟩ := Metric.mem_nhdsWithin_iff.1 hFD
  let r := min rP rF
  have hr : 0<r := lt_min hrP hrF
  let U := ball (1:ℂ) r∩ball (0:ℂ) 1
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUconn : IsPreconnected U := ((convex_ball (1:ℂ) r).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hUD : ∀ w∈U, AnalyticAt ℂ M (A.ψ w) ∧ AnalyticAt ℂ γ (A.ψ w) ∧
      orbitPoint d (A.ψ w) (γ (A.ψ w)) p=γ (A.ψ w) ∧ I (M (A.ψ w))=A.ψ w := by
    intro w hw
    have hh := HF ⟨ball_subset_ball (min_le_right _ _) hw.1,ball_subset_closedBall hw.2⟩
    change AnalyticAt ℂ M (F w) ∧ AnalyticAt ℂ γ (F w) ∧ orbitPoint d (F w) (γ (F w)) p=γ (F w) ∧ I (M (F w))=F w at hh
    rwa [hEq hw.2] at hh
  have hComp : AnalyticOnNhd ℂ (M ∘ A.ψ) U := fun w hw=>(hUD w hw).1.comp (A.ψ_analytic w hw.2)
  obtain ⟨z0,hz0,hm0,hmark⟩ := boundary_tracked_periodic_mark hd hc A hF hEq (show ‖(1:ℂ)‖=1 by simp)
  rw [hF0] at hz0 hm0 hmark
  rw [one_pow] at hm0
  let m := minimalPeriod (criticalIter d c0) z0
  have hz0m : ExactPeriodicPoint d c0 z0 m := periodicPoint_minimalPeriod hz0
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c0) (p*q) z0 from hz0.2).minimalPeriod_dvd
  have hk0 : 0<k := by
    by_contra! hn
    have hek : k=0 := Nat.eq_zero_of_le_zero hn
    rw [hek,mul_zero] at hk
    exact hz0.1.ne' hk
  have hpowm : (cycleMultiplier d c0 z0 m)^k=1 := by rw [← cycleMultiplier_period_mul hz0m.periodic,← hk,hm0]
  have hnm : ‖cycleMultiplier d c0 z0 m‖=1 := Complex.norm_eq_one_of_pow_eq_one hpowm hk0.ne'
  have hnz : ‖cycleMultiplier d c0 z p‖=1 := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)
  obtain ⟨j,hj⟩ := LevinMixed.nonrepelling_cycles_same_orbit hd hz0m hz hnm.le hnz.le
  let G := interiorMarkGraph A
  let l : Filter (ℂ × ℂ × ℂ) := 𝓝[G] (1,c0,z0)
  have hnb : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmark
  have hG : ∀ᶠ v in l,v∈G := self_mem_nhdsWithin
  have hwlim : Tendsto (Prod.fst : ℂ × ℂ × ℂ→ℂ) l (𝓝 1) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have halim : Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.1) l (𝓝 c0) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzlim : Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.2) l (𝓝 z0) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let Y := fun v : ℂ × ℂ × ℂ=>orbitPoint d v.2.1 v.2.2 j
  have hYlim : Tendsto Y l (𝓝 z) := by
    rw [← hj]
    exact (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp (halim.prodMk_nhds hzlim)
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hEval
  have hmarknear := (halim.prodMk_nhds hYlim).eventually (ball_mem_nhds (c0,z) hδ)
  have hWnear := hwlim.eventually (ball_mem_nhds (1:ℂ) hr)
  obtain ⟨v,hv,hvnear,hwnear⟩ := (hG.and (hmarknear.and hWnear)).exists
  let w0 := v.1
  let a0 := v.2.1
  let y0 := Y v
  have hw0 : w0∈U := ⟨hwnear,hv.1⟩
  have ha0 : a0=A.ψ w0 := hv.2.1
  have hzper : ExactPeriodicPoint d a0 v.2.2 (p*q) := hv.2.2.1
  have hyper : ExactPeriodicPoint d a0 y0 (p*q) := by
    refine ⟨hzper.1,?_⟩
    change minimalPeriod (criticalIter d a0) ((criticalIter d a0)^[j] v.2.2)=p*q
    rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hzper.1 hzper.periodic.2),hzper.2]
  have hym : cycleMultiplier d a0 y0 (p*q)=w0^(d-1) := by
    unfold y0 Y
    rw [cycleMultiplier_periodic_shift hzper.periodic]
    exact hv.2.2.2
  have hyat : ‖cycleMultiplier d a0 y0 (p*q)‖<1 := by
    rw [hym,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw0.2) (by omega)
  have hyne : y0≠γ a0 := by
    intro he
    have hparfix : orbitPoint d a0 (γ a0) p=γ a0 := ha0 ▸ (hUD w0 hw0).2.2.1
    have hper := (show IsPeriodicPt (criticalIter d a0) p (γ a0) from hparfix).minimalPeriod_dvd
    rw [← he,hyper.2] at hper
    have hle := Nat.le_of_dvd hz.1 hper
    have hlt : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hz.1
    exact (not_le_of_gt hlt) hle
  have hy1 : cycleMultiplier d a0 y0 (p*q)≠1 := by
    intro h;rw [h,norm_one] at hyat;exact (lt_irrefl 1) hyat
  obtain ⟨α,hα0,hα,hαfix⟩ := exists_analytic_periodic_branch hyper.periodic.2 hy1
  have hαex := exactPeriod_persists_branch hyper hα0 hα.continuousAt hαfix
  have hγa : AnalyticAt ℂ γ a0 := ha0 ▸ (hUD w0 hw0).2.1
  have hαne : ∀ᶠ a in 𝓝 a0,α a≠γ a := by
    have h := (hα.continuousAt.sub hγa.continuousAt).eventually_ne (show α a0-γ a0≠0 by rw [hα0];exact sub_ne_zero.2 hyne)
    exact h.mono (fun _ hh=>sub_ne_zero.1 hh)
  have hNear : ∀ᶠ a in 𝓝 a0,(a,α a)∈ball (c0,z) δ := by
    have hh : (a0,α a0)∈ball (c0,z) δ := by rw [hα0];exact hvnear
    exact (continuousAt_id.prodMk hα.continuousAt).eventually (isOpen_ball.eventually_mem hh)
  have hαm : ContinuousAt (fun a=>cycleMultiplier d a (α a) (p*q)) a0 :=
    (analyticAt_branch_multiplier hα).continuousAt
  have hαat : ∀ᶠ a in 𝓝 a0,‖cycleMultiplier d a (α a) (p*q)‖<1 :=
    hαm.norm.eventually_lt continuousAt_const (by rw [hα0];exact hyat)
  have hE : ∀ᶠ a in 𝓝 a0, M a=attractingMultiplier d (p*q) a := by
    filter_upwards [hαex,hαne,hNear,hαat] with a ha hn hnear hat
    exact (Hδ (a,α a) hnear hn ha.periodic.2).symm.trans (attractingMultiplier_eq_of_exact_attracting hd ha hat).symm
  have hψconv : Tendsto A.ψ (𝓝 w0) (𝓝 a0) := ha0.symm ▸ (A.ψ_analytic w0 hw0.2).continuousAt.tendsto
  have hLoc : (M ∘ A.ψ)=ᶠ[𝓝 w0] (fun w:ℂ=>w^(d-1)) := by
    filter_upwards [hψconv.eventually hE,hU.eventually_mem hw0] with w hw hwu
    exact hw.trans (A.normalize w hwu.2)
  have hpow : AnalyticOnNhd ℂ (fun w : ℂ=>w^(d-1)) U := fun _ _=>(analyticAt_id.pow _)
  have he := hComp.eqOn_of_preconnected_of_eventuallyEq hpow hUconn hw0 hLoc
  refine ⟨M,P,r,hr,hM,hM0,hMne,hP0,?_,hPne,?_,?_,hSat,hEval⟩
  · intro w hw
    exact (HP w (ball_subset_ball (min_le_left _ _) hw)).1
  · intro w hw
    exact (HP w (ball_subset_ball (min_le_left _ _) hw)).2.1
  · intro w hw
    have hpw := HP w (ball_subset_ball (min_le_left _ _) hw.1)
    have hmw : M (P w)=M (A.ψ w) := hpw.2.1.trans (he hw).symm
    calc
      P w=I (M (P w)) := hpw.2.2.symm
      _=I (M (A.ψ w)) := congrArg I hmw
      _=A.ψ w := (hUD w hw).2.2.2


end GeneralMultibrot.ActualSatelliteChartEval
