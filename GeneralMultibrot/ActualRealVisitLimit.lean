/- Private GeneralMultibrot research development.
Actual positive-multiplier visit convergence along arbitrary ultrafilters.
The only additional geometric input is the true critical phase-zero
mark; no assumption of the return model, scale or limiting disk size. -/
module
public import GeneralMultibrot.ActualMarkedCriticalPhaseChart
public import GeneralMultibrot.ActualVisitPhysicalTime
public import GeneralMultibrot.ActualVisitNormalFamily
public import GeneralMultibrot.ActualVisitSatelliteData

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (lim ret δ V)
open GeneralMultibrot.UnboundedNearRoot (Vinf)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedPhaseChart GeneralMultibrot.UnboundedPhaseVisits
open GeneralMultibrot.UnboundedBasinTransfer GeneralMultibrot.UnboundedPhaseConjugacy
open GeneralMultibrot.ActualMarkedCriticalPhaseChart GeneralMultibrot.ActualVisitPhysicalTime
open GeneralMultibrot.ActualVisitNormalFamily GeneralMultibrot.ActualVisitSatelliteData
namespace GeneralMultibrot.ActualRealVisitLimit
set_option maxHeartbeats 1800000
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

theorem physical_real_visit_limit {ι : Type*} (U : Ultrafilter ι)
    {C Λ : ℝ} (hC:0<C) (hS:Schottky)
    (Z : ι→Visits.Sat C Λ) (t : ι→ℝ) (m : ι→ℕ)
    (hk:Tendsto (fun j=>(Z j).k) U atTop)
    (ht:Tendsto t U atBot)
    {q:ℝ} (hq:0<q) (hq':q<1)
    (hlim:Tendsto (fun j=>(1-Real.exp (t j))^m j) U (𝓝 q)) :
    Tendsto (fun j=>Visits.vis (Z j).toCyc (m j) 0 ((t j:ℂ)+π*I)) U (𝓝 (Visits.L q)) := by
  let s : ι→ℂ := fun j=>(t j:ℂ)+π*I
  let μ : ι→ℝ := fun j=>1-Real.exp (t j)
  let Rj : ι→ℂ→ℂ := fun j=>(Z j).toCyc.ret 0 (Z j).n (s j)
  let good : ι→Prop := fun j=>t j<Λ ∧ t j<0
  have hsre (j : ι) : (s j).re=t j := by simp [s]
  have hsexp (j : ι) : exp (s j)=-(Real.exp (t j):ℂ) := by
    simp [s,Complex.exp_add,Complex.exp_pi_mul_I,Complex.ofReal_exp]
  have hG : ∀ᶠ j in U,good j := (ht.eventually_lt_atBot Λ).and (ht.eventually_lt_atBot 0)
  have hμpos : ∀ᶠ j in U,0<μ j ∧ μ j<1 := by
    filter_upwards [hG] with j hj
    have h := Real.exp_lt_one_iff.2 hj.2
    dsimp [μ];constructor <;> linarith [Real.exp_pos (t j)]
  have hμlim : Tendsto μ U (𝓝 1) := by
    have h := Real.tendsto_exp_atBot.comp ht
    simpa [μ] using tendsto_const_nhds.sub h
  have hcharts : ∀ j : ι,∃ r : ℝ,∃ Φ Ψ : ℂ→ℂ,good j→
      0<r ∧ r<1 ∧ deriv (UnboundedReturnModel.returnMap Deg.d r) 0=μ j ∧
      (DifferentiableOn ℂ Φ unitDisk ∧ InjOn Φ unitDisk ∧ Φ 0=0 ∧ (1:ℂ)∉Φ '' unitDisk) ∧
      (∀ x∈unitDisk,Rj j (Φ x)=Φ (UnboundedComplexTransfer.complexReturn Deg.d (r:ℂ) x)) ∧
      (DifferentiableOn ℂ Ψ (immediateBasin (Rj j)) ∧ Ψ 0=0 ∧
        MapsTo Ψ (immediateBasin (Rj j)) unitDisk ∧ ∀ x∈immediateBasin (Rj j),Φ (Ψ x)=x) ∧
      ∀ k : ℕ,Φ (UnboundedReturnModel.criticalOrbit Deg.d r k:ℂ)=Visits.vis (Z j).toCyc k 0 (s j) := by
    intro j
    by_cases hj:good j
    · have hs : (s j).re<Λ := by rw [hsre];exact hj.1
      have hμj : 0<μ j ∧ μ j<1 := by
        have h := Real.exp_lt_one_iff.2 hj.2
        dsimp [μ];constructor <;> linarith [Real.exp_pos (t j)]
      have hb := cyc_exact_period (Z j).toCyc hs
      have hbC := (Z j).phase0 (t j) hj.1 hj.2
      have hb'F : (criticalIter Deg.d ((Z j).c (s j)))^[(Z j).n] ((Z j).w (Z j).h (s j))=(Z j).w (Z j).h (s j) := by
        rw [Cyc.iter_w hs,(Z j).per]
      have hbne := Cyc.δ_ne (Z:=(Z j).toCyc) hs 0
      have hbne' : (Z j).w (Z j).h (s j)≠(Z j).w 0 (s j) := by
        exact sub_ne_zero.mp (by simpa [Cyc.δ] using hbne)
      have hμ : cycleMultiplier Deg.d ((Z j).c (s j)) ((Z j).w 0 (s j)) (Z j).n=(μ j:ℂ) := by
        have h := ((Z j).mult 0 (s j) hs).deriv
        rw [UnboundedNearRoot.f,deriv_iterate_eq_cycleMultiplier,hsexp] at h
        dsimp [μ]
        push_cast
        rw [h]
        simp [← Complex.ofReal_exp,sub_eq_add_neg]
      obtain ⟨r,hr,hr',hrμ,Φ,Ψ,hΦd,hΦi,hΦ0,hΦomit,hConj,hInv,hVisits⟩ :=
        actual_critical_phase_chart Deg.hd hb hbC hb'F hbne' hμj.1 hμj.2 hμ
      have hEqR : Rj j=(fun x=>((criticalIter Deg.d ((Z j).c (s j)))^[(Z j).n]
        ((Z j).w 0 (s j)+((Z j).w (Z j).h (s j)-(Z j).w 0 (s j))*x)-(Z j).w 0 (s j))/
        ((Z j).w (Z j).h (s j)-(Z j).w 0 (s j))) := by
        funext x
        dsimp [Rj]
        rw [Cyc.ret_n]
        simp [Cyc.δ]
      refine ⟨r,Φ,Ψ,fun _=>⟨hr,hr',hrμ,⟨hΦd,hΦi,hΦ0,hΦomit⟩,?_,?_,?_⟩⟩
      · rw [hEqR];exact hConj
      · rw [hEqR];exact hInv
      · intro k
        rw [hVisits k,Visits.vis,←Function.iterate_mul]
        simp [Nat.mul_comm,Cyc.δ]
    · exact ⟨0,fun _=>0,fun _=>0,fun h=>False.elim (hj h)⟩
  choose r Φ Ψ H using hcharts
  have hData := hG.mono fun j hj=>H j hj
  have hrad : ∀ᶠ j in U,0≤r j ∧ r j<1 ∧ deriv (UnboundedReturnModel.returnMap Deg.d (r j)) 0=μ j :=
    hData.mono fun j hj=>⟨hj.1.le,hj.2.1,hj.2.2.1⟩
  have hr1 := criticalRadius_tendsto_of_actual_multiplier Deg.hd hμlim hrad
  have hscale := sigma_square_tendsto_of_radius (tendsto_nhdsWithin_iff.1 hr1).1
  have hτ : 0< -Real.log q := neg_pos.mpr (Real.log_neg hq hq')
  have htime := physical_time_of_multiplier_power hq hμlim hμpos hlim
  have htime' : Tendsto (fun j=>(m j:ℝ)*(1-deriv (UnboundedReturnModel.returnMap Deg.d (r j)) 0)) U (𝓝 (-Real.log q)) :=
    htime.congr' (hrad.mono fun j hj=>by simp only [hj.2.2])
  let a : ι→ℝ := fun j=>μ j-1
  have ha0 : Tendsto a U (𝓝 0) := by simpa [a] using hμlim.sub_const 1
  have ha : ∀ᶠ j in U,-1<a j ∧ a j<0 := by
    filter_upwards [hμpos] with j hj
    dsimp [a];constructor <;> linarith
  have hR : ∀ᶠ j in U,Differentiable ℂ (Rj j) ∧ Rj j 0=0 := by
    filter_upwards [hG] with j hj
    exact ⟨Cyc.ret_diff (Z:=(Z j).toCyc) _ _ _,Cyc.ret_zero (by rw [hsre];exact hj.1) _ _⟩
  have hmap : Tendsto (fun j=>((Z j).toCyc,s j,(0:ℤ))) U (lim C Λ) := by
    apply tendsto_inf.2
    exact ⟨tendsto_comap_iff.2 hk,tendsto_comap_iff.2 (by simpa [hsre,Function.comp_def] using ht)⟩
  have hRfield : TendstoLocallyUniformlyOn (fun j x=>(Rj j x-x)/(a j:ℂ)) directedField U univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x _
    let A := max 1 (‖x‖+1)
    refine ⟨ball x 1,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos),?_⟩
    have hfield := (Cyc.prop_15_6_a (Λ:=Λ) hC hS (A:=A) (ε:=ε/2) (le_max_left _ _) (by positivity))
    filter_upwards [hmap.eventually hfield] with j hj y hy
    have hyN : ‖y‖≤A := by
      have h := mem_ball_iff_norm.1 hy
      have hn : ‖y‖≤‖x‖+‖y-x‖ := by
        calc ‖y‖=‖x+(y-x)‖ := by congr 1;ring
             _≤_ := norm_add_le _ _
      exact (show ‖y‖≤‖x‖+1 by linarith).trans (le_max_right _ _)
    have h := (hj y hyN).1
    have heA : (a j:ℂ)=exp (s j) := by
      rw [hsexp];dsimp [a,μ];push_cast;ring
    change ‖(Rj j y-y)/exp (s j)-UnboundedNearRoot.Vinf y‖≤ε/2 at h
    rw [←heA] at h
    change dist (directedField y) ((Rj j y-y)/(a j:ℂ))<ε
    rw [dist_comm,dist_eq_norm_sub]
    exact h.trans_lt (by linarith)
  have hChart := hData.mono fun _ hj=>hj.2.2.2.1
  have hConj := hData.mono fun _ hj=>hj.2.2.2.2.1
  have hInv := hData.mono fun _ hj=>hj.2.2.2.2.2.1
  have hVisit := hData.mono fun _ hj=>hj.2.2.2.2.2.2
  obtain ⟨P,hPconv,hP0⟩ := actual_basin_normal_family U ha0 ha hR hRfield hChart hInv
  have hRfield' : TendstoLocallyUniformlyOn
      (fun j x=>(Rj j x-x)/returnStepScale Deg.d (r j)) directedField U univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hRfield ⊢
    intro ε hε x hx
    obtain ⟨B,hB,H⟩ := hRfield ε hε x hx
    refine ⟨B,hB,?_⟩
    filter_upwards [H,hrad] with j hj hradj y hy
    simpa [returnStepScale,a,hradj.2.2] using hj y hy
  have hlimit := actual_source_phase_visit_tendsto Deg.hd r m (-Real.log q) hτ
    (hrad.mono fun _ hj=>⟨hj.1,hj.2.1⟩) hscale htime' Φ Rj Ψ P
    (hChart.mono fun _ hj=>hj.1) hPconv hP0 hR hRfield'
    (hConj.mono fun _ hj x hx _=>hj x hx) hInv
  simp only [neg_neg,Real.exp_log hq] at hlimit
  have hlimEq : inverseRay q=Visits.L q := by
    unfold inverseRay Visits.L κ
    ring
  rw [hlimEq] at hlimit
  exact hlimit.congr' (hVisit.mono fun j hj=>hj (m j))


/-- The actual positive real visit estimate, uniformly over periods,
satellite orders and elapsed return times. -/
theorem actual_real_visit_law {C Λ : ℝ} (hC:0<C) (hS:Schottky) :
    Visits.RealVisitLaw C Λ := by
  intro a b ha hb ε hε
  by_contra! h
  choose Z hk t ht m hq hbad using fun j : ℕ=>h j (-(j:ℝ))
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U:Filter ℕ)≤atTop := Nat.hyperfilter_le_atTop
  have hK : Tendsto (fun j=>(Z j).k) U atTop :=
    (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hT0 : Tendsto (fun j:ℕ=>-(j:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto t U atBot := (tendsto_atBot_mono (fun j=>(ht j).le) hT0).mono_left hU
  obtain ⟨q,hqMem,hqLim⟩ := Visits.exists_ulim_mem U isCompact_Icc (Eventually.of_forall hq)
  have hq0 : 0<q := ha.trans_le hqMem.1
  have hq1 : q<1 := hqMem.2.trans_lt hb
  have hVis := physical_real_visit_limit U hC hS Z t m hK hT hq0 hq1 hqLim
  have hL := (Visits.L_cont hq1).tendsto.comp hqLim
  have hZero : Tendsto (fun j=>‖Visits.vis (Z j).toCyc (m j) 0 ((t j:ℂ)+π*I)-
    Visits.L ((1-Real.exp (t j))^m j)‖) U (𝓝 0) := by
    simpa using (hVis.sub hL).norm
  have hSmall := hZero.eventually_lt tendsto_const_nhds hε
  obtain ⟨j,hj⟩ := hSmall.exists
  exact (not_lt_of_ge (hbad j).le) hj

end GeneralMultibrot.ActualRealVisitLimit
