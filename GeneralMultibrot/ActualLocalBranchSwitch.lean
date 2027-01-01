/- Local actual complex branches crossing from repelling to attracting at
both genuine parabolic and satellite rationally indifferent cycles. -/
module
public import GeneralMultibrot.PeriodicParameterConverse
public import GeneralMultibrot.MultiplierChartLocal
public import GeneralMultibrot.LocalPeriodicMultiplier
public import GeneralMultibrot.ActualSatelliteExistence

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParabolicMultiplicity GeneralMultibrot.LocalPeriodicMultiplier
open GeneralMultibrot.PeriodicParameterConverse
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher

namespace GeneralMultibrot.ActualLocalBranchSwitch
set_option maxHeartbeats 1000000

/-- A holomorphic germ with F(0)=1 and F'(0)≠0 has opposite unit directions
entering respectively outside and inside the unit circle. -/
theorem opposite_unit_directions_of_transverse {F : ℂ→ℂ} (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0=1) (hFd : deriv F 0≠0) :
    ∃ v : ℂ,‖v‖=1 ∧
      ∀ᶠ t : ℝ in 𝓝 0,0<t→1<‖F (t•v)‖ ∧ ‖F (t•(-v))‖<1 := by
  let G := fun s=>F s-1
  have hG : AnalyticAt ℂ G 0 := hF.sub analyticAt_const
  have hG0 : G 0=0 := by simp [G,hF0]
  have hGd : deriv G 0=deriv F 0 := (hF.differentiableAt.hasDerivAt.sub_const 1).deriv
  have hOrd : analyticOrderAt G 0=1 := hG.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hG0 (by rw [hGd];exact hFd)
  obtain ⟨L,hL,hL0,hFactor⟩ := (hG.analyticOrderAt_eq_natCast).1 (show analyticOrderAt G 0=(↑(1:ℕ):ℕ∞) from hOrd)
  let v : ℂ := (‖L 0‖:ℂ)/L 0
  have hLn : 0<‖L 0‖ := norm_pos_iff.2 hL0
  have hv : ‖v‖=1 := by dsimp [v];rw [norm_div,norm_real,Real.norm_of_nonneg hLn.le,div_self hLn.ne']
  have hVL : v*L 0=(‖L 0‖:ℂ) := div_mul_cancel₀ _ hL0
  let A : ℝ→ℂ := fun t=>v*L (t•v)
  let B : ℝ→ℂ := fun t=>(-v)*L (t•(-v))
  have hA : ContinuousAt A 0 := continuousAt_const.mul (hL.continuousAt.comp_of_eq
      (continuous_id.smul continuous_const).continuousAt (by simp))
  have hB : ContinuousAt B 0 := continuousAt_const.mul (hL.continuousAt.comp_of_eq
      (continuous_id.smul continuous_const).continuousAt (by simp))
  have hAr : 0<(A 0).re := by simp [A,hVL,hLn]
  have hBr : (B 0).re<0 := by simp [B,hVL,hLn]
  have hpos : ∀ᶠ t : ℝ in 𝓝 0,0<(A t).re := (Complex.continuous_re.continuousAt.comp (f:=A) hA).tendsto.eventually (Ioi_mem_nhds hAr)
  have hneg := eventually_norm_one_add_scaled_lt_one (n:=1) (by norm_num) hB hBr
  have hAv : Tendsto (fun t : ℝ=>t•v) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ=>t•v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using h.continuousAt.tendsto (x:=(0:ℝ))
  have hBv : Tendsto (fun t : ℝ=>t•(-v)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ=>t•(-v)) := continuous_id.smul continuous_const
    simpa only [zero_smul] using h.continuousAt.tendsto (x:=(0:ℝ))
  refine ⟨v,hv,?_⟩
  filter_upwards [hpos,hneg,hAv.eventually hFactor,hBv.eventually hFactor] with t htA htB htFA htFB ht0
  have hFA : F (t•v)=1+(t:ℂ)*A t := by
    change F (t•v)-1=((t•v)-0)^1*L (t•v) at htFA
    simp only [sub_zero,pow_one,real_smul] at htFA
    unfold A
    linear_combination htFA
  have hFB : F (t•(-v))=1+(t:ℂ)*B t := by
    change F (t•(-v))-1=((t•(-v))-0)^1*L (t•(-v)) at htFB
    simp only [sub_zero,pow_one,real_smul] at htFB
    unfold B
    linear_combination htFB
  refine ⟨?_,?_⟩
  · have h : 1<(F (t•v)).re := by rw [hFA,add_re,one_re,re_ofReal_mul];nlinarith
    exact h.trans_le (re_le_norm _)
  · rw [hFB]
    simpa only [pow_one] using htB ht0

/-- Every genuine multiplier-one cycle has a periodic actual parameter ray.
The proof uses its exact quadratic parameter ramification and the verified
monodromy of physical rays across exterior parameters. -/
theorem genuine_parabolic_has_parameter_ray {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    ∃ a : ℂ,‖a‖=1 ∧ (∃ n : ℕ,0<n ∧ a^(d^n)=a) ∧
      Tendsto (ParameterRaysCore.rayPt E a) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨γ,hγ0,hγ,hfix,hOrd⟩ := exists_quadratic_parabolic_parameter_branch hd hz hm
  have hExact := exact_period_eventually hz (by rw [← hγ0];exact hγ.continuousAt.tendsto)
    (show Tendsto (id:ℂ→ℂ) (𝓝 z) (𝓝 z) from tendsto_id) hfix
  obtain ⟨r,Z,hr,hZ0,hZd,hZ,hMaps,_,hPow⟩ := exists_local_root_chart (f:=fun w=>γ w-c) (k:=2) (by norm_num)
    (hγ.sub analyticAt_const) (by simpa using hOrd) hExact
  let P : ℂ→ℂ := fun s=>c+s^2
  have hP : Continuous P := continuous_const.add (continuous_id.pow 2)
  have hEq (s : ℂ) (hs : s∈ball (0:ℂ) r) : P s=γ (Z s) := by
    have he : γ (Z s)-c=s^2 := hPow s hs
    dsimp [P]
    linear_combination - he
  have hPer (s : ℂ) (hs : s∈ball (0:ℂ) r) : ExactPeriodicPoint d (P s) (Z s) p := by
    rw [hEq s hs]
    exact hMaps hs
  let H : ℂ→ℂ := fun w=>cycleMultiplier d (γ w) w p
  have hH : AnalyticAt ℂ H z := AnalyticAt.comp (f:=fun w=>(γ w,w)) (analyticAt_cycleMultiplier_joint d p (γ z,z))
    (hγ.prod analyticAt_id)
  have hHd : deriv H z≠0 := parabolic_branch_multiplier_deriv_ne_zero hd hz hm hγ0 hγ hfix
  let F := H ∘ Z
  have hZa : AnalyticAt ℂ Z 0 := hZ 0 (mem_ball_self hr)
  have hF : AnalyticAt ℂ F 0 := (by rw [hZ0];exact hH : AnalyticAt ℂ H (Z 0)).comp hZa
  have hF0 : F 0=1 := by simp [F,H,hZ0,hγ0,hm]
  have hFd : deriv F 0≠0 := by
    have hH' : HasDerivAt H (deriv H z) (Z 0) := by rw [hZ0];exact hH.differentiableAt.hasDerivAt
    rw [(hH'.comp 0 hZa.differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero hHd hZd
  obtain ⟨v,hv,hNear⟩ := opposite_unit_directions_of_transverse hF hF0 hFd
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.1 hNear
  let ρ := min r δ
  have hρ : 0<ρ := lt_min hr hδ
  have hρr : ρ≤r := min_le_left _ _
  have hρδ : ρ≤δ := min_le_right _ _
  have hB {a : ℂ} (ha : ‖a‖=1) {t : ℝ} (ht : t∈Ioo (0:ℝ) ρ) : t•a∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le,ha,mul_one]
    exact ht.2.trans_le hρr
  have hv' : ‖-v‖=1 := by rw [norm_neg,hv]
  have hc : c∈multibrotSet d := neutral_mem_multibrotSet hd ⟨p,z,hz.periodic,by rw [hm,norm_one]⟩
  refine periodic_parameter_ray_of_branch_switch hd hc E hE (P:=P) (Z:=Z) hρ
    (by simp [P]) hP.continuousOn (hZ.continuousOn.mono (ball_subset_ball hρr))
    (fun s _ hne=>by intro he;apply pow_ne_zero 2 hne;simpa [P] using he)
    (fun s hs=>hPer _ ((ball_subset_ball hρr) hs)) hv hv' ?_ ?_
  · intro t ht
    have h := hδall t (by rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le];exact ht.2.trans_le hρδ) ht.1
    have hBv := hB hv ht
    have hBw := hB hv' ht
    have hEqP : P (t•v)=P (t•(-v)) := by simp [P,smul_neg]
    have hp := hPer _ hBw
    refine ⟨⟨p,Z (t•(-v)),?_,?_⟩,?_⟩
    · rw [hEqP]; exact hp.periodic
    · rw [hEqP,hEq _ hBw];exact h.2
    · rw [hEq _ hBv];exact h.1
  · intro t ht
    have h := hδall t (by rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le];exact ht.2.trans_le hρδ) ht.1
    rw [hEq _ (hB hv' ht)]
    exact h.2


/-- Every actual primitive satellite root has a periodic parameter ray.
The branch graph is the actual analytic degree-q bifurcation of the
unicritical return, and competing exact periods are excluded by the
verified full nonrepelling uniqueness. -/
theorem satellite_parabolic_has_parameter_ray {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    ∃ a : ℂ,‖a‖=1 ∧ (∃ n : ℕ,0<n ∧ a^(d^n)=a) ∧
      Tendsto (ParameterRaysCore.rayPt E a) (𝓝[>] 0) (𝓝 c) := by
  have hm0 := hμ.ne_zero (by omega : q≠0)
  have hm1 : cycleMultiplier d c z p≠1 := by
    intro he
    have h := (hμ.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) h)
  have hmun := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hder := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hm0 hm1 hmun.le
  obtain ⟨hl,hh⟩ := SatelliteMultiplicity.actual_satellite_coefficients hd hq hz hμ
  have hlow (i : ℕ) (hi : 2 ≤ i) (hij : i ≤ q) :
      UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ i c=0 := by
    unfold UnboundedSatelliteBifurcation.movedCoefficient;rw [hγ0];exact hl i hi hij
  have hhigh : UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ (q+1) c≠0 := by
    unfold UnboundedSatelliteBifurcation.movedCoefficient;rw [hγ0];exact hh
  have hroot : (cycleMultiplier d c (γ c) p)^q=1 := by rw [hγ0];exact hμ.pow_eq_one
  obtain ⟨P,Z,hP,hZ,hP0,hZ0,hgraph,hpair,hlim⟩ :=
    UnboundedSatelliteDescent.actual_satellite_parameter_graph_general hd hz.1 (by omega) (by omega)
      hγ hfix hroot hder hlow hhigh
  let Y := γ ∘ P
  have hY : AnalyticAt ℂ Y 0 := (show AnalyticAt ℂ γ (P 0) by rwa [hP0]).comp hP
  have hY0 : Y 0=z := by simp [Y,hP0,hγ0]
  have hZc : Z 0=z := hZ0.trans hγ0
  have hPto : Tendsto P (𝓝 (0:ℂ)) (𝓝 c) := by rw [← hP0];exact hP.continuousAt.tendsto
  have hZto : Tendsto Z (𝓝 (0:ℂ)) (𝓝 z) := by rw [← hZc];exact hZ.continuousAt.tendsto
  have hYto : Tendsto Y (𝓝 (0:ℂ)) (𝓝 z) := by rw [← hY0];exact hY.continuousAt.tendsto
  have hfixX : ∀ᶠ s : ℂ in 𝓝[≠] 0,orbitPoint d (P s) (Z s) (p*q)=Z s :=
    (hgraph.mono fun _ h=>h.2.1).filter_mono nhdsWithin_le_nhds
  have hfixY : ∀ᶠ s : ℂ in 𝓝 0,orbitPoint d (P s) (Y s) p=Y s := hPto.eventually hfix
  have hXY : ∀ᶠ s : ℂ in 𝓝[≠] 0,Z s≠Y s := by
    filter_upwards [hgraph.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hne
    exact hs.2.2 hne
  have hExactChild := SatelliteMultiplicity.satellite_child_exact_period_eventually hq hz hμ
    (hPto.mono_left nhdsWithin_le_nhds) (hZto.mono_left nhdsWithin_le_nhds)
    (hYto.mono_left nhdsWithin_le_nhds) hfixX (hfixY.filter_mono nhdsWithin_le_nhds) hXY
  have hExactParent := exact_period_eventually hz hPto hYto hfixY
  let L : ℂ→ℂ := fun s=>if s=0 then -(q:ℂ) else (cycleMultiplier d (P s) (Z s) (p*q)-1)/s^q
  have hL0 : L 0=-(q:ℂ) := by simp [L]
  have hLc : ContinuousAt L 0 := by
    rw [continuousAt_iff_punctured_nhds,hL0]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s≠0 := hs
    exact (ite_eq_right hne).symm
  let A : ℝ→ℂ := fun t=>L (t:ℂ)
  have hreal : Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto (x:=(0:ℝ))
  have hA : ContinuousAt A 0 := hLc.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have hAre : (A 0).re<0 := by
    unfold A;rw [ofReal_zero,hL0,neg_re,natCast_re];exact neg_neg_of_pos (by exact_mod_cast (show 0<q by omega))
  have hsmall := eventually_norm_one_add_scaled_lt_one (by omega : 0<q) hA hAre
  have hChild : ∀ᶠ t : ℝ in 𝓝 0,0<t→ExactPeriodicPoint d (P (t:ℂ)) (Z (t:ℂ)) (p*q) ∧
      ‖cycleMultiplier d (P (t:ℂ)) (Z (t:ℂ)) (p*q)‖<1 := by
    filter_upwards [hreal.eventually (eventually_nhdsWithin_iff.1 hExactChild),hsmall] with t ht hs
    intro ht0
    have hne : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht0.ne'
    refine ⟨ht hne,?_⟩
    have hEq : cycleMultiplier d (P (t:ℂ)) (Z (t:ℂ)) (p*q)=1+(t:ℂ)^q*A t := by
      unfold A L
      rw [ite_eq_right hne]
      field_simp [pow_ne_zero _ hne];ring
    rw [hEq]
    exact hs ht0
  let w : ℂ := (-1:ℂ)^((q:ℂ)⁻¹)
  have hwq : w^q= -1 := Complex.cpow_nat_inv_pow _ (by omega)
  have hw : ‖w‖=1 := Complex.norm_eq_one_of_pow_eq_one (show w^(q*2)=1 by rw [pow_mul,hwq];norm_num) (by omega)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff_ball.1
    (hP.eventually_analyticAt.and (hY.eventually_analyticAt.and (hExactParent.and hgraph)))
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.1 hChild
  let ρ := min r (min δ 1)
  have hρ : 0<ρ := lt_min hr (lt_min hδ (by norm_num))
  have hρr : ρ≤r := min_le_left _ _
  have hρδ : ρ≤δ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have hData (s : ℂ) (hs : s∈ball (0:ℂ) ρ) := hR s ((ball_subset_ball hρr) hs)
  have hB {a : ℂ} (ha : ‖a‖=1) {t : ℝ} (ht : t∈Ioo (0:ℝ) ρ) : t•a∈ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le,ha,mul_one]
    exact ht.2
  have hc : c∈multibrotSet d := neutral_mem_multibrotSet hd ⟨p,z,hz.periodic,hmun⟩
  have hPcont : ContinuousOn P (ball (0:ℂ) ρ) :=
    (show AnalyticOnNhd ℂ P (ball (0:ℂ) ρ) from fun s hs=>(hData s hs).1).continuousOn
  have hYcont : ContinuousOn Y (ball (0:ℂ) ρ) :=
    (show AnalyticOnNhd ℂ Y (ball (0:ℂ) ρ) from fun s hs=>(hData s hs).2.1).continuousOn
  refine periodic_parameter_ray_of_branch_switch hd hc E hE (P:=P) (Z:=Y) hρ hP0 hPcont hYcont
    (v:=(1:ℂ)) (w:=w) ?_ (fun s hs=>(hData s hs).2.2.1) norm_one hw ?_ ?_
  · intro s hs hne he
    have h := (hData s hs).2.2.2.1
    change (cycleMultiplier d (P s) (γ (P s)) p)^q-1=s^q at h
    rw [he,hroot,sub_self] at h
    exact pow_ne_zero q hne h.symm
  · intro t ht
    have htC : (t:ℂ)∈ball (0:ℂ) ρ := by
      simpa using hB norm_one ht
    have hp := (hData _ htC).2.2.1
    have h := hδall t (by rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le];exact ht.2.trans_le hρδ) ht.1
    have he : t•(1:ℂ)=(t:ℂ) := by simp [real_smul]
    rw [he]
    refine ⟨⟨p*q,Z (t:ℂ),h.1.periodic,h.2⟩,?_⟩
    by_contra! hbad
    have hEq := LevinMixed.nonrepelling_minimal_period_unique hd hp h.1 hbad h.2.le
    have hp0 := hz.1
    nlinarith
  · intro t ht
    have h := (hData _ (hB hw ht)).2.2.2.1
    change (cycleMultiplier d (P (t•w)) (Y (t•w)) p)^q-1=(t•w)^q at h
    have he : (cycleMultiplier d (P (t•w)) (Y (t•w)) p)^q=1-(t:ℂ)^q := by
      rw [real_smul,mul_pow,hwq,mul_neg_one] at h
      linear_combination h
    have ht1 : t<1 := ht.2.trans_le hρ1
    have htPow : 0<t^q := pow_pos ht.1 _
    have htPow' : t^q<1 := pow_lt_one₀ ht.1.le ht1 (by omega)
    have hn := congrArg norm he
    rw [norm_pow,← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)] at hn
    by_contra! hbad
    have hge := one_le_pow₀ (n:=q) hbad
    linarith

/-- Actual converse to the periodic parameter landing theorem, for all d≥2.
Every parameter admitting a multiplier-one positive return has a periodic
parameter ray, without invoking MLC. -/
theorem parabolic_parameter_has_periodic_ray {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c z : ℂ} {n : ℕ} (hz : PeriodicPointOfPeriod d c z n)
    (hm : cycleMultiplier d c z n=1) :
    ∃ a : ℂ,‖a‖=1 ∧ (∃ m : ℕ,0<m ∧ a^(d^m)=a) ∧
      Tendsto (ParameterRaysCore.rayPt E a) (𝓝[>] 0) (𝓝 c) := by
  let p := minimalPeriod (criticalIter d c) z
  have hp : ExactPeriodicPoint d c z p := periodicPoint_minimalPeriod hz
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c) n z from hz.2).minimalPeriod_dvd
  have hK : k≠0 := by intro he;rw [he,mul_zero] at hk;exact hz.1.ne' hk
  have hPowRoot : (cycleMultiplier d c z p)^k=1 := by rwa [hk,cycleMultiplier_multiple hp.periodic] at hm
  by_cases h1 : cycleMultiplier d c z p=1
  · exact genuine_parabolic_has_parameter_ray hd E hE hp h1
  · let q := orderOf (cycleMultiplier d c z p)
    have hPrim : IsPrimitiveRoot (cycleMultiplier d c z p) q := (IsPrimitiveRoot.orderOf _)
    have hq0 : q≠0 := (isOfFinOrder_iff_pow_eq_one.2 ⟨k,Nat.pos_of_ne_zero hK,hPowRoot⟩).orderOf_pos.ne'
    have hq1 : q≠1 := by intro he;apply h1;simpa [he] using hPrim.pow_eq_one
    exact satellite_parabolic_has_parameter_ray hd (by omega) E hE hp hPrim

end GeneralMultibrot.ActualLocalBranchSwitch
