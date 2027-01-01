/- Actual satellite child and parent components lie on opposite
physical sides of consecutive landed parameter ray pair. -/
module
public import GeneralMultibrot.UnramifiedFanSeparation
public import GeneralMultibrot.ActualSatelliteExistence

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParabolicMultiplicity GeneralMultibrot.LocalPeriodicMultiplier
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PowerCovering
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.UnramifiedFanSeparation GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualLocalBranchSwitch

namespace GeneralMultibrot.ActualSatelliteRayGap
set_option maxHeartbeats 1500000

theorem closure_exact_component_at_end {d p : ℕ} {c : ℂ} {P : ℝ→ℂ} {ε : ℝ}
    (hε : 0<ε) (hP0 : P 0=c) (hP : ContinuousOn P (Icc 0 ε))
    (hattr : ∀ t∈Ioc 0 ε,P t∈attractingPeriodLocus d p) :
    c∈closure (connectedComponentIn (hyperbolicLocus d) (P ε)) := by
  let a := P ε
  have ha : a∈attractingPeriodLocus d p := hattr ε ⟨hε,le_rfl⟩
  let S := P '' Ioc 0 ε
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ (hP.mono Ioc_subset_Icc_self)
  have haS : a∈S := ⟨ε,⟨hε,le_rfl⟩,rfl⟩
  have hSM : S⊆hyperbolicLocus d := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨w,hw,hμ⟩ := hattr t ht
    exact ⟨p,w,hw.periodic,hμ⟩
  have hsub := hS.subset_connectedComponentIn haS hSM
  refine closure_mono hsub ?_
  have hlim : Tendsto P (𝓝[Ioc (0:ℝ) ε] 0) (𝓝 c) := by
    rw [← hP0]
    exact (hP 0 ⟨le_rfl,hε.le⟩).mono Ioc_subset_Icc_self
  have hcl : (0:ℝ)∈closure (Ioc 0 ε) := by rw [closure_Ioc hε.ne];exact left_mem_Icc.2 hε.le
  have : (𝓝[Ioc (0:ℝ) ε] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨t,ht,rfl⟩


theorem actual_satellite_parent_child_ray_gap {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    ∃ (A B : ℝ) (cp cc : ℂ), A<B ∧ B<A+1 ∧
      PeriodicLanded E c (stripExp (0,A)) ∧ PeriodicLanded E c (stripExp (0,B)) ∧
      (∀ α∈Ioo A B,¬PeriodicLanded E c (stripExp (0,α))) ∧
      cp∈attractingPeriodLocus d p ∧ cc∈attractingPeriodLocus d (p*q) ∧
      c∈closure (connectedComponentIn (hyperbolicLocus d) cp) ∧
      c∈closure (connectedComponentIn (hyperbolicLocus d) cc) ∧
      let G := actualClosedParameterRay E A c∪actualClosedParameterRay E B c
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      let W := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
      connectedComponentIn (hyperbolicLocus d) cc⊆U ∧
      connectedComponentIn (hyperbolicLocus d) cp⊆W := by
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
  have hGammaExact := exact_period_eventually hz
    (show Tendsto (id : ℂ→ℂ) (𝓝 c) (𝓝 c) from tendsto_id)
    (show Tendsto γ (𝓝 c) (𝓝 z) by rw [← hγ0]; exact hγ.continuousAt.tendsto) hfix
  obtain ⟨R,hRc,hRall⟩ := Metric.eventually_nhds_iff_ball.1 (hγ.eventually_analyticAt.and hGammaExact)
  have hGammaCont : ContinuousOn γ (ball c R) := (show AnalyticOnNhd ℂ γ (ball c R) from fun s hs=>(hRall s hs).1).continuousOn
  have hPtoR := hPto.eventually (ball_mem_nhds c hRc)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff_ball.1
    (hP.eventually_analyticAt.and (hY.eventually_analyticAt.and (hExactParent.and (hgraph.and hPtoR))))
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
  have hPne : ∀ s∈ball (0:ℂ) ρ,s≠0→P s≠c := by
    intro s hs hne he
    have h := (hData s hs).2.2.2.1.1
    change (cycleMultiplier d (P s) (γ (P s)) p)^q-1=s^q at h
    rw [he,hroot,sub_self] at h
    exact pow_ne_zero q hne h.symm
  have hChildData (t : ℝ) (ht : t∈Ioo 0 ρ) :
      ExactPeriodicPoint d (P (t:ℂ)) (Z (t:ℂ)) (p*q) ∧
      ‖cycleMultiplier d (P (t:ℂ)) (Z (t:ℂ)) (p*q)‖<1 :=
    hδall t (by rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le];exact ht.2.trans_le hρδ) ht.1
  have hRep (t : ℝ) (ht : t∈Ioo 0 ρ) : HasAttractingCycle d (P (t•(1:ℂ))) ∧
      1<‖cycleMultiplier d (P (t•(1:ℂ))) (γ (P (t•(1:ℂ)))) p‖ := by
    have htC : (t:ℂ)∈ball (0:ℂ) ρ := by simpa using hB norm_one ht
    have hp := (hData _ htC).2.2.1
    have h := hChildData t ht
    have he : t•(1:ℂ)=(t:ℂ) := by simp [real_smul]
    rw [he]
    refine ⟨⟨p*q,Z (t:ℂ),h.1.periodic,h.2⟩,?_⟩
    by_contra! hbad
    have hEq := LevinMixed.nonrepelling_minimal_period_unique hd hp h.1 hbad h.2.le
    have hp0 := hz.1
    nlinarith
  have hAttr (t : ℝ) (ht : t∈Ioo 0 ρ) :
      ‖cycleMultiplier d (P (t•w)) (γ (P (t•w))) p‖<1 := by
    have h := (hData _ (hB hw ht)).2.2.2.1.1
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
    change 1≤‖cycleMultiplier d (P (t•w)) (Y (t•w)) p‖^q at hge
    linarith
  let F : Set ℂ := {u|PeriodicLanded E c u}
  have hD : 1<d^(p*q) := one_lt_pow₀ (by omega : 1<d) (Nat.mul_pos hz.1 (by omega)).ne'
  have hFin : F.Finite := (powerFiber_finite (d^(p*q)-1) (by omega) 1 one_ne_zero).subset (by
    intro a ha
    have hP := (parabolic_parameter_landed_phase_exact_period hd (by omega : 0<q) E hE hz hμ ha).1
    have ha0 : a≠0 := by intro he; have hh := ha.1; rw [he,norm_zero] at hh; norm_num at hh
    change a^(d^(p*q)-1)=1
    apply mul_right_cancel₀ ha0
    rw [one_mul,← pow_succ,show d^(p*q)-1+1=d^(p*q) by omega,hP])
  have hTwo : ∃ a∈F,∃ b∈F,a≠b := by
    obtain ⟨a,b,hab,ha,hb⟩ := satellite_parabolic_has_two_parameter_rays hd hq E hE hz hμ
    exact ⟨a,ha,b,hb,hab⟩
  obtain ⟨A,B,hAB,hB1,hAF,hBF,hNo,hIn,hOut⟩ := unramified_switch_separating_gap hd hc E hE
    hFin hTwo (fun _ h=>h) (fun _ h=>h) hRc hρ hGammaCont (fun s hs=>(hRall s hs).2)
    hP0 hPcont (fun s hs=>(hData s hs).2.2.2.2) hPne norm_one hw hRep hAttr
  let T := ρ/2
  have hT : 0<T := half_pos hρ
  have hTr : T<ρ := half_lt_self hρ
  let cp := P (T•w)
  let cc := P (T:ℂ)
  have hPathP (t : ℝ) (ht : t∈Ioc 0 T) : P (t•w)∈attractingPeriodLocus d p := by
    have ht' : t∈Ioo (0:ℝ) ρ := ⟨ht.1,ht.2.trans_lt hTr⟩
    exact ⟨γ (P (t•w)),(hData _ (hB hw ht')).2.2.1,hAttr t ht'⟩
  have hPathC (t : ℝ) (ht : t∈Ioc 0 T) : P (t•(1:ℂ))∈attractingPeriodLocus d (p*q) := by
    have h := hChildData t ⟨ht.1,ht.2.trans_lt hTr⟩
    simpa [real_smul] using (show P (t:ℂ)∈attractingPeriodLocus d (p*q) from ⟨Z (t:ℂ),h.1,h.2⟩)
  have hcp := hPathP T ⟨hT,le_rfl⟩
  have hcc : cc∈attractingPeriodLocus d (p*q) := by
    simpa [cc,real_smul] using hPathC T ⟨hT,le_rfl⟩
  have hPathCont {a : ℂ} (ha : ‖a‖=1) : ContinuousOn (fun t : ℝ=>P (t•a)) (Icc 0 T) := by
    refine hPcont.comp (continuous_id.smul continuous_const).continuousOn ?_
    intro t ht
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1,ha,mul_one]
    exact ht.2.trans_lt hTr
  have hclP : c∈closure (connectedComponentIn (hyperbolicLocus d) cp) :=
    closure_exact_component_at_end hT (by simp [hP0]) (hPathCont hw) hPathP
  have hclC : c∈closure (connectedComponentIn (hyperbolicLocus d) cc) := by
    simpa [cc,real_smul] using closure_exact_component_at_end hT (by simp [hP0]) (hPathCont norm_one) hPathC
  let G := actualClosedParameterRay E A c∪actualClosedParameterRay E B c
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
  have hAL := parameterStrip_lands hd E hAF.2.2
  have hBL := parameterStrip_lands hd E hBF.2.2
  have hLine := actual_parameter_closed_pair_line hd E hAL hBL
  obtain ⟨_,_,hDis,hCov,_,_⟩ := parameter_ray_pair_two_components hd E hAB hB1 hAL hBL
  have hOff (a : ℂ) (ha : a∈hyperbolicLocus d) : connectedComponentIn (hyperbolicLocus d) a⊆Gᶜ := by
    intro t ht he
    have hAttr' : HasAttractingCycle d t := connectedComponentIn_subset _ _ ht
    have hM := attracting_mem_multibrotSet hd hAttr'
    have heq : t=c := by
      have hp : t∈multibrotSet d∩G := ⟨hM,he⟩
      rw [hLine.2] at hp; exact hp
    subst t
    exact attracting_excludes_neutral hd hAttr' ⟨p,z,hz.periodic,hmun⟩
  have hCU : cc∈U := by
    have he : P (T•(1:ℂ))∈U := hIn T ⟨hT,le_rfl⟩
    simpa [cc,real_smul] using he
  have hPnot : cp∉U := hOut T ⟨hT,le_rfl⟩
  have hcpH : cp∈hyperbolicLocus d := ⟨p,_,hcp.choose_spec.1.periodic,hcp.choose_spec.2⟩
  have hccH : cc∈hyperbolicLocus d := ⟨p*q,_,hcc.choose_spec.1.periodic,hcc.choose_spec.2⟩
  have hPW : cp∈W := by
    have h : cp∈U∪W := by rw [hCov]; exact hOff _ hcpH (mem_connectedComponentIn hcpH)
    exact h.resolve_left hPnot
  have hSubP := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hcpH) (hOff _ hcpH)
  have hSubC := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hccH) (hOff _ hccH)
  rw [← connectedComponentIn_eq hPW] at hSubP
  rw [← connectedComponentIn_eq hCU] at hSubC
  exact ⟨A,B,cp,cc,hAB,hB1,hAF,hBF,hNo,hcp,hcc,hclP,hclC,hSubC,hSubP⟩


end GeneralMultibrot.ActualSatelliteRayGap
