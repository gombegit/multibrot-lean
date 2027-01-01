/- Two genuine periodic exterior parameter rays at every satellite
root in every unicritical degree. The unramified parent point
branch forces two rays by the slit-neighborhood switch. -/
module
public import GeneralMultibrot.UnramifiedRaySwitch
public import GeneralMultibrot.ActualLocalBranchSwitch

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParabolicMultiplicity GeneralMultibrot.LocalPeriodicMultiplier
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnramifiedRaySwitch

namespace GeneralMultibrot.SatelliteTwoParameterRays
set_option maxHeartbeats 1500000

theorem satellite_parabolic_has_two_parameter_rays {d p q : ℕ} (hd : 2≤d) (hq : 2≤q)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q) :
    ∃ a b : ℂ,a≠b ∧ PeriodicLanded E c a ∧ PeriodicLanded E c b := by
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
  refine two_periodic_parameter_rays_of_unramified_switch hd hc E hE hRc hρ
    (Z:=γ) hGammaCont (fun s hs=>(hRall s hs).2)
    (P:=P) hP0 hPcont (fun s hs=>(hData s hs).2.2.2.2)
    (v:=(1:ℂ)) (w:=w) ?_ norm_one hw ?_ ?_
  · intro s hs hne he
    have h := (hData s hs).2.2.2.1.1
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

end GeneralMultibrot.SatelliteTwoParameterRays
