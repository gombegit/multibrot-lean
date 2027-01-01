module

public import GeneralMultibrot.RigidityCompactness
public import GeneralMultibrot.ActualParameterBoettcher
public import GeneralMultibrot.DynamicalFullness

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.BoettcherNearInfinity
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityGlobalTransfer

namespace GeneralMultibrot.RigidityExteriorNormalization

/-- For fixed c the actual Green potential tends to infinity at infinity. -/
theorem green_at_infinity (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    Tendsto (greenPotential d c) (Bornology.cobounded ℂ) atTop := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hl : Tendsto logPlus (Bornology.cobounded ℂ) atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun z : ℂ => le_max_right 1 ‖z‖) hn
  have he : ∀ z : ℂ, logPlus z - Real.log (1+‖c‖) ≤ greenPotential d c z := by
    intro z
    linarith [le_abs_self (logPlus z-greenPotential d c z),greenPotential_error d hd c z]
  refine tendsto_atTop.2 (fun R => ?_)
  filter_upwards [hl.eventually_ge_atTop (R+Real.log (1+‖c‖))] with z hz
  linarith [he z]

/-- Strong principal normalization of the actual near-infinity coordinate:
    `Φ_c(z)-z → 0`, not merely the ratio tending to one. -/
theorem germ_principal_normalization (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    Tendsto (fun z : ℂ => boettcherPhi d c z-z) (Bornology.cobounded ℂ) (nhds 0) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hout : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, outerRegion c z := by
    filter_upwards [hn.eventually_gt_atTop (2:ℝ),hn.eventually_ge_atTop ‖c‖] with z h1 h2
    exact ⟨h1,h2⟩
  have hb : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ‖boettcherPhi d c z-z‖ ≤ 3*‖c‖/‖z‖ := by
    filter_upwards [hout] with z hz
    have hzpos : 0 < ‖z‖ := by linarith [hz.1]
    have hl := norm_boettcherLog_le d hd hz
    have hl1 : ‖boettcherLog d c z‖ ≤ 1 :=
      (norm_boettcherLog_le_radius d hd hz).trans (by apply (div_le_iff₀ hzpos).2; linarith [hz.1])
    have hPow : ‖z‖^2 ≤ ‖z‖^d := pow_le_pow_right₀ (by linarith [hz.1]) hd
    have hEq : boettcherPhi d c z-z = z*(Complex.exp (boettcherLog d c z)-1) := by
      unfold boettcherPhi
      ring
    rw [hEq,norm_mul]
    calc
      _ ≤ ‖z‖*(2*‖boettcherLog d c z‖) :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hl1) (norm_nonneg _)
      _ ≤ ‖z‖*(2*((3/2 : ℝ)*‖c‖/‖z‖^2)) := by
        gcongr
        exact hl.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hzpos _) hPow)
      _ = _ := by field_simp
  refine squeeze_zero_norm' hb ?_
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hn).const_mul (3*‖c‖)

/-- The actual global coordinate has the same principal normalization. -/
theorem global_principal_normalization (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    Tendsto (fun z : ℂ => globalPhi d hd c z-z) (Bornology.cobounded ℂ) (nhds 0) := by
  obtain ⟨S,_,hS⟩ := exists_high_agreement d hd c
  exact (germ_principal_normalization d hd c).congr'
    ((green_at_infinity d hd c).eventually_gt_atTop S |>.mono (fun z hz => by
      change boettcherPhi d c z-z = globalPhi d hd c z-z
      rw [hS z hz]))

/-- Stronger actual chart normalization implies the usual ratio limit. -/
theorem global_ratio_normalization (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    Tendsto (fun z : ℂ => globalPhi d hd c z/z) (Bornology.cobounded ℂ) (nhds 1) := by
  have h := (global_principal_normalization d hd c).mul
    (show Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (nhds 0) from tendsto_inv₀_cobounded)
  have h' : Tendsto (fun z : ℂ => 1+(globalPhi d hd c z-z)*z⁻¹) (Bornology.cobounded ℂ) (nhds 1) := by
    simpa using h.const_add 1
  refine h'.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded] with z hz
  field_simp
  <;> ring

/-- Every genuinely escaping orbit tends to infinity, in the dynamical
    plane (not only the original critical orbit). -/
theorem dynamical_escape_tendsto {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hz : z ∉ filledJuliaSet d c) :
    Tendsto (fun n : ℕ => (criticalIter d c)^[n] z) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hG := greenPotential_pos_of_not_mem_filled hd hz
  have hdR : 1 < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hGfar : Tendsto (fun n : ℕ => greenPotential d c ((criticalIter d c)^[n] z)) atTop atTop := by
    simp only [greenPotential_iterate d hd]
    exact (tendsto_pow_atTop_atTop_of_one_lt hdR).atTop_mul_const hG
  refine tendsto_atTop.mpr (fun R => ?_)
  let B := max 1 R
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log B + Real.log (1+‖c‖) <
      greenPotential d c ((criticalIter d c)^[n] z) := hGfar.eventually_gt_atTop _
  filter_upwards [hlog] with n hn
  by_contra! hlt
  have hh := greenPotential_error d hd c ((criticalIter d c)^[n] z)
  have hM : max 1 ‖(criticalIter d c)^[n] z‖ ≤ B := max_le (le_max_left _ _) (hlt.le.trans (le_max_right _ _))
  have hL := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hM
  unfold logPlus at hh
  linarith [neg_le_of_abs_le hh]

/-- A normalized conformal exterior self-conjugacy of the actual polynomial
    is the identity outside K, and hence on the Julia boundary. This uses
    the actual global Böttcher coordinate, not an assumed rigidity theorem. -/
theorem exterior_self_conjugacy_identity (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) {H : ℂ ≃ₜ ℂ}
    (hconj : ∀ z, H (criticalIter d c z) = criticalIter d c (H z))
    (hhol : DifferentiableOn ℂ H (filledJuliaSet d c)ᶜ)
    (hnorm : Tendsto (fun z : ℂ => H z/z) (Bornology.cobounded ℂ) (nhds 1)) :
    EqOn H id (closure ((filledJuliaSet d c)ᶜ)) := by
  let U := (filledJuliaSet d c)ᶜ
  have hU : IsOpen U := (isClosed_filledJuliaSet hd c).isOpen_compl
  have hUC := GeneralMultibrot.filledJuliaSet_compl_connected hd c
  have hmap : MapsTo H U U := by
    intro z hz hHz
    have he := filledJulia_image_conjugacy hconj
    rw [← he] at hHz
    obtain ⟨w,hw,e⟩ := hHz
    exact hz (H.injective e ▸ hw)
  have hG0 := greenPotential_zero_of_mem hd hc
  let Φ := globalPhi d hd c
  have hΦ : DifferentiableOn ℂ Φ U := by
    change DifferentiableOn ℂ (globalPhi d hd c) (filledJuliaSet d c)ᶜ
    rw [← actual_domain_eq_basin d hd hc]
    exact differentiableOn_globalPhi d hd c
  have hdom : ∀ z ∈ U, greenPotential d c 0 < greenPotential d c z := by
    intro z hz
    rw [hG0]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hΦne : ∀ z ∈ U, Φ z ≠ 0 := by
    intro z hz
    have he := (globalChart d hd).phi_norm (c,z) (hdom z hz)
    exact norm_pos_iff.mp (by rw [he]; exact Real.exp_pos _)
  let F : ℂ → ℂ := fun z => Φ (H z)/Φ z
  have hF : DifferentiableOn ℂ F U := (hΦ.comp hhol hmap).div hΦ hΦne
  have hHfar : Tendsto (⇑H : ℂ → ℂ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact H.toCocompactMap.cocompact_tendsto'
  have hΦnorm := global_ratio_normalization d hd c
  have hFnorm : Tendsto F (Bornology.cobounded ℂ) (nhds 1) := by
    have hl : Tendsto (fun z => Φ (H z)/H z*(H z/z)/(Φ z/z))
        (Bornology.cobounded ℂ) (nhds 1) := by
      have hh := (((hΦnorm.comp hHfar).mul hnorm).div hΦnorm one_ne_zero)
      change Tendsto (fun z => globalPhi d hd c (H z)/H z*(H z/z)/(globalPhi d hd c z/z)) _ _ at hh
      simpa [Φ] using hh
    refine hl.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded,hHfar.eventually eventually_ne_zero_cobounded,
      (Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd c).isBounded)] with z hz hHz hzK
    have hΦz := hΦne z hzK
    dsimp [F]
    field_simp
  have hpow : ∀ z ∈ U, ∀ n : ℕ, F ((criticalIter d c)^[n] z) = F z ^ (d^n) := by
    intro z hz n
    dsimp [F,Φ]
    rw [iterate_conjugacy hconj,globalPhi_iterate d hd (hdom _ (hmap hz)),
      globalPhi_iterate d hd (hdom _ hz),div_pow]
  have hmod : ∀ z ∈ U, ‖F z‖ = 1 := by
    intro z hz
    have hl : Tendsto (fun n : ℕ => ‖F z‖ ^ (d^n)) atTop (nhds 1) := by
      have h : Tendsto (fun n : ℕ => ‖F ((criticalIter d c)^[n] z)‖) atTop (nhds 1) := by
        simpa only [norm_one,Function.comp_def] using
          (hFnorm.comp (dynamical_escape_tendsto hd hz)).norm
      refine h.congr (fun n => ?_)
      rw [hpow z hz n,norm_pow]
    have hdN : Tendsto (fun n : ℕ => d^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < d)
    rcases lt_trichotomy ‖F z‖ 1 with hlt | hEq | hgt
    · have hz0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp hdN
      exact False.elim (zero_ne_one (tendsto_nhds_unique hz0 hl))
    · exact hEq
    · have hpowfar := (tendsto_pow_atTop_atTop_of_one_lt hgt).comp hdN
      exact False.elim (not_tendsto_atTop_of_tendsto_nhds hl hpowfar)
  have hconst : ∃ a : ℂ, ∀ z ∈ U, F z = a := by
    rcases (hF.analyticOnNhd hU).is_constant_or_isOpen hUC.isPreconnected with h | ho
    · exact h
    · have hsubset : F '' U ⊆ sphere 0 1 := by
        rintro y ⟨z,hz,rfl⟩
        rw [mem_sphere,dist_zero_right,hmod z hz]
      have hOp := ho U subset_rfl hU
      have hh := interior_maximal hsubset hOp
      rw [interior_sphere 0 one_ne_zero] at hh
      obtain ⟨z,hz⟩ := hUC.nonempty
      exact False.elim ((hh (mem_image_of_mem F hz)))
  obtain ⟨a,ha⟩ := hconst
  have hfar : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ∈ U :=
    Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd c).isBounded
  have ha1 : a = 1 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℂ => a) (Bornology.cobounded ℂ) (nhds a)).congr'
      (hfar.mono fun z hz => (ha z hz).symm)) hFnorm
  have he : EqOn H id U := by
    intro z hz
    have h := ha z hz
    rw [ha1] at h
    change Φ (H z)/Φ z = 1 at h
    have hh := (div_eq_iff (hΦne _ hz)).mp h
    rw [one_mul] at hh
    have hi : InjOn Φ U := by
      intro a ha b hb he
      have h1 := (globalChart d hd).chi_phi (c,a) (hdom a ha)
      have h2 := (globalChart d hd).chi_phi (c,b) (hdom b hb)
      change globalChi d hd c (Φ a) = a at h1
      change globalChi d hd c (Φ b) = b at h2
      rw [he] at h1
      exact h1.symm.trans h2
    exact hi (hmap hz) hz hh
  exact he.closure H.continuous continuous_id

/-- For bounded parameters, the actual exterior inverse is holomorphic,
    proved using the chart equations and local derivative inversion. -/
theorem globalChi_holomorphic (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) : DifferentiableOn ℂ (globalChi d hd c) {w : ℂ | 1 < ‖w‖} := by
  let U := (filledJuliaSet d c)ᶜ
  let V : Set ℂ := {w | 1 < ‖w‖}
  have hU : IsOpen U := (isClosed_filledJuliaSet hd c).isOpen_compl
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hG0 := greenPotential_zero_of_mem hd hc
  let Φ := globalPhi d hd c
  let χ := globalChi d hd c
  have hdom : ∀ z ∈ U, (c,z) ∈ dynamicalDomain d := by
    intro z hz
    change greenPotential d c 0 < greenPotential d c z
    rw [hG0]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hround : ∀ w ∈ V, (c,w) ∈ dynamicalRound d := by
    intro w hw
    change Real.exp (greenPotential d c 0) < ‖w‖
    rwa [hG0,Real.exp_zero]
  have hΦ : DifferentiableOn ℂ Φ U := by
    change DifferentiableOn ℂ (globalPhi d hd c) (filledJuliaSet d c)ᶜ
    rw [← actual_domain_eq_basin d hd hc]
    exact differentiableOn_globalPhi d hd c
  have hχm : MapsTo χ V U := by
    intro w hw
    have hh := (globalChart d hd).chi_maps (c,w) (hround w hw)
    change χ w ∈ {z : ℂ | greenPotential d c 0 < greenPotential d c z} at hh
    rwa [actual_domain_eq_basin d hd hc] at hh
  have hΦinj : InjOn Φ U := by
    intro a ha b hb he
    have h1 := (globalChart d hd).chi_phi (c,a) (hdom a ha)
    have h2 := (globalChart d hd).chi_phi (c,b) (hdom b hb)
    change χ (Φ a) = a at h1
    change χ (Φ b) = b at h2
    rw [he] at h1
    exact h1.symm.trans h2
  have hχcont : ContinuousOn χ V :=
    (globalChart d hd).chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn hround
  intro w hw
  have hw' := hχm hw
  have hdiff := hΦ.differentiableAt (hU.mem_nhds hw')
  have hne := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hU hΦ hΦinj hw'
  have hleft : ∀ᶠ v in nhds w, Φ (χ v) = v := by
    filter_upwards [hV.mem_nhds hw] with v hv
    exact (globalChart d hd).phi_chi (c,v) (hround v hv)
  exact (HasDerivAt.of_local_left_inverse (hχcont.continuousAt (hV.mem_nhds hw))
    hdiff.hasDerivAt hne hleft).differentiableAt.differentiableWithinAt

/-- The actual inverse exterior chart has the same strong principal
    normalization. -/
theorem globalChi_principal_normalization (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) :
    Tendsto (fun w : ℂ => globalChi d hd c w-w) (Bornology.cobounded ℂ) (nhds 0) := by
  let χ := globalChi d hd c
  let Φ := globalPhi d hd c
  have hG0 := greenPotential_zero_of_mem hd hc
  have hn : Tendsto (fun w : ℂ => ‖w‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hR : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, (c,w) ∈ dynamicalRound d := by
    filter_upwards [hn.eventually_gt_atTop (1:ℝ)] with w hw
    change Real.exp (greenPotential d c 0) < ‖w‖
    rwa [hG0,Real.exp_zero]
  have he : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, Φ (χ w) = w := hR.mono
    (fun w hw => (globalChart d hd).phi_chi (c,w) hw)
  have hG : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, greenPotential d c (χ w) = Real.log ‖w‖ := by
    filter_upwards [hR,he] with w hw hew
    have h := (globalChart d hd).phi_norm (c,χ w) ((globalChart d hd).chi_maps (c,w) hw)
    change ‖Φ (χ w)‖ = _ at h
    rw [hew] at h
    rw [h,Real.log_exp]
  have hfar : Tendsto (χ : ℂ → ℂ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.2 (fun R => ?_)
    let B := max 1 R
    have hlog := Real.tendsto_log_atTop.comp hn
    filter_upwards [hG,hlog.eventually_gt_atTop (Real.log B+Real.log (1+‖c‖))] with w hw hlt
    by_contra! h
    have hM : max 1 ‖χ w‖ ≤ B := max_le (le_max_left _ _) (h.le.trans (le_max_right _ _))
    have hL := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hM
    have herr := greenPotential_error d hd c (χ w)
    unfold logPlus at herr
    change Real.log B + Real.log (1+‖c‖) < Real.log ‖w‖ at hlt
    rw [hw] at herr
    linarith [neg_le_of_abs_le herr]
  have h := ((global_principal_normalization d hd c).comp hfar).neg
  have h' : Tendsto (fun w => -(Φ (χ w)-χ w)) (Bornology.cobounded ℂ) (nhds 0) := by
    simpa only [Function.comp_def,neg_zero] using h
  refine h'.congr' ?_
  filter_upwards [he] with w hw
  change -(Φ (χ w)-χ w) = _
  rw [hw]
  ring

/-- The actual normalized exterior conjugacy between bounded parameters,
    with every geometric-analytic exterior property used in finite
    comparison rigidity derived from the checked global Böttcher charts. -/
theorem actual_exterior_conjugacy (d : ℕ) (hd : 2 ≤ d) {c c' : ℂ}
    (hc : c ∈ multibrotSet d) (hc' : c' ∈ multibrotSet d) :
    let B : ℂ → ℂ := fun z => globalChi d hd c' (globalPhi d hd c z)
    InjOn B (filledJuliaSet d c)ᶜ ∧
    DifferentiableOn ℂ B (filledJuliaSet d c)ᶜ ∧
    Tendsto (fun z : ℂ => B z-z) (Bornology.cobounded ℂ) (nhds 0) ∧
    (∀ z ∉ filledJuliaSet d c, B (criticalIter d c z) = criticalIter d c' (B z)) := by
  let Φ := globalPhi d hd c
  let Φ' := globalPhi d hd c'
  let χ := globalChi d hd c'
  let B := fun z => χ (Φ z)
  let U := (filledJuliaSet d c)ᶜ
  let U' := (filledJuliaSet d c')ᶜ
  let V : Set ℂ := {w | 1 < ‖w‖}
  have hG0 := greenPotential_zero_of_mem hd hc
  have hG0' := greenPotential_zero_of_mem hd hc'
  have hd1 : ∀ z ∈ U, (c,z) ∈ dynamicalDomain d := by
    intro z hz
    change greenPotential d c 0 < greenPotential d c z
    rw [hG0]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hd2 : ∀ z ∈ U', (c',z) ∈ dynamicalDomain d := by
    intro z hz
    change greenPotential d c' 0 < greenPotential d c' z
    rw [hG0']
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hr : ∀ w ∈ V, (c',w) ∈ dynamicalRound d := by
    intro w hw
    change Real.exp (greenPotential d c' 0) < ‖w‖
    rwa [hG0',Real.exp_zero]
  have hΦm : MapsTo Φ U V := by
    intro z hz
    change 1 < ‖Φ z‖
    have h := (globalChart d hd).phi_norm (c,z) (hd1 z hz)
    change ‖Φ z‖ = _ at h
    rw [h,← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hχm : MapsTo χ V U' := by
    intro w hw
    have h := (globalChart d hd).chi_maps (c',w) (hr w hw)
    change χ w ∈ {z : ℂ | greenPotential d c' 0 < greenPotential d c' z} at h
    rwa [actual_domain_eq_basin d hd hc'] at h
  have hinj1 : InjOn Φ U := by
    intro u hu v hv h
    have h1 := (globalChart d hd).chi_phi (c,u) (hd1 u hu)
    have h2 := (globalChart d hd).chi_phi (c,v) (hd1 v hv)
    change globalChi d hd c (Φ u) = u at h1
    change globalChi d hd c (Φ v) = v at h2
    rw [h] at h1
    exact h1.symm.trans h2
  have hleft : ∀ w ∈ V, Φ' (χ w) = w := fun w hw => (globalChart d hd).phi_chi (c',w) (hr w hw)
  have hinj2 : InjOn χ V := by
    intro u hu v hv h
    rw [← hleft u hu,← hleft v hv,h]
  have hΦhol : DifferentiableOn ℂ Φ U := by
    change DifferentiableOn ℂ (globalPhi d hd c) (filledJuliaSet d c)ᶜ
    rw [← actual_domain_eq_basin d hd hc]
    exact differentiableOn_globalPhi d hd c
  have hfar : Tendsto Φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.2 (fun R => ?_)
    have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
    have hsmall : ∀ᶠ z in Bornology.cobounded ℂ, ‖Φ z-z‖ < 1 :=
      (global_principal_normalization d hd c).norm.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1))
    filter_upwards [hsmall,hn.eventually_ge_atTop (R+1)] with z h1 h2
    have h3 := norm_sub_le (Φ z) (Φ z-z)
    rw [sub_sub_cancel] at h3
    linarith
  have hnorm : Tendsto (fun z : ℂ => B z-z) (Bornology.cobounded ℂ) (nhds 0) := by
    have he := ((globalChi_principal_normalization d hd hc').comp hfar).add
      (global_principal_normalization d hd c)
    convert he using 1
    · ext z; dsimp [B,Φ,χ,Function.comp_def]; ring
    · simp
  refine ⟨hinj2.comp hinj1 hΦm, (globalChi_holomorphic d hd hc').comp hΦhol hΦm, hnorm, ?_⟩
  intro z hz
  have hnext : criticalIter d c z ∈ U := by
    intro h
    exact hz (by rw [← preimage_filledJuliaSet hd c]; exact h)
  have hBz : B z ∈ U' := hχm (hΦm hz)
  have hΦz := (globalChart d hd).conjugacy (c,z) (hd1 z hz)
  have hΦB := (globalChart d hd).conjugacy (c',B z) (hd2 _ hBz)
  have hΦin : Φ' (B z) = Φ z := hleft _ (hΦm hz)
  have hBnext := (globalChart d hd).chi_phi (c',criticalIter d c' (B z))
    (hd2 _ (by
      intro hw
      exact hBz (by rw [← preimage_filledJuliaSet hd c']; exact hw)))
  change Φ (criticalIter d c z) = Φ z ^ d at hΦz
  change Φ' (criticalIter d c' (B z)) = Φ' (B z) ^ d at hΦB
  change χ (Φ' (criticalIter d c' (B z))) = _ at hBnext
  rw [hΦB,hΦin,← hΦz] at hBnext
  exact hBnext

end GeneralMultibrot.RigidityExteriorNormalization
