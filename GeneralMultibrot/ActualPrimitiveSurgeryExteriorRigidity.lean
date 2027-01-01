/- Endpoint of genuine finite matched-center surgeries: a limit
global QC conjugacy need only be conformal outside one fixed disk
and asymptotic to the identity in ratio. Exterior dynamics derives
full actual exterior conformality and the strong principal
normalization, so no vanishing-support assumption on straighteners. -/
module
public import GeneralMultibrot.RigidityExteriorNormalization
public import GeneralMultibrot.LittleCycleDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityCompactness
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveSurgeryExteriorRigidity
set_option maxHeartbeats 2200000

/-- Genuine global conjugacy which is holomorphic only sufficiently
far away is holomorphic on the entire original escaping basin,
by actual noncritical inverse branches. -/
theorem actual_conjugacy_exterior_holo_of_far {d:ℕ}(hd:2≤d){a b:ℂ}
    (hb:b∈multibrotSet d){H:ℂ≃ₜℂ}
    (hConj:∀z,H (criticalIter d a z)=criticalIter d b (H z))
    {R:ℝ}(hFar:DifferentiableOn ℂ H {z:ℂ|R<‖z‖}):
    DifferentiableOn ℂ H (filledJuliaSet d a)ᶜ:=by
  have hMap:MapsTo H (filledJuliaSet d a)ᶜ (filledJuliaSet d b)ᶜ:=by
    intro z hz hH
    rw [←filledJulia_image_conjugacy hConj] at hH
    obtain ⟨w,hw,e⟩:=hH
    exact hz (H.injective e ▸ hw)
  intro z hz
  have hEsc:=dynamical_escape_tendsto hd hz
  have hNorm:=tendsto_norm_cobounded_atTop.comp hEsc
  obtain ⟨n,hn⟩:=(hNorm.eventually_gt_atTop R).exists
  let F:ℂ→ℂ:=(criticalIter d a)^[n]
  let G:ℂ→ℂ:=(criticalIter d b)^[n]
  have hFh:Differentiable ℂ F:=iterate_holo d a n
  have hGh:Differentiable ℂ G:=iterate_holo d b n
  have hHF:(H∘F)=G∘H:=funext (iterate_conjugacy hConj n)
  have hB0:(0:ℂ)∈filledJuliaSet d b:=(mem_multibrotSet_iff_zero_mem_filled d b).1 hb
  have hGz:G (H z)∉filledJuliaSet d b:=by
    intro h
    have h0:=greenPotential_zero_of_mem_filled hd h
    change greenPotential d b ((criticalIter d b)^[n] (H z))=0 at h0
    rw [greenPotential_iterate d hd] at h0
    exact (greenPotential_pos_of_not_mem_filled hd (hMap hz)).ne' ((mul_eq_zero.mp h0).resolve_left (by positivity))
  have hNoncrit:deriv G (H z)≠0:=iterate_deriv_ne_zero hd b n (by
    rintro ⟨k,hk,e⟩;apply hGz;change (criticalIter d b)^[n] (H z)∈filledJuliaSet d b
    rw [←e,mem_filledJuliaSet_iff_green hd,criticalOrbit,greenPotential_iterate d hd,
      greenPotential_zero_of_mem_filled hd hB0,mul_zero])
  have hGstrict:HasStrictDerivAt G (deriv G (H z)) (H z):=(hGh.analyticAt (H z)).hasStrictDerivAt
  let I:=hGstrict.localInverse G _ _ hNoncrit
  have hI:DifferentiableAt ℂ I (G (H z)):=(hGstrict.to_localInverse hNoncrit).hasDerivAt.differentiableAt
  have hStep:DifferentiableAt ℂ (H∘F) z:=
    (hFar.differentiableAt (isOpen_lt continuous_const continuous_norm |>.mem_nhds hn)).comp z (hFh z)
  have hInv:DifferentiableAt ℂ I ((H∘F) z):=by rw [hHF];exact hI
  have hLeft:I∘(H∘F)=ᶠ[𝓝 z]H:=by
    rw [hHF]
    exact (H.continuous.continuousAt.tendsto.eventually (hGstrict.eventually_left_inverse hNoncrit))
  exact ((hInv.comp z hStep).congr_of_eventuallyEq hLeft.symm).differentiableWithinAt

/-- The canonical Böttcher exterior identity for distinct bounded
unicritical parameters follows from honest global conjugacy,
holomorphic exterior, and ratio normalization. -/
theorem actual_cross_exterior_conjugacy_canonical (d : ℕ) (hd : 2 ≤ d) {c c': ℂ}
    (hc : c ∈ multibrotSet d) (hc' : c' ∈ multibrotSet d) {H : ℂ ≃ₜ ℂ}
    (hconj : ∀ z, H (criticalIter d c z) = criticalIter d c' (H z))
    (hhol : DifferentiableOn ℂ H (filledJuliaSet d c)ᶜ)
    (hnorm : Tendsto (fun z : ℂ => H z/z) (Bornology.cobounded ℂ) (nhds 1)) :
    EqOn H (fun z=>globalChi d hd c' (globalPhi d hd c z)) (filledJuliaSet d c)ᶜ := by
  let U := (filledJuliaSet d c)ᶜ
  have hU : IsOpen U := (isClosed_filledJuliaSet hd c).isOpen_compl
  have hUC := GeneralMultibrot.filledJuliaSet_compl_connected hd c
  let U' := (filledJuliaSet d c')ᶜ
  have hmap : MapsTo H U U' := by
    intro z hz hHz
    have he := filledJulia_image_conjugacy hconj
    rw [← he] at hHz
    obtain ⟨w,hw,e⟩ := hHz
    exact hz (H.injective e ▸ hw)
  have hG0 := greenPotential_zero_of_mem hd hc
  let Φ := globalPhi d hd c
  let Ψ := globalPhi d hd c'
  have hG0' := greenPotential_zero_of_mem hd hc'
  have hΨ:DifferentiableOn ℂ Ψ U':=by
    change DifferentiableOn ℂ (globalPhi d hd c') (filledJuliaSet d c')ᶜ
    rw [←actual_domain_eq_basin d hd hc'];exact differentiableOn_globalPhi d hd c'
  have hdom':∀z∈U',greenPotential d c' 0<greenPotential d c' z:=by
    intro z hz;rw [hG0'];exact greenPotential_pos_of_not_mem_filled hd hz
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
  let F : ℂ → ℂ := fun z => Ψ (H z)/Φ z
  have hF : DifferentiableOn ℂ F U := (hΨ.comp hhol hmap).div hΦ hΦne
  have hHfar : Tendsto (⇑H : ℂ → ℂ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact H.toCocompactMap.cocompact_tendsto'
  have hΦnorm := global_ratio_normalization d hd c
  have hFnorm : Tendsto F (Bornology.cobounded ℂ) (nhds 1) := by
    have hl : Tendsto (fun z => Ψ (H z)/H z*(H z/z)/(Φ z/z))
        (Bornology.cobounded ℂ) (nhds 1) := by
      have hh := ((((global_ratio_normalization d hd c').comp hHfar).mul hnorm).div hΦnorm one_ne_zero)
      change Tendsto (fun z => globalPhi d hd c' (H z)/H z*(H z/z)/(globalPhi d hd c z/z)) _ _ at hh
      simpa [Φ,Ψ] using hh
    refine hl.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded,hHfar.eventually eventually_ne_zero_cobounded,
      (Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd c).isBounded)] with z hz hHz hzK
    have hΦz := hΦne z hzK
    dsimp [F]
    field_simp
  have hpow : ∀ z ∈ U, ∀ n : ℕ, F ((criticalIter d c)^[n] z) = F z ^ (d^n) := by
    intro z hz n
    dsimp [F,Φ,Ψ]
    rw [iterate_conjugacy hconj,globalPhi_iterate d hd (hdom' _ (hmap hz)),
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
  intro z hz
  have h := ha z hz
  rw [ha1] at h
  change Ψ (H z)/Φ z=1 at h
  have hh:Ψ (H z)=Φ z:=by simpa using (div_eq_iff (hΦne _ hz)).mp h
  have hInv:globalChi d hd c' (Ψ (H z))=H z:=(globalChart d hd).chi_phi (c',H z) (hdom' _ (hmap hz))
  rw [hh] at hInv
  exact hInv.symm

/-- A global QC conjugacy of actual bounded parameters which is
conformal near infinity and normalized in ratio is rigid at a
boundary parameter. Strong principal normalization is derived,
not imposed on limiting center surgeries. -/
theorem actual_boundary_rigidity_from_far_holomorphic_conjugacy {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈frontier (multibrotSet d))(haM:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {H:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hQC:NoWanderingDomains.IsQCAnalytic H β)
    (hConj:∀z,H (criticalIter d a z)=criticalIter d b (H z))
    {R:ℝ}(hFar:DifferentiableOn ℂ H {z:ℂ|R<‖z‖})
    (hRatio:Tendsto (fun z:ℂ=>H z/z) (Bornology.cobounded ℂ) (𝓝 1)):
    a=b:=by
  have hH:=actual_conjugacy_exterior_holo_of_far hd hb hConj hFar
  have hB:=actual_cross_exterior_conjugacy_canonical d hd haM hb hConj hH hRatio
  have hOutside:∀ᶠ z:ℂ in Bornology.cobounded ℂ,z∉filledJuliaSet d a:=
    Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd a).isBounded
  have hNorm: Tendsto (fun z:ℂ=>H z-z) (Bornology.cobounded ℂ) (𝓝 0):=
    ((actual_exterior_conjugacy d hd haM hb).2.2.1).congr'
      (hOutside.mono fun z hz=>by change globalChi d hd b (globalPhi d hd a z)-z=H z-z;rw [hB hz])
  exact analytic_qc_conjugacy_rigidity d hd ha hQC hH hNorm hConj

end GeneralMultibrot.ActualPrimitiveSurgeryExteriorRigidity
