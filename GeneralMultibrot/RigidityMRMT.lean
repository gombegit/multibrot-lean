/-
Bridge from the actual, pinned and vendored Apache-2.0 MRMT implementation
of Will (Ziang) Li / Kaarel Kurik to the degree-independent Multibrot
Beltrami deformation. See ported/MRMT-PROVENANCE.json.
-/
module

public import GeneralMultibrot.RigidityWeyl
public import NoWanderingDomains.QC.MRMT.AnalyticDependence
public import NoWanderingDomains.QC.MRMT.Existence
public import NoWanderingDomains.QC.InverseQC.SliceAC
public import NoWanderingDomains.QC.Equivalence
public import NoWanderingDomains.QC.MRMT.Uniqueness
public import NoWanderingDomains.QC.Calculus.Composition

@[expose] public section

open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal ComplexConjugate
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityWeyl

namespace GeneralMultibrot.RigidityMRMT

noncomputable abbrev dz := GeneralMultibrot.RigidityBeltrami.dz
noncomputable abbrev dzbar := GeneralMultibrot.RigidityBeltrami.dzbar

/-- Exact conversion, no extra regularity implicit in these hypotheses. -/
theorem exists_beltramiCoeff {μ : ℂ → ℂ} (hμ : Measurable μ) {k : ℝ}
    (hk : k < 1) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    ∃ b : NoWanderingDomains.BeltramiCoeff, b.μ = μ := by
  have he : eLpNormEssSup μ volume ≤ ENNReal.ofReal k := eLpNormEssSup_le_of_ae_bound hb
  exact ⟨⟨μ,hμ,he.trans_lt (ENNReal.ofReal_lt_one.mpr hk)⟩, rfl⟩

theorem ae_norm_le_normInf (b : NoWanderingDomains.BeltramiCoeff) :
    ∀ᵐ z ∂volume, ‖b.μ z‖ ≤ b.normInf := by
  filter_upwards [ae_le_eLpNormEssSup (f := b.μ) (μ := volume)] with z hz
  have hfin : eLpNormEssSup b.μ volume ≠ ⊤ := ne_top_of_lt b.bound
  have he : ENNReal.ofReal ‖b.μ z‖ ≤ eLpNormEssSup b.μ volume := by
    rw [ofReal_norm]; exact hz
  rw [NoWanderingDomains.BeltramiCoeff.normInf, ← ENNReal.toReal_ofReal (norm_nonneg (b.μ z))]
  exact ENNReal.toReal_mono hfin he

/-- The MRMT engine's actual supercritical weak gradient implies Lusin N
    for every Lebesgue null set, not only its differentiability exception. -/
theorem qc_image_null {f : ℂ → ℂ} {b : NoWanderingDomains.BeltramiCoeff}
    (hf : NoWanderingDomains.IsQCAnalytic f b) (A : Set ℂ) (hA : volume A = 0) :
    volume (f '' A) = 0 := by
  obtain ⟨p,gx,gy,hp,hgrad,hgx,hgy⟩ :=
    hf.exists_weakGradient_memLpLocOn_gt_two
  exact NoWanderingDomains.lusinN_image_null_of_weakGradient hp hf.1.1.continuous hgrad hgx hgy hA

/-- The principal solution at zero coefficient is exactly the identity. -/
theorem principal_zero_eq_id (b : NoWanderingDomains.BeltramiCoeff)
    {f : ℂ → ℂ}
    (hf : NoWanderingDomains.IsPrincipalSolution (b.scale 0 (by simp)) f) :
    f = id := by
  apply NoWanderingDomains.isPrincipalSolution_unique hf
  refine ⟨3, (fun _ : ℂ => (0 : ℂ)), 0, by norm_num, by norm_num,
    by simp, by simp, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun z => by simp [NoWanderingDomains.BeltramiCoeff.scale])
  · intro z
    simp [NoWanderingDomains.cauchyTransform]

/-- Actual quasiconformal homeomorphic maps have the strong AE derivative
    data required for the polynomial conjugate, including at the forward
    image point for the inverse real differentiability. -/
theorem qc_good_differential {E : ℂ ≃ₜ ℂ} {b : NoWanderingDomains.BeltramiCoeff}
    (hE : NoWanderingDomains.IsQCAnalytic E b) :
    ∀ᵐ z ∂volume,
      DifferentiableAt ℝ E z ∧ DifferentiableAt ℝ E.symm (E z) ∧
      dz E z ≠ 0 ∧ ‖b.μ z‖ < 1 ∧ dzbar E z = b.μ z * dz E z := by
  have hhomeo : hE.1.1.homeomorph (⇑E) = E := by
    ext z
    exact IsHomeomorph.homeomorph_apply _ _ _
  have hG : ∀ᵐ w ∂volume, DifferentiableAt ℝ E.symm w := by
    simpa only [hhomeo] using hE.inverse_differentiableAt_ae
  obtain ⟨b',hb'⟩ := hE.inverse_isQCAnalytic
  rw [hhomeo] at hb'
  have hgood : ∀ᵐ z ∂volume, DifferentiableAt ℝ E.symm (E z) := by
    rw [ae_iff] at hG ⊢
    refine measure_mono_null ?_ (qc_image_null hb' _ hG)
    intro z hz
    exact ⟨E z, hz, E.symm_apply_apply z⟩
  filter_upwards [hE.ae_differentiableAt,hgood,hE.1.2,hE.2.2,ae_norm_le_normInf b]
    with z hz hgz hdet he hnorm
  have hdz : dz E z ≠ 0 := by
    intro h
    change dzbar E z = b.μ z * dz E z at he
    rw [h,mul_zero] at he
    have hdet' := NoWanderingDomains.det_fderiv_eq_wirtinger (⇑E) z
    change (fderiv ℝ E z).det = ‖dz E z‖^2-‖dzbar E z‖^2 at hdet'
    rw [h,he,norm_zero] at hdet'
    rw [hdet'] at hdet
    norm_num at hdet
  exact ⟨hz,hgz,hdz,hnorm.trans_lt b.normInf_lt_one,he⟩

/-- The full compact-support principal MRMT holomorphic family, on a
    parameter disk strictly containing [0,1]. This is an existence theorem,
    proved by the vendored singular-integral, Neumann, and QC arguments. -/
theorem exists_principal_QC_family (b : NoWanderingDomains.BeltramiCoeff) {R : ℝ}
    (hsupp : ∀ z : ℂ, R < ‖z‖ → b.μ z = 0) :
    ∃ (r : ℝ) (E : ℂ → ℂ ≃ₜ ℂ), 1 < r ∧
      (∀ z, E 0 z = z) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r,
        Tendsto (fun z : ℂ => E t z-z) (Bornology.cobounded ℂ) (nhds 0)) ∧
      (∀ z : ℂ, DifferentiableOn ℂ (fun t => E t z) (Metric.ball 0 r)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r, ∃ ht : ‖t‖ * b.normInf < 1,
        NoWanderingDomains.IsPrincipalSolution (b.scale t ht) (E t)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ A : Set ℂ, volume A = 0 → volume (E t '' A) = 0) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ᵐ z ∂volume,
        DifferentiableAt ℝ (E t) z ∧ DifferentiableAt ℝ (E t).symm (E t z) ∧
        dz (E t) z ≠ 0 ∧ ‖t*b.μ z‖ < 1 ∧ dzbar (E t) z = (t*b.μ z) * dz (E t) z) := by
  classical
  obtain ⟨F,hF,hA⟩ := NoWanderingDomains.mrmt_holomorphic_dependence_principal b hsupp
  let r : ℝ := 2 / (1+b.normInf)
  have hsum : 0 < 1 + b.normInf := by linarith [b.normInf_nonneg]
  have hr : 1 < r := by
    dsimp [r]
    exact (lt_div_iff₀ hsum).mpr (by linarith [b.normInf_lt_one])
  have hr' : r*b.normInf < 1 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsum]
    linarith [b.normInf_lt_one]
  have ht : ∀ t ∈ Metric.ball (0 : ℂ) r, ‖t‖*b.normInf < 1 := by
    intro t h
    have hn : ‖t‖ < r := by simpa using h
    exact (mul_le_mul_of_nonneg_right hn.le b.normInf_nonneg).trans_lt hr'
  let E (t : ℂ) : ℂ ≃ₜ ℂ :=
    if h : ‖t‖*b.normInf < 1 then (hF t h).isQCAnalytic.1.1.homeomorph (F t)
    else Homeomorph.refl ℂ
  have hEF : ∀ (t : ℂ), ‖t‖*b.normInf < 1 → (⇑(E t) : ℂ → ℂ) = F t := by
    intro t h
    unfold E
    rw [dif_pos h]
    exact funext (fun z => IsHomeomorph.homeomorph_apply _ _ _)
  refine ⟨r,E,hr,?_,?_,?_,?_,?_,?_⟩
  · intro z
    have hz : ‖(0:ℂ)‖*b.normInf < 1 := by simp
    rw [show E 0 z = F 0 z from congrFun (hEF 0 hz) z]
    rw [principal_zero_eq_id b (hF 0 hz)]
    rfl
  · intro t ht'
    have h := (hF t (ht t ht')).tendsto_sub_id_cocompact
    rw [← hEF t (ht t ht')] at h
    simpa only [Metric.cobounded_eq_cocompact] using h
  · intro z
    refine ((hA z).differentiableOn.mono (fun t h => ht t h)).congr ?_
    intro t ht'
    exact congrFun (hEF t (ht t ht')) z
  · intro t ht'
    refine ⟨ht t ht',?_⟩
    rw [hEF t (ht t ht')]
    exact hF t (ht t ht')
  · intro t ht' A hA'
    rw [hEF t (ht t ht')]
    exact qc_image_null (hF t (ht t ht')).isQCAnalytic A hA'
  · intro t ht'
    have hQC : NoWanderingDomains.IsQCAnalytic (E t) (b.scale t (ht t ht')) := by
      rw [hEF t (ht t ht')]
      exact (hF t (ht t ht')).isQCAnalytic
    exact qc_good_differential hQC

end GeneralMultibrot.RigidityMRMT
