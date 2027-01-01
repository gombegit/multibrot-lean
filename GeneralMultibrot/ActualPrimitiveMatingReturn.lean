/- Degree-general actual mating gives genuine holomorphic unicritical
germs near the newly inserted filled set, not just a QC model.
The argument is local at noncritical points, with the sole critical
point removable, so no global invariance of the cut-off coefficient
is claimed. Adaptation of Kurik MLC/LyB.lean §3. -/
module
public import GeneralMultibrot.ActualPrimitiveExteriorMating
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.ActualPrimitiveExteriorMating GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityExteriorNormalization
namespace GeneralMultibrot.ActualPrimitiveMatingReturn
set_option maxHeartbeats 3200000

/-- On the actual model filled set, the cut-off coefficient of the
mating is zero. On a genuinely open collar its exterior conjugate
has already been shown conformal. Together these facts prove actual
holomorphy of the new return on the WHOLE collar, including critical
point, without assuming removability of the full Julia frontier. -/
theorem actual_conjugate_holomorphic_of_exterior {d:ℕ}(hd:2≤d){a:ℂ}
    {D:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hD:NoWanderingDomains.IsQCAnalytic D β)
    (hZero:∀z∈filledJuliaSet d a,β.μ z=0)
    {Ω:Set ℂ}(hΩ:IsOpen Ω)
    (hOut:∀z∈Ω,z∉filledJuliaSet d a → DifferentiableAt ℂ (conjugateIter d a D) (D z)):
    DifferentiableOn ℂ (conjugateIter d a D) (D '' Ω):=by
  let G:=conjugateIter d a D
  have hGood:=GeneralMultibrot.RigidityMRMT.qc_good_differential hD
  have hAEd:∀ᵐ z:ℂ,z∈Ω → DifferentiableAt ℂ G (D z):=by
    filter_upwards [hGood,ae_criticalIter d (by omega:0<d) a hGood] with z hz hz' hzo
    by_cases he:z∈filledJuliaSet d a
    · have hF:criticalIter d a z∈filledJuliaSet d a:=by
        rw [mem_filledJuliaSet_iff_green hd,greenPotential_step d hd,greenPotential_zero_of_mem_filled hd he,mul_zero]
      have hDE:β.μ z=0:=hZero z he
      have hDF:β.μ (criticalIter d a z)=0:=hZero _ hF
      have hμ:dzbar (fun u=>D (criticalIter d a u)) z=β.μ z*dz (fun u=>D (criticalIter d a u)) z:=by
        obtain ⟨_,hBar⟩:=wirtinger_precompose_criticalIter d a z hz'.1
        have hh:dzbar (⇑D) (criticalIter d a z)=β.μ (criticalIter d a z)*dz (⇑D) (criticalIter d a z):=hz'.2.2.2.2
        rw [hBar,hh,hDE,hDF,zero_mul,zero_mul,zero_mul]
      exact holomorphic_quotient_at (hz'.1.comp z ((hasDerivAt_criticalIter d a z).differentiableAt.restrictScalars ℝ))
        hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hμ hz.2.2.2.2
    · exact hOut z hzo he
  have hAE:∀ᵐ w:ℂ,w∈D '' Ω → DifferentiableAt ℂ G w:=by
    filter_upwards [ae_inverse_of_null_image D
      (GeneralMultibrot.RigidityMRMT.qc_image_null hD) hAEd] with w hw hwO
    obtain ⟨z,hz,rfl⟩:=hwO
    simpa only [D.symm_apply_apply] using hw (by simpa only [D.symm_apply_apply] using hz)
  have hDhome:hD.1.1.homeomorph (⇑D)=D:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hD.inverse_isQCAnalytic
  rw [hDhome] at hI
  have hGo:IsOpen (D '' Ω):=D.isOpenMap _ hΩ
  have hReg:∀w∈D '' Ω,w≠D 0 → DifferentiableAt ℂ G w:=by
    intro w hw hw0
    let z:=D.symm w
    have hz:z≠0:=by intro e;exact hw0 (by rw [←e];exact (D.apply_symm_apply w).symm)
    have hf:ContDiff ℂ 1 (criticalIter d a):=by unfold criticalIter;fun_prop
    have hDer:deriv (criticalIter d a) z≠0:=by
      rw [(hasDerivAt_criticalIter d a z).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hz)
    obtain ⟨F,γ,hF,hLocal⟩:=qc_extend_holomorphic_germ hf hDer
    obtain ⟨γ₁,hFI⟩:=qc_comp hF hI
    obtain ⟨γ₂,hW⟩:=qc_comp hD hFI
    let W:=D ∘ F ∘ D.symm
    have hEq:W=ᶠ[𝓝 w]G:=by
      filter_upwards [hLocal.comp_tendsto (D.symm.continuous.continuousAt.tendsto (x:=w))] with u hu
      exact congrArg D hu
    obtain ⟨O,hEqO,hOo,hwO⟩:=_root_.mem_nhds_iff.mp hEq
    let V:=O∩D '' Ω
    have hVo:IsOpen V:=hOo.inter hGo
    have hwV:w∈V:=⟨hwO,hw⟩
    have hWAe:∀ᵐ u:ℂ,u∈V → DifferentiableAt ℂ W u:=by
      filter_upwards [hAE] with u hu huv
      have hLocal':W=ᶠ[𝓝 u]G:=Filter.eventually_of_mem (hOo.mem_nhds huv.1) hEqO
      exact (hu huv.2).congr_of_eventuallyEq hLocal'
    have hWeak:WeakActualGradientOn W V:=fun φ hφ hcs hs v=>qc_weakActualGradient hW φ hφ hcs (subset_univ _) v
    have hHolo:=holomorphicOn_of_weakGradient_ae_complex hVo hW.1.1.continuous.continuousOn hWeak hWAe
    exact (hHolo.differentiableAt (hVo.mem_nhds hwV)).congr_of_eventuallyEq hEq.symm
  intro w hw
  by_cases hn:w=D 0
  · subst w
    have hGc:Continuous G:=D.continuous.comp ((by unfold criticalIter;fun_prop:Continuous (criticalIter d a)).comp D.symm.continuous)
    have hAt:AnalyticAt ℂ G (D 0):=analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hGo.mem_nhds hw)] with z hz hzo
          exact hReg z hzo hz) hGc.continuousAt
    exact hAt.differentiableAt.differentiableWithinAt
  · exact (hReg w hw hn).differentiableWithinAt

/-- The literal actual exterior mating of a hybrid model produces a
holomorphic new degree-d return near the inserted filled set, and the
available neighborhood is a fixed Green sublevel of the new model.
This is the analytic family construction at one model parameter,
prior to any compact-limit or transversality argument. -/
theorem actual_mate_holomorphic_return {d:ℕ}(hd:2≤d){a a':ℂ}
    (ha:a∈multibrotSet d)(ha':a'∈multibrotSet d)
    {H:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)
    {O:Set ℂ}(hO:IsOpen O){g:ℂ → ℂ}(hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a (H z))
    {ξ:ℝ}(hξ:0<ξ)(hCollar:{w|greenPotential d a w<ξ}⊆H '' O):
    ∃D:ℂ≃ₜℂ,∃γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic D γ∧γ.K≤β.K∧
      (∀z∈filledJuliaSet d a',γ.μ z=0)∧
      DifferentiableOn ℂ (D ∘ cross d hd a a' ∘ H) (H⁻¹'(filledJuliaSet d a)ᶜ)∧
      DifferentiableOn ℂ (conjugateIter d a' D) (D '' {z|greenPotential d a' z<ξ}):=by
  obtain ⟨D,γ,hD,hK,hZero,hIh⟩:=actual_exterior_mating hd ha ha' hH
  let I:=D ∘ cross d hd a a' ∘ H
  let V:=H⁻¹'(filledJuliaSet d a)ᶜ
  have hVo:IsOpen V:=(isClosed_filledJuliaSet hd a).isOpen_compl.preimage H.continuous
  have hIinj:InjOn I V:=by
    intro z hz w hw h
    exact H.injective ((actual_exterior_conjugacy d hd ha ha').1 hz hw (D.injective h))
  let Ω:={z:ℂ|greenPotential d a' z<ξ}
  have hΩ:IsOpen Ω:=isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  refine ⟨D,γ,hD,hK,hZero,hIh,actual_conjugate_holomorphic_of_exterior hd hD hZero hΩ ?_⟩
  intro p hp hpK
  have hBack:=cross_green_inverse hd ha' ha p hpK
  obtain ⟨z,hzO,he⟩:=hCollar (show greenPotential d a (cross d hd a' a p)<ξ by rw [hBack.2.1];exact hp)
  have hzV:z∈V:=by change H z∉filledJuliaSet d a;rw [he];exact hBack.1
  have hIz:I z=D p:=by dsimp [I];rw [he,hBack.2.2]
  have hDz:deriv I z≠0:=ProperExterior.deriv_ne_zero_of_injOn hVo hIh hIinj hzV
  have hAn:=hIh.analyticAt (hVo.mem_nhds hzV)
  let s:=hAn.hasStrictDerivAt
  let L:=s.localInverse I _ _ hDz
  have hLd:DifferentiableAt ℂ L (D p):=by rw [←hIz];exact (s.to_localInverse hDz).hasDerivAt.differentiableAt
  have hLz:L (D p)=z:=by rw [←hIz];exact mem_of_mem_nhds (s.eventually_left_inverse hDz)
  have hgV:g z∈V:=by
    change H (g z)∉filledJuliaSet d a
    rw [hConj z hzO]
    intro e
    exact hzV (by
      rw [mem_filledJuliaSet_iff_green hd]
      have hG:=greenPotential_zero_of_mem_filled hd e
      rw [greenPotential_step d hd] at hG
      exact (mul_eq_zero.mp hG).resolve_left (by exact_mod_cast (show d≠0 by omega)))
  have hAt:DifferentiableAt ℂ (I ∘ g) z:=
    (hIh.differentiableAt (hVo.mem_nhds hgV)).comp z (hg.differentiableAt (hO.mem_nhds hzO))
  have hAt':DifferentiableAt ℂ (I ∘ g) (L (D p)):=hLz.symm ▸ hAt
  have hR:∀ᶠ w in 𝓝 (D p),I (L w)=w:=by rw [←hIz];exact s.eventually_right_inverse hDz
  have hNear:∀ᶠ w in 𝓝 (D p),L w∈O∩V:=
    hLd.continuousAt.tendsto.eventually (by rw [hLz];exact (hO.inter hVo).mem_nhds ⟨hzO,hzV⟩)
  have hEq:((I ∘ g) ∘ L) =ᶠ[𝓝 (D p)] (conjugateIter d a' D) := by
    filter_upwards [hR,hNear] with w hw hW
    have hDyn:(cross d hd a a') (criticalIter d a (H (L w)))=
      criticalIter d a' (cross d hd a a' (H (L w))):=(actual_exterior_conjugacy d hd ha ha').2.2.2 _ hW.2
    have hE:cross d hd a a' (H (L w))=D.symm w:=by
      apply D.injective
      rw [D.apply_symm_apply]
      exact hw
    change D (cross d hd a a' (H (g (L w))))=D (criticalIter d a' (D.symm w))
    rw [hConj _ hW.1,hDyn,hE]
  exact (hAt'.comp (D p) hLd).congr_of_eventuallyEq hEq.symm

end GeneralMultibrot.ActualPrimitiveMatingReturn
