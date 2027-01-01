/- Invert ANY global QC comparison fixing zero. In contrast
to the compact-support lemma, no identity near infinity is
assumed. Continuity at the inversion pole comes from genuine
plane properness, and isolated-point removal is checked by
the existing local-global analytic QC theorem. -/
module
public import GeneralMultibrot.ActualAKLSRadiusSeedBundle
public import GeneralMultibrot.ActualAKLSQCOffPoint
public import GeneralMultibrot.RigidityGlobalTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualAKLSInversionLocalQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualAKLSQCOffPoint GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4000000

theorem actual_uniform_local_qc_ae_off_zero {J:ℂ→ℂ}{K:ℝ}(hK:1≤K)
    (hLocal:∀z:ℂ,z≠0→∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
       NoWanderingDomains.IsQCAnalytic g b∧b.K≤K∧g=ᶠ[𝓝 z]J):
    ∀ᵐ z:ℂ,DifferentiableAt ℝ J z∧dz J z≠0∧
      ‖dzbar J z/dz J z‖≤(K-1)/(K+1):=by
  let P(z:ℂ):Prop:=DifferentiableAt ℝ J z∧dz J z≠0∧‖dzbar J z/dz J z‖≤(K-1)/(K+1)
  change ∀ᵐ z:ℂ,P z
  have hOff:∀ᵐ z:ℂ,z≠0→P z:=by
    rw[ae_iff]
    let S:={z:ℂ|¬(z≠0→P z)}
    apply measure_null_of_locally_null S
    intro z hz
    have hz0:z≠0:=fun he=>hz (fun h=>False.elim (h he))
    obtain ⟨g,b,hg,hb,hEq⟩:=hLocal z hz0
    obtain ⟨O,hOeq,hOo,hzO⟩:=_root_.mem_nhds_iff.mp hEq
    refine ⟨S∩O,inter_mem_nhdsWithin S (hOo.mem_nhds hzO),?_⟩
    have hGood:=local_qc_ae_ratio hg hK hb
    refine measure_mono_null ?_ (ae_iff.mp hGood)
    intro w hw h
    have hLoc:g=ᶠ[𝓝 w]J:=Filter.eventually_of_mem (hOo.mem_nhds hw.2) hOeq
    have hd:fderiv ℝ g w=fderiv ℝ J w:=hLoc.fderiv_eq
    have hdz:dz g w=dz J w:=by unfold dz;rw[hd]
    have hdb:dzbar g w=dzbar J w:=by unfold dzbar;rw[hd]
    exact hw.1 (fun _=>⟨h.1.congr_of_eventuallyEq hLoc.symm,hdz ▸ h.2.1,
      by rw[←hdz,←hdb];exact h.2.2⟩)
  have hNZ:∀ᵐ z:ℂ,z≠0:=measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  filter_upwards[hOff,hNZ] with z hz hz';exact hz hz'

theorem actual_inversion_conj_global_QC {H:ℂ→ℂ}
    {b:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H b)
    (h0:H 0=0):
    ∃b':NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (invConj H) b'∧
      invConj H 0=0:=by
  let J:=invConj H
  let E:=hH.1.1.homeomorph H
  have hE:⇑E=H:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hJ0:J 0=0:=by simp[J,invConj,h0]
  have hH0(z:ℂ)(hz:z≠0):H z≠0:=fun he=>hz (hH.1.1.injective (he.trans h0.symm))
  have hJc:Continuous J:=by
    rw[continuous_iff_continuousAt]
    intro z
    by_cases he:z=0
    · subst z
      rw[continuousAt_iff_punctured_nhds,hJ0]
      have hFar:Tendsto H (cobounded ℂ) (cobounded ℂ):=by simpa only[hE] using tendsto_homeomorph_cobounded E
      exact tendsto_inv₀_cobounded.comp (hFar.comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ)))
    · have hk:ContinuousAt (fun z:ℂ=>H z⁻¹) z:=
        hH.1.1.continuous.continuousAt.comp (continuousAt_inv₀ he)
      exact hk.inv₀ (hH0 _ (inv_ne_zero he))
  have hJi:Injective J:=by
    intro z w he;exact inv_injective (hH.1.1.injective (inv_injective he))
  have hJs:Surjective J:=by
    intro z;obtain ⟨w,hw⟩:=hH.1.1.surjective z⁻¹
    exact ⟨w⁻¹,by simp[J,invConj,hw]⟩
  have hJ:IsHomeomorph J:=⟨hJc,(fun U hU=>hU.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ)
    hJc.continuousOn hJi.injOn rfl),hJi,hJs⟩
  obtain ⟨D,hD,hGerm⟩:=actual_uniform_inversion_germ_QC
  have hDK:1≤D*b.K*D:=by
    have h1:1≤D*b.K:=by
      calc
        _=1*1:=by ring
        _≤D*b.K:=mul_le_mul hD b.one_le_K (by norm_num) (by linarith)
    calc
      _=1*1:=by ring
      _≤D*b.K*D:=mul_le_mul h1 hD (by norm_num) (by linarith)
  have hLocal:∀z:ℂ,z≠0→∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧bG.K≤D*b.K*D∧G=ᶠ[𝓝 z]J:=by
    intro z hz
    obtain ⟨A,bA,hA,hAK,hAe⟩:=hGerm z hz
    obtain ⟨B,bB,hB,hBK,hBe⟩:=hGerm (H z⁻¹) (hH0 _ (inv_ne_zero hz))
    obtain ⟨b1,h1,h1K⟩:=actual_qc_comp_bound hH hA
    obtain ⟨b2,h2,h2K⟩:=actual_qc_comp_bound hB h1
    refine ⟨B∘H∘A,b2,h2,?_,?_⟩
    · calc
        _ ≤ bB.K*b1.K:=h2K
        _ ≤ D*(b.K*D):=mul_le_mul hBK
            (h1K.trans (mul_le_mul_of_nonneg_left hAK (by linarith [b.one_le_K])))
            (by linarith [b1.one_le_K]) (by linarith)
        _ = _:=by ring
    · have hNear:=hBe.comp_tendsto
        (hH.1.1.continuous.continuousAt.comp (continuousAt_inv₀ hz)).tendsto
      filter_upwards[hAe,hNear] with w hw hw'
      change B (H (A w))=(H w⁻¹)⁻¹
      rw[hw];exact hw'
  obtain ⟨b',hb',_⟩:=actual_qc_of_local_comparisons_off_point_ae_ratio hJ (x₀:=0)
    hDK (actual_uniform_local_qc_ae_off_zero hDK hLocal)
    (fun z hz=>by obtain ⟨g,bG,hg,_,he⟩:=hLocal z hz;exact ⟨g,bG,hg,he⟩)
  exact ⟨b',hb',hJ0⟩

end GeneralMultibrot.ActualB14PieceQc
