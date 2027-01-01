/- Reconstructed quantitative principal Beltrami solution for an actual
finite-time smooth QR map. No invariant line-field hypothesis or
unbounded-time accumulation of distortion is used. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoQR
public import GeneralMultibrot.RigidityMRMT
public import GeneralMultibrot.ActualUniformGRTubingQC
public import GeneralMultibrot.RigidityBeltrami
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.RigidityBeltrami
open NoWanderingDomains
namespace GeneralMultibrot.ActualPrimitivePseudoFinitePrincipal
set_option maxHeartbeats 2200000

/-- The finite physical distortion bound gives a genuine principal
whole-plane solution, with the exact coefficient of the given map
and no extra distortion at a derivative-zero point. -/
theorem actual_finite_QR_principal {G:ℂ→ℂ}{κ:ℝ}(hκ:1≤κ)
    (hQR:∀z,QR κ (fderiv ℝ G z)){S:Set ℂ}(hS:IsCompact S)
    (hOut:∀z∉S,QR 1 (fderiv ℝ G z)):
    ∃E:ℂ≃ₜℂ,∃b:BeltramiCoeff,IsQCAnalytic E b∧b.K≤κ∧
      IsPrincipalSolution b E∧(∀z,NoWanderingDomains.dzbar G z=b.μ z*NoWanderingDomains.dz G z)∧∀z∉S,b.μ z=0:=by
  let k:ℝ:=(κ-1)/(κ+1)
  have hk:0≤k:=div_nonneg (sub_nonneg.mpr hκ) (by linarith)
  have hk1:k<1:=by dsimp[k];rw[div_lt_iff₀ (by linarith)];linarith
  let μ:ℂ→ℂ:=fun z=>NoWanderingDomains.dzbar G z/NoWanderingDomains.dz G z
  have hμm:Measurable μ:=(RigidityBeltrami.measurable_dzbar G).div (RigidityBeltrami.measurable_dz G)
  have hBound(z:ℂ):‖NoWanderingDomains.dzbar G z‖≤k*‖NoWanderingDomains.dz G z‖:=actual_qr_wirtinger_bound hκ (hQR z)
  have hb(z:ℂ):‖μ z‖≤k:=by
    by_cases h:NoWanderingDomains.dz G z=0
    · simp[μ,h,hk]
    · dsimp[μ];rw[norm_div];exact (div_le_iff₀ (norm_pos_iff.2 h)).2 (hBound z)
  have hEq(z:ℂ):NoWanderingDomains.dzbar G z=μ z*NoWanderingDomains.dz G z:=by
    by_cases hz:NoWanderingDomains.dz G z=0
    · have he:NoWanderingDomains.dzbar G z=0:=by
        have h:=hBound z
        rw[hz,norm_zero,mul_zero] at h
        exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
      simp[hz,he]
    · exact (div_mul_cancel₀ _ hz).symm
  have hOff(z:ℂ)(hz:z∉S):μ z=0:=by
    have h:=actual_qr_wirtinger_bound (show (1:ℝ)≤1 from le_rfl) (hOut z hz)
    norm_num at h
    have he:NoWanderingDomains.dzbar G z=0:=h
    simp[μ,he]
  obtain ⟨b,hbμ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμm hk1
    (Eventually.of_forall hb)
  obtain ⟨R,hR⟩:=hS.isBounded.exists_norm_le
  obtain ⟨J,hJ⟩:=exists_isPrincipalSolution b (R:=R)
    (fun z hz=>by rw[hbμ];exact hOff z (fun hz'=>not_lt_of_ge (hR z hz') hz))
  let E:=hJ.isQCAnalytic.1.1.homeomorph J
  have hE:(⇑E:ℂ→ℂ)=J:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  refine ⟨E,b,?_,?_,?_,?_,?_⟩
  · rw[hE];exact hJ.isQCAnalytic
  · exact K_le_of_normInf hκ (normInf_le_of_ae hk (by rw[hbμ];exact Eventually.of_forall hb))
  · rw[hE];exact hJ
  · intro z;rw[hbμ];exact hEq z
  · intro z hz;rw[hbμ];exact hOff z hz
end GeneralMultibrot.ActualPrimitivePseudoFinitePrincipal
