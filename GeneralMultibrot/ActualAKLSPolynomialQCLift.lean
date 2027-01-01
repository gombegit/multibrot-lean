/- Genuine global quasiconformal lifting through two unicritical
polynomials of the same degree. Arbitrary critical-value comparisons
are allowed: there is no assumed identity disk near the critical value. -/
module
public import GeneralMultibrot.ActualAKLSGeneralPowerQC
public import GeneralMultibrot.ActualAKLSQCLocalDistortion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSGeneralPowerQC GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualAKLSPolynomialQCLift
set_option maxHeartbeats 3000000

lemma actual_affine_QC_one {a:ℂ}(ha:a ≠ 0)(c:ℂ):
    ∃ b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>a*z+c) b∧b.K≤1:=by
  obtain ⟨b,hb⟩:=qc_affine ha c
  have hμ:∀ᵐ z:ℂ,‖b.μ z‖≤0:=by
    filter_upwards [hb.2.2] with z hz
    have hd:HasDerivAt (fun z:ℂ=>a*z+c) a z:=by simpa using ((hasDerivAt_id' z).const_mul a).add_const c
    change dzbar (fun z:ℂ=>a*z+c) z=b.μ z*dz (fun z:ℂ=>a*z+c) z at hz
    rw [dz_eq_deriv_of_differentiableAt_complex hd.differentiableAt,hd.deriv,
      dzbar_eq_zero_of_differentiableAt_complex hd.differentiableAt] at hz
    simp [(mul_eq_zero.1 hz.symm).resolve_right ha]
  have hK:b.K≤1:=K_le_of_normInf le_rfl (by norm_num;exact normInf_le_of_ae le_rfl hμ)
  exact ⟨b,hb,hK⟩

theorem actual_polynomial_QC_lift {d:ℕ}(hd:2 ≤ d){a c:ℂ}{H:ℂ→ℂ}
    {b:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H b)
    (hValue:H a=c):
    ∃J:ℂ→ℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J bJ∧bJ.K ≤ b.K∧J 0=0∧
      (∀z:ℂ,criticalIter d c (J z)=H (criticalIter d a z))∧
      (∀z ζ:ℂ,ζ^d=1→J (z*ζ)=J z*ζ):=by
  obtain ⟨bA,hA,hAK⟩:=actual_affine_QC_one (a:=1) one_ne_zero a
  obtain ⟨bC,hC,hCK⟩:=actual_affine_QC_one (a:=1) one_ne_zero (-c)
  obtain ⟨bHa,hHa,hHaK⟩:=actual_qc_comp_bound hH hA
  obtain ⟨bQ,hQ,hQK⟩:=actual_qc_comp_bound hC hHa
  let Q:ℂ→ℂ:=fun z=>H (z+a)-c
  have hQ':NoWanderingDomains.IsQCAnalytic Q bQ:=by
    simpa [Q,Function.comp_def,sub_eq_add_neg] using hQ
  have hQ0:Q 0=0:=by simp [Q,hValue]
  have hQB:bQ.K≤b.K:=by
    calc
      _ ≤ bC.K*bHa.K:=hQK
      _ ≤ 1*bHa.K:=mul_le_mul_of_nonneg_right hCK (by linarith [bHa.one_le_K])
      _ ≤ b.K:=by
        rw [one_mul]
        exact hHaK.trans (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hAK (by linarith [b.one_le_K]))
  obtain ⟨J,bJ,hJ,hJK,hJ0,hEq,hEquiv⟩:=actual_general_power_qc_lift hd hQ' hQ0
  refine ⟨J,bJ,hJ,hJK.trans hQB,hJ0,?_,hEquiv⟩
  intro z
  unfold criticalIter
  rw [hEq]
  simp [Q]

end GeneralMultibrot.ActualAKLSPolynomialQCLift
