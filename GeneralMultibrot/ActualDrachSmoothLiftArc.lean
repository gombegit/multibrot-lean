/- Actual horizontal holomorphic lift becomes a smooth physical
disk arc in the true Riemann chart. Its real hyperbolic arc length
is exactly the physical intrinsic length of the original lift,
by proven biholomorphic density covariance. -/
module
public import GeneralMultibrot.ActualDiskArcBallCover
public import GeneralMultibrot.ActualFiniteStripBandLifts
public import GeneralMultibrot.ActualJordanPunctureAreaGain

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachSmoothLiftArc
open GeneralMultibrot.ActualDiskArcBallCover
open GeneralMultibrot.ActualDiskPunctureCurvature (D)
open GeneralMultibrot.ActualFiniteStripBandLifts
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanPunctureAreaGain
open GeneralMultibrot.UnboundedCuspTheory (lam lam_nonneg)
set_option maxHeartbeats 2500000

theorem actual_horizontal_lift_arc {U:Set ℂ}(hU:IsOpen U){a:ℂ}
    (R:DiskCoordinates U a){p q y:ℝ}(hy:y∈Ioo p q){φ:ℂ→ℂ}
    (hφ:DifferentiableOn ℂ φ (extendedBand p q))
    (hM:MapsTo φ (extendedBand p q) U):
    let γ:ℝ→ℂ:=fun t=>R.ψ (φ ((t:ℂ)+(y:ℂ)*I))
    SmoothDiskArc γ∧ENNReal.ofReal (arcLength γ)=
      ∫⁻t in Ico (0:ℝ) 1,ENNReal.ofReal (lam U (φ ((t:ℂ)+(y:ℂ)*I)))*
        ‖deriv φ ((t:ℂ)+(y:ℂ)*I)‖ₑ:=by
  let Q:=R.ψ∘φ
  let w:ℝ→ℂ:=fun t=>(t:ℂ)+(y:ℂ)*I
  let γ:ℝ→ℂ:=Q∘w
  have hW:MapsTo w (Icc (0:ℝ) 1) (extendedBand p q):=by
    intro t ht
    change (w t).re∈Ioo (-1/2:ℝ) (3/2)∧(w t).im∈Ioo p q
    dsimp [w]
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
      mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add]
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hy⟩
  have hQ:DifferentiableOn ℂ Q (extendedBand p q):=R.ψd.comp hφ hM
  have hDγ(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt γ (deriv Q (w t)) t:=by
    have h1:HasDerivAt Q (deriv Q (w t)) (w t):=
      (hQ.differentiableAt ((extendedBand_open p q).mem_nhds (hW ht))).hasDerivAt
    have hwD:HasDerivAt w (1:ℂ) t:=by
      simpa [w] using ((hasDerivAt_id' t).ofReal_comp.add_const ((y:ℂ)*I))
    have H:=(h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hwD
    simpa [γ] using H
  have hγ:SmoothDiskArc γ:=by
    refine ⟨fun t ht=>R.ψb.mapsTo (hM (hW ht)),hQ.continuousOn.comp (by fun_prop) hW,
      fun t ht=>(hDγ t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt,?_⟩
    have hQdc:ContinuousOn (deriv Q) (extendedBand p q):=(hQ.analyticOnNhd (extendedBand_open p q)).deriv.continuousOn
    exact (hQdc.comp (by fun_prop) hW).congr (fun t ht=>(hDγ t ht).deriv)
  have hSpeed(t:ℝ)(ht:t∈Icc 0 1):speed γ t=lam U (φ (w t))*‖deriv φ (w t)‖:=by
    have H:=actual_lam_biholo hU isOpen_ball R.ψd R.φd R.ψb.mapsTo R.φb.mapsTo
      R.left (hM (hW ht))
    have hφd:HasDerivAt φ (deriv φ (w t)) (w t):=
      (hφ.differentiableAt ((extendedBand_open p q).mem_nhds (hW ht))).hasDerivAt
    have hψd:HasDerivAt R.ψ (deriv R.ψ (φ (w t))) (φ (w t)):=
      (R.ψd.differentiableAt (hU.mem_nhds (hM (hW ht)))).hasDerivAt
    have hQd:(deriv Q (w t))=deriv R.ψ (φ (w t))*deriv φ (w t):=(hψd.comp (w t) hφd).deriv
    rw [speed,(hDγ t ht).deriv,hQd,norm_mul,←mul_assoc]
    exact congrArg (fun r:ℝ=>r*‖deriv φ (w t)‖) H
  have hIO:IntervalIntegrable (speed γ) volume 0 1:=by
    have hC:ContinuousOn (speed γ) (uIcc (0:ℝ) 1):=by
      rw [uIcc_of_le zero_le_one]
      exact speed_cont hγ
    exact hC.intervalIntegrable
  refine ⟨hγ,?_⟩
  change ENNReal.ofReal (arcLength γ)=
    ∫⁻t in Ico (0:ℝ) 1,ENNReal.ofReal (lam U (φ (w t)))*‖deriv φ (w t)‖ₑ
  rw [arcLength,intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hIO)
      (ae_of_all _ fun t=>mul_nonneg (lam_nonneg _ _) (norm_nonneg _)),
    setLIntegral_congr (Ico_ae_eq_Ioc (a:=(0:ℝ)) (b:=1) (μ:=volume)).symm]
  apply setLIntegral_congr_fun measurableSet_Ico
  intro t ht
  change ENNReal.ofReal (speed γ t)=ENNReal.ofReal (lam U (φ (w t)))*‖deriv φ (w t)‖ₑ
  rw [hSpeed t (Ico_subset_Icc_self ht),ENNReal.ofReal_mul (lam_nonneg _ _),ofReal_norm]

end GeneralMultibrot.ActualDrachSmoothLiftArc
