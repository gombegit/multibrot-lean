/- Actual physical separator-ball width estimate via the true
canonical annular columns, their actual holomorphic Jacobian
and Cauchy-Schwarz. No claim about nonsmooth arbitrary paths
is needed, since the genuine straight canonical leaves suffice.
-/
module
public import GeneralMultibrot.ActualDiskUnionMetric
public import GeneralMultibrot.ActualStripBandLengthArea
public import GeneralMultibrot.ActualReturnDiskNormalForm

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachColumnWidth
open GeneralMultibrot.ActualDiskLoopLocalMetric GeneralMultibrot.ActualDiskUnionMetric
open GeneralMultibrot.ActualDiskPunctureCurvature (D)
open GeneralMultibrot.ActualFiniteStripBandLifts GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualStripBandLengthArea
open GeneralMultibrot.ActualAnalyticRingLevel GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedCuspTheory (lintegral_image_holo)
open GeneralMultibrot.FoliatedRectangleFlow (sq_lintegral_mul_le)
set_option maxHeartbeats 3500000

/-- Every actual vertical canonical column has sufficient metric
length, so the actual Euclidean energy is at least 1/height.
This is the direct rectangle proof including actual Jacobians. -/
theorem actual_column_energy_lower {h:ℝ}(hh:0<h){Q:ℂ→ℂ}
    (hQ:DifferentiableOn ℂ Q (S h))(hQi:InjOn Q (fundamentalBand 0 h))
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hLength:∀x∈Ico (0:ℝ) 1,1≤∫⁻y in Ioo (0:ℝ) h,
      ρ (Q ((x:ℂ)+(y:ℂ)*I))*‖deriv Q ((x:ℂ)+(y:ℂ)*I)‖ₑ):
    (ENNReal.ofReal h)⁻¹≤∫⁻w,(ρ w)^2:=by
  classical
  let R:=S h
  let B:=fundamentalBand 0 h
  let Q0:=R.piecewise Q (fun _=>0)
  have hQ0:Measurable Q0:=hQ.continuousOn.measurable_piecewise continuousOn_const (isOpen_S h).measurableSet
  let g:ℂ→ℝ≥0∞:=fun w=>ρ (Q0 w)*‖deriv Q w‖ₑ
  have hg:Measurable g:=(hρ.comp hQ0).mul (measurable_deriv Q).enorm
  have hEq(w:ℂ)(hw:w∈R):g w=ρ (Q w)*‖deriv Q w‖ₑ:=by simp [g,Q0,hw]
  have hL(x:ℝ)(hx:x∈Ico 0 1):
      1≤∫⁻y in Ioo (0:ℝ) h,g ((x:ℂ)+(y:ℂ)*I):=by
    refine (hLength x hx).trans_eq ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    exact (hEq _ (by
      change 0<((x:ℂ)+(y:ℂ)*I).im ∧ ((x:ℂ)+(y:ℂ)*I).im<h
      exact ⟨by simpa [add_im,mul_im] using hy.1,by simpa [add_im,mul_im] using hy.2⟩)).symm
  have hE(x:ℝ)(hx:x∈Ico 0 1):
      (ENNReal.ofReal h)⁻¹≤∫⁻y in Ioo (0:ℝ) h,(g ((x:ℂ)+(y:ℂ)*I))^2:=by
    have hM:Measurable (fun y:ℝ=>g ((x:ℂ)+(y:ℂ)*I)):=hg.comp (by fun_prop)
    have H:=sq_lintegral_mul_le (volume.restrict (Ioo (0:ℝ) h)) (measurable_const (a:=(1:ℝ≥0∞))) hM
    simp only [one_mul,one_pow,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero] at H
    have h1:1≤ENNReal.ofReal h*(∫⁻y in Ioo (0:ℝ) h,(g ((x:ℂ)+(y:ℂ)*I))^2):=
      ((show 1≤(∫⁻y in Ioo (0:ℝ) h,g ((x:ℂ)+(y:ℂ)*I))^2 from by
        simpa only [one_pow] using pow_le_pow_left' (hL x hx) 2)).trans H
    have hH0:ENNReal.ofReal h≠0:=by simp [hh]
    calc
      _=(ENNReal.ofReal h)⁻¹*1:=by simp
      _≤(ENNReal.ofReal h)⁻¹*(ENNReal.ofReal h*(∫⁻y in Ioo (0:ℝ) h,(g ((x:ℂ)+(y:ℂ)*I))^2)):=
        mul_le_mul_of_nonneg_left h1 bot_le
      _=_:=by rw [←mul_assoc,ENNReal.inv_mul_cancel hH0 ENNReal.ofReal_ne_top,one_mul]
  have hFub:(∫⁻x in Ico (0:ℝ) 1,∫⁻y in Ioo (0:ℝ) h,(g ((x:ℂ)+(y:ℂ)*I))^2)=
      ∫⁻w in B,(g w)^2:=by
    have hg2:Measurable (fun w=>g w^2):=hg.pow_const 2
    have e:Measurable (fun p:ℝ×ℝ=>g ((p.1:ℂ)+(p.2:ℂ)*I)^2):=hg2.comp (by fun_prop)
    have h1:B=Complex.measurableEquivRealProd⁻¹'(Ico 0 1 ×ˢ Ioo 0 h):=by ext w;rfl
    have h2:=Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
      (measurableSet_Ico.prod measurableSet_Ioo) (s:=Ico 0 1 ×ˢ Ioo 0 h) e
    rw [←h1] at h2
    have h3:∀w:ℂ,g ((Complex.measurableEquivRealProd w).1+
      (Complex.measurableEquivRealProd w).2*I)^2=g w^2:=fun w=>congrArg (fun v=>g v^2) (Complex.re_add_im w)
    simp only [h3] at h2
    rw [h2,Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod _ e.aemeasurable]
  have hMass:=setLIntegral_mono' (μ:=volume) measurableSet_Ico hE
  rw [setLIntegral_const,Real.volume_Ico] at hMass
  norm_num only [sub_zero,ENNReal.ofReal_one,mul_one] at hMass
  rw [hFub] at hMass
  have hEnergy:(∫⁻w in B,(g w)^2)=∫⁻w in Q '' B,(ρ w)^2:=by
    rw [lintegral_image_holo (fundamentalBand_meas 0 h)
      (fun w hw=>hQ.differentiableAt ((isOpen_S h).mem_nhds
        (extendedBand_strip le_rfl le_rfl (fundamentalBand_sub 0 h hw)))) hQi]
    apply setLIntegral_congr_fun (fundamentalBand_meas 0 h)
    intro w hw
    change g w^2=ENNReal.ofReal (‖deriv Q w‖^2)*(ρ (Q w))^2
    rw [hEq w (extendedBand_strip le_rfl le_rfl (fundamentalBand_sub 0 h hw)),
      mul_pow,mul_comm,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
  exact hMass.trans (hEnergy.le.trans (setLIntegral_le_lintegral _ _))

/-- A genuine physical Jordan annulus whose every canonical
column meets some given small ball, in its actual disk Riemann
chart, satisfies a width upper bound linear in the number of
expanded balls. The exit from the expanded ball is automatic
by compactness and the actual normalized annular height. -/
theorem actual_disk_separator_ball_width {U K:Set ℂ}
    (hU:TauCeti.IsJordanDomain U){a:ℂ}(ha:a∈U)
    (R:DiskCoordinates U a)(A:RingCoordinates U K)(M:MarkedRingHeight A)
    {N:ℕ}{z:Fin N→ℂ}(hz:∀i,z i∈D)
    {L:ℝ}(hL:0≤L)(hψ:∀v:ℝ,‖deriv Real.smoothTransition v‖≤L)
    (hMeet:∀x∈Ico (0:ℝ) 1,∃y∈Ioo (0:ℝ) A.h,∃i,
      R.ψ (A.P ((x:ℂ)+(y:ℂ)*I))∈innerBall (z i)):
    (ENNReal.ofReal A.h)⁻¹≤ENNReal.ofReal (256*Real.pi*L^2*(N:ℝ)):=by
  let h:=A.h
  have hh:0<h:=A.chart.af.h_pos
  let Q:=R.ψ∘A.P
  have hQM:MapsTo Q (S h) D:=fun w hw=>R.ψb.mapsTo (A.chart.af.maps hw).1
  have hQ:DifferentiableOn ℂ Q (S h):=R.ψd.comp A.chart.af.diff (fun _ hw=>(A.chart.af.maps hw).1)
  have hQi:InjOn Q (fundamentalBand 0 h):=by
    intro w hw v hv he
    have hwS:=extendedBand_strip (show 0≤(0:ℝ) from le_rfl) le_rfl (fundamentalBand_sub 0 h hw)
    have hvS:=extendedBand_strip (show 0≤(0:ℝ) from le_rfl) le_rfl (fundamentalBand_sub 0 h hv)
    exact fundamentalBand_inj A le_rfl le_rfl hw hv
      (R.ψb.injOn (A.chart.af.maps hwS).1 (A.chart.af.maps hvS).1 he)
  have hLen:∀x∈Ico (0:ℝ) 1,1≤∫⁻ y in Ioo (0:ℝ) h,
      metric z L (Q ((x:ℂ)+(y:ℂ)*I))*‖deriv Q ((x:ℂ)+(y:ℂ)*I)‖ₑ:=by
    intro x hx
    obtain ⟨y0,hy0,i,hHit⟩:=hMeet x hx
    let K₀:=outerBall (z i)
    have hK₀:IsCompact K₀:=isCompact_closedBall _ _
    have hK₀D:K₀⊆D:=outerBall_disk (hz i)
    have hKn:K₀.Nonempty:=⟨z i,mem_closedBall_self (half_pos (defect_pos (hz i))).le⟩
    let H:ℂ→ℝ:=M.u∘R.φ
    have hHC:ContinuousOn H K₀:=M.cont.comp_continuousOn (R.φd.continuousOn.mono hK₀D)
    obtain ⟨v,hv,hMax⟩:=hK₀.exists_isMaxOn hKn hHC
    have hVU:R.φ v∈U:=R.φb.mapsTo (hK₀D hv)
    have hm:H v<1:=by
      by_cases hK:R.φ v∈K
      · dsimp [H];rw [M.low _ hK];norm_num
      · exact (M.middle _ ⟨hVU,hK⟩).2
    let y1:ℝ:=(max y0 (h*H v)+h)/2
    have hy01:y0<y1:=by
      dsimp [y1]
      linarith [le_max_left y0 (h*H v),hy0.2]
    have hy1:y1<h:=by
      have hP:h*H v<h:=by nlinarith [mul_pos hh (sub_pos.mpr hm)]
      dsimp [y1]
      linarith [max_lt hy0.2 hP]
    have hyV:h*H v<y1:=by
      have hP:h*H v<h:=by nlinarith [mul_pos hh (sub_pos.mpr hm)]
      dsimp [y1]
      linarith [le_max_right y0 (h*H v),hP]
    let γ:ℝ→ℂ:=fun y=>Q ((x:ℂ)+(y:ℂ)*I)
    have hS(y:ℝ)(hy:y∈Icc y0 y1):((x:ℂ)+(y:ℂ)*I)∈S h:=by
      change 0<((x:ℂ)+(y:ℂ)*I).im ∧ ((x:ℂ)+(y:ℂ)*I).im<h
      exact ⟨by simpa [add_im,mul_im] using hy0.1.trans_le hy.1,
        by simpa [add_im,mul_im] using hy.2.trans_lt hy1⟩
    have hMap:MapsTo γ (Icc y0 y1) D:=fun y hy=>hQM (hS y hy)
    have hExit:γ y1∉outerBall (z i):=by
      intro hn
      have Hmax:H (γ y1)≤H v:=hMax hn
      have hE:R.φ (γ y1)=A.P ((x:ℂ)+(y1:ℂ)*I):=
        R.left _ (A.chart.af.maps (hS y1 ⟨hy01.le,le_rfl⟩)).1
      have hVal:H (γ y1)=y1/h:=by
        dsimp [H]
        rw [hE,M.strip _ (hS y1 ⟨hy01.le,le_rfl⟩)]
        simp [h]
      rw [hVal] at Hmax
      exact not_le_of_gt hyV (by linarith [(div_le_iff₀ hh).1 Hmax])
    have hC:ContinuousOn γ (Icc y0 y1):=hQ.continuousOn.comp (by fun_prop) hS
    have hDiff:DifferentiableOn ℝ γ (Ioo y0 y1):=(hQ.restrictScalars ℝ).comp
      (by fun_prop) (fun y hy=>hS y (Ioo_subset_Icc_self hy))
    have hDer(y:ℝ)(hy:y∈Icc y0 y1):deriv γ y=deriv Q ((x:ℂ)+(y:ℂ)*I)*I:=by
      have hQd:HasDerivAt Q (deriv Q ((x:ℂ)+(y:ℂ)*I)) ((x:ℂ)+(y:ℂ)*I):=
        (hQ.differentiableAt ((isOpen_S h).mem_nhds (hS y hy))).hasDerivAt
      have haff:HasDerivAt (fun t:ℂ=>(x:ℂ)+t*I) I (y:ℂ):=by
        simpa using ((hasDerivAt_id' (y:ℂ)).mul_const I).const_add (x:ℂ)
      simpa [γ] using ((hQd.comp (y:ℂ) haff).comp_ofReal).deriv
    have hDC:ContinuousOn (deriv γ) (Icc y0 y1):=by
      have hQa:=hQ.analyticOnNhd (isOpen_S h)
      have hQdc:ContinuousOn (deriv Q) (S h):=hQa.deriv.continuousOn
      exact ((hQdc.comp (by fun_prop) hS).mul continuousOn_const).congr hDer
    have H:=actual_disk_metric_segment hz hL hψ hy01 hMap hC hDiff hDC i hHit hExit
    have hSub:Ioc y0 y1⊆Ioo 0 h:=fun y hy=>⟨hy0.1.trans hy.1,hy.2.trans_lt hy1⟩
    have hEq:(∫⁻y in Ioc y0 y1,metric z L (γ y)*‖deriv γ y‖ₑ)=
        ∫⁻y in Ioc y0 y1,metric z L (Q ((x:ℂ)+(y:ℂ)*I))*‖deriv Q ((x:ℂ)+(y:ℂ)*I)‖ₑ:=by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro y hy
      change metric z L (γ y)*‖deriv γ y‖ₑ=metric z L (γ y)*‖deriv Q ((x:ℂ)+(y:ℂ)*I)‖ₑ
      rw [hDer y (Ioc_subset_Icc_self hy),eNorm_mul,←ofReal_norm I,Complex.norm_I,ENNReal.ofReal_one,mul_one]
    exact H.trans (hEq.le.trans (lintegral_mono_set hSub))
  exact (actual_column_energy_lower hh hQ hQi (metric_meas hz L) hLen).trans (metric_area hz hL)

end GeneralMultibrot.ActualDrachColumnWidth
