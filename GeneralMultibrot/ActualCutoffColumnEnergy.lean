/- Every genuine physical annular column charges one unit of a
real cutoff changing from one near the inner compact to zero near
the outer frontier. An arbitrary holomorphic F may intervene;
its exact derivative is included in the measured metric. -/
module
public import GeneralMultibrot.ActualDrachBandLengthLower
public import GeneralMultibrot.ActualAnnularEquilibriumEnergy

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal Classical
namespace GeneralMultibrot.ActualCutoffColumnEnergy
open GeneralMultibrot.CanonicalGauss GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualDrachBandLengthLower GeneralMultibrot.ActualDrachColumnWidth
open GeneralMultibrot.ActualFiniteStripBandLifts
set_option maxHeartbeats 5000000

theorem continuous_W_of_one {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v):Continuous (W v):=by
  have hD:ContDiff ℝ 0 (fderiv ℝ v):=hv.fderiv_right (by norm_num)
  have hc:Continuous (fderiv ℝ v):=hD.continuous
  unfold W
  exact (Complex.continuous_ofReal.comp (hc.clm_apply continuous_const)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (hc.clm_apply continuous_const)))

def pulledCutDensity (U:Set ℂ)(F:ℂ→ℂ)(v:ℂ→ℝ)(z:ℂ):ℝ≥0∞:=
  U.indicator (fun w=>ENNReal.ofReal (‖W v (F w)‖*‖deriv F w‖)) z

theorem pulledCutDensity_meas {U:Set ℂ}(hU:IsOpen U){F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F U){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v):
    Measurable (pulledCutDensity U F v):=by
  have hG:ContinuousOn (fun w=>‖W v (F w)‖*‖deriv F w‖) U:=
    ((continuous_W_of_one hv).comp_continuousOn hF.continuousOn).norm.mul
      ((hF.analyticOnNhd hU).deriv.continuousOn.norm)
  have he:pulledCutDensity U F v=U.piecewise
      (fun w=>ENNReal.ofReal (‖W v (F w)‖*‖deriv F w‖)) (fun _=>0):=by
    funext w
    by_cases hw:w∈U <;> simp [pulledCutDensity,hw]
  rw [he]
  exact (ENNReal.continuous_ofReal.comp_continuousOn hG).measurable_piecewise
    continuousOn_const hU.measurableSet

/-- Actual column energy lower bound for a cutoff measured after a
holomorphic map F, not necessarily an injective annular cover. -/
theorem actual_cutoff_column_energy {U A:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    (hAA:closure A⊆U)(C:RingCoordinates U (closure A))(M:MarkedRingHeight C)
    {F:ℂ→ℂ}(hFd:DifferentiableOn ℂ F U){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    {O₀ O₁:Set ℂ}(hO₀:IsOpen O₀)(hO₁:IsOpen O₁)
    (hA₀:closure A⊆O₀)(hU₁:frontier U⊆O₁)
    (hv₀:∀z∈O₀,v (F z)=1)(hv₁:∀z∈O₁,v (F z)=0):
    (ENNReal.ofReal C.h)⁻¹≤∫⁻z,(pulledCutDensity U F v z)^2:=by
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  let ρ:=pulledCutDensity U F v
  have hρ:Measurable ρ:=pulledCutDensity_meas hU.isOpen hFd hv
  have hWc:=continuous_W_of_one hv
  have hP:=C.chart.af.diff
  have hPc:=hP.continuousOn
  have hPM:MapsTo C.P (S h) U:=fun w hw=>(C.chart.af.maps hw).1
  have hQ:DifferentiableOn ℂ (F∘C.P) (S h):=hFd.comp hP hPM
  have hPi:InjOn C.P (fundamentalBand 0 h):=fundamentalBand_inj C le_rfl le_rfl
  apply actual_column_energy_lower hh hP hPi hρ
  intro x hx
  let p:ℝ→ℂ:=fun y=>(x:ℂ)+(y:ℂ)*I
  let g:ℝ→ℂ:=fun t=>C.P ((x:ℂ)+((h*t:ℝ):ℂ)*I)
  have ⟨gc,g0,g1⟩:=actual_column_crossing hU hAA C M x
  have hN₀:O₀∈𝓝ˢ (closure A):=mem_nhdsSet_iff_exists.2 ⟨O₀,hO₀,hA₀,subset_rfl⟩
  have hN₁:O₁∈𝓝ˢ (frontier U):=mem_nhdsSet_iff_exists.2 ⟨O₁,hO₁,hU₁,subset_rfl⟩
  have hEv₀:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),g t∈O₀:=g0.eventually hN₀
  have hEv₁:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),g t∈O₁:=g1.eventually hN₁
  have hB₀:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 (1/3):=Ioo_mem_nhdsGT (by norm_num)
  have hB₁:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ioo (2/3) 1:=Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t₀,ht₀,h₀⟩:=(hB₀.and hEv₀).exists
  obtain ⟨t₁,ht₁,h₁⟩:=(hB₁.and hEv₁).exists
  let y₀:=h*t₀
  let y₁:=h*t₁
  have hy₀:0<y₀:=mul_pos hh ht₀.1
  have hy₁:y₁<h:=by dsimp [y₁];nlinarith [mul_pos hh (sub_pos.mpr ht₁.2)]
  have hy:y₀<y₁:=mul_lt_mul_of_pos_left (by linarith [ht₀.2,ht₁.1]:t₀<t₁) hh
  have hS(y:ℝ)(hy':y∈Icc y₀ y₁):p y∈S h:=by
    change 0<(p y).im∧(p y).im<h
    exact ⟨by simpa [p,add_im,mul_im] using hy₀.trans_le hy'.1,
      by simpa [p,add_im,mul_im] using hy'.2.trans_lt hy₁⟩
  let u:ℂ→ℝ:=fun w=>v (F (C.P w))
  let f:ℝ→ℝ:=u∘p
  let G:ℝ→ℝ:=fun y=>‖W v (F (C.P (p y)))‖*‖deriv F (C.P (p y))‖*‖deriv C.P (p y)‖
  have hpC:ContinuousOn p (Icc y₀ y₁):=by dsimp [p];fun_prop
  have hpP:ContinuousOn (C.P∘p) (Icc y₀ y₁):=hPc.comp hpC hS
  have hpPM:MapsTo (C.P∘p) (Icc y₀ y₁) U:=hPM.comp hS
  have hQpC:ContinuousOn ((F∘C.P)∘p) (Icc y₀ y₁):=hQ.continuousOn.comp hpC hS
  have hfC:ContinuousOn f (Icc y₀ y₁):=hv.continuous.comp_continuousOn hQpC
  have hGC:ContinuousOn G (Icc y₀ y₁):=
    ((hWc.comp_continuousOn hQpC).norm.mul
      ((hFd.analyticOnNhd hU.isOpen).deriv.continuousOn.comp hpP hpPM).norm).mul
      ((hP.analyticOnNhd (isOpen_S h)).deriv.continuousOn.comp hpC hS).norm
  have hInt:IntervalIntegrable G volume y₀ y₁:=by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hy.le]
  have hDer(y:ℝ)(hy':y∈Ioo y₀ y₁):DifferentiableAt ℝ f y∧‖deriv f y‖≤G y:=by
    have hyc:y∈Icc y₀ y₁:=Ioo_subset_Icc_self hy'
    have hpS:=hS y hyc
    have hpU:=hPM hpS
    have hPd:HasDerivAt C.P (deriv C.P (p y)) (p y):=
      (hP.differentiableAt ((isOpen_S h).mem_nhds hpS)).hasDerivAt
    have hFD:HasDerivAt F (deriv F (C.P (p y))) (C.P (p y)):=
      (hFd.differentiableAt (hU.isOpen.mem_nhds hpU)).hasDerivAt
    have hVd:=hv.differentiable (by simp) (F (C.P (p y)))
    have hQd:HasDerivAt (F∘C.P) (deriv F (C.P (p y))*deriv C.P (p y)) (p y):=
      hFD.comp (p y) hPd
    have hUd:DifferentiableAt ℝ u (p y):=hVd.comp (p y) (hQd.differentiableAt.restrictScalars ℝ)
    have hpd:HasDerivAt p I y:=by
      simpa [p] using (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x:ℂ))
    have hfd:HasDerivAt f (fderiv ℝ u (p y) I) y:=hUd.hasFDerivAt.comp_hasDerivAt y hpd
    refine ⟨hfd.differentiableAt,?_⟩
    rw [hfd.deriv]
    have H:‖fderiv ℝ u (p y) I‖≤‖W u (p y)‖:=by
      simpa [W,Real.norm_eq_abs] using Complex.abs_im_le_norm (W u (p y))
    refine H.trans_eq ?_
    rw [show u=fun w=>v ((F∘C.P) w) from rfl,W_comp hQd hVd,norm_mul,norm_mul]
    dsimp [G]
    ring
  have hCharge:‖f y₁-f y₀‖≤∫ y in y₀..y₁,G y:=
    norm_sub_le_integral_of_norm_deriv_le_of_le hy.le hfC
      (fun y hy'=>(hDer y hy').1.differentiableWithinAt)
      (ae_of_all _ fun y hy'=>(hDer y hy').2) hInt
  have hF₀:f y₀=1:=hv₀ (g t₀) h₀
  have hF₁:f y₁=0:=hv₁ (g t₁) h₁
  rw [hF₀,hF₁,zero_sub,norm_neg,norm_one,intervalIntegral.integral_of_le hy.le] at hCharge
  have hCharge' :1≤∫⁻y in Ioc y₀ y₁,ENNReal.ofReal (G y):=by
    have H:=ENNReal.ofReal_le_ofReal hCharge
    rwa [ENNReal.ofReal_one,ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1 hInt)
      (ae_of_all _ fun y=>by dsimp [G];positivity)] at H
  have hEq:(∫⁻y in Ioc y₀ y₁,ENNReal.ofReal (G y))=
      ∫⁻y in Ioc y₀ y₁,ρ (C.P (p y))*‖deriv C.P (p y)‖ₑ:=by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro y hy'
    change ENNReal.ofReal (G y)=ρ (C.P (p y))*‖deriv C.P (p y)‖ₑ
    have hpU:=hPM (hS y (Ioc_subset_Icc_self hy'))
    rw [show ρ (C.P (p y))=ENNReal.ofReal (‖W v (F (C.P (p y)))‖*‖deriv F (C.P (p y))‖) by simp [ρ,pulledCutDensity,hpU]]
    dsimp [G]
    rw [ENNReal.ofReal_mul (by positivity),ofReal_norm]
  rw [hEq] at hCharge'
  exact hCharge'.trans (lintegral_mono_set (fun y hy'=>⟨hy₀.trans hy'.1,hy'.2.trans_lt hy₁⟩))

end GeneralMultibrot.ActualCutoffColumnEnergy
