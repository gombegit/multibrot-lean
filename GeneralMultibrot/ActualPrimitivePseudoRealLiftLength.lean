/- Actual smooth real inverse path length calibration for the
corrected-map measured source, with no exceptional curve premise.
Reconstructed after executor loss; fresh kernel check required. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
public import GeneralMultibrot.ActualPrimitiveAlignedMetricChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualPrimitiveAlignedClassMetric
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
namespace GeneralMultibrot.ActualPrimitivePseudoRealLiftLength
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem actual_real_path_lift_hasDerivAt {g:ℂ→ℂ}{w f:ℝ→ℂ}
    {u:ℝ}{v:ℂ}{A:ℂ≃L[ℝ]ℂ}
    (hG:HasStrictFDerivAt g (A:ℂ→L[ℝ]ℂ) (w u))
    (hw:ContinuousAt w u)(he:∀ᶠ s in 𝓝 u,g (w s)=f s)(hf:HasDerivAt f v u):
    HasDerivAt w (A.symm v) u:=by
  have hInv:=hG.to_localInverse
  have hAt:g (w u)=f u:=he.self_of_nhds
  rw[hAt] at hInv
  have hD:=hInv.hasFDerivAt.comp_hasDerivAt u hf
  apply hD.congr_of_eventuallyEq
  filter_upwards [he,hw.eventually hG.eventually_left_inverse] with s hs ht
  change w s=HasStrictFDerivAt.localInverse g A (w u) hG (f s)
  rw[←hs]
  exact ht.symm

theorem actual_real_lift_length {U:Set ℂ}(hU:IsOpen U){G Ψ:ℂ→ℂ}
    (hG:ContDiffOn ℝ 1 G U)(hΨ:DifferentiableOn ℂ Ψ U)
    {Λ:ℝ}(hΛ:0<Λ)
    (hGrad:∀z∈U,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
    {a b s:ℝ}(hab:a≤b)(hs:0≤s){w f v:ℝ→ℂ}
    (hw:ContinuousOn w (Icc a b))(hwU:∀u∈Icc a b,w u∈U)
    (he:∀u∈Icc a b,G (w u)=f u)(hf:∀u∈Ioo a b,HasDerivAt f (v u) u)
    {ρ:ℂ→ℝ≥0∞}
    (hρ:∀z∈U,ENNReal.ofReal (s*‖deriv Ψ z‖)≤ρ (G z)*realScale Λ G z):
    ENNReal.ofReal (s*|(Ψ (w b)).im-(Ψ (w a)).im|)
      ≤∫⁻u in Ioo a b,ρ (f u)*ENNReal.ofReal ‖v u‖:=by
  classical
  choose A hA hQR using hGrad
  let E:ℝ→ℂ≃L[ℝ]ℂ:=fun u=>if hu:u∈Ioo a b then A (w u) (hwU u (Ioo_subset_Icc_self hu)) else ContinuousLinearEquiv.refl ℝ ℂ
  have hE(u:ℝ)(hu:u∈Ioo a b):
      HasFDerivAt G (E u:ℂ→L[ℝ]ℂ) (w u)∧QR Λ (E u:ℂ→L[ℝ]ℂ):=by
    have he:E u=A (w u) (hwU u (Ioo_subset_Icc_self hu)):=dif_pos hu
    rw[he]
    exact ⟨hA (w u) (hwU u (Ioo_subset_Icc_self hu)),hQR (w u) (hwU u (Ioo_subset_Icc_self hu))⟩
  let x:ℝ→ℝ:=fun u=>s*(Ψ (w u)).im
  let x':ℝ→ℝ:=fun u=>s*(deriv Ψ (w u)*((E u).symm (v u))).im
  have hXc:ContinuousOn x (Icc a b):=
    continuousOn_const.mul (continuous_im.comp_continuousOn (hΨ.continuousOn.comp hw hwU))
  have hXd(u:ℝ)(hu:u∈Ioo a b):HasDerivAt x (x' u) u:=by
    have hI:Icc a b∈𝓝 u:=Icc_mem_nhds hu.1 hu.2
    have hU':U∈𝓝 (w u):=hU.mem_nhds (hwU u (Ioo_subset_Icc_self hu))
    have hA':HasStrictFDerivAt G (E u:ℂ→L[ℝ]ℂ) (w u):=
      (hG.contDiffAt hU').hasStrictFDerivAt (hE u hu).1 (by norm_num)
    have hL:=actual_real_path_lift_hasDerivAt hA' (hw.continuousAt hI)
      (Filter.eventually_of_mem hI he) (hf u hu)
    have hP:=((hΨ.differentiableAt hU').hasDerivAt.comp u hL)
    exact (imCLM.hasFDerivAt.comp_hasDerivAt u hP).const_mul s
  have hBound(u:ℝ)(hu:u∈Ioo a b):
      ENNReal.ofReal |x' u|≤ρ (f u)*ENNReal.ofReal ‖v u‖:=by
    have hu' := Ioo_subset_Icc_self hu
    have hz:=hwU u hu'
    have hNorm:|x' u|≤(s*‖deriv Ψ (w u)‖)*(‖((E u).symm:ℂ→L[ℝ]ℂ)‖*‖v u‖):=by
      dsimp[x']
      rw[abs_mul,abs_of_nonneg hs,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hs
      exact (abs_im_le_norm _).trans (by
        rw[norm_mul]
        exact mul_le_mul_of_nonneg_left (((E u).symm:ℂ→L[ℝ]ℂ).le_opNorm _) (norm_nonneg _))
    have hScale:realScale Λ G (w u)*ENNReal.ofReal ‖((E u).symm:ℂ→L[ℝ]ℂ)‖≤1:=by
      rw[realScale,(hE u hu).1.fderiv,←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (actual_inverse_QR_scale hΛ (E u) (hE u hu).2)
    calc
      _≤ENNReal.ofReal (s*‖deriv Ψ (w u)‖)*(ENNReal.ofReal ‖((E u).symm:ℂ→L[ℝ]ℂ)‖*ENNReal.ofReal ‖v u‖):=by
        rw[←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (mul_nonneg hs (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hNorm
      _≤(ρ (G (w u))*realScale Λ G (w u))*
          (ENNReal.ofReal ‖((E u).symm:ℂ→L[ℝ]ℂ)‖*ENNReal.ofReal ‖v u‖):=by
        gcongr
        exact hρ _ hz
      _=ρ (f u)*(realScale Λ G (w u)*ENNReal.ofReal ‖((E u).symm:ℂ→L[ℝ]ℂ)‖)*ENNReal.ofReal ‖v u‖:=by rw[←he u hu'];ac_rfl
      _≤_:=by
        calc
          _≤ρ (f u)*1*ENNReal.ofReal ‖v u‖:=by gcongr
          _=_:=by rw[mul_one]
  have heX:s*|(Ψ (w b)).im-(Ψ (w a)).im|=|x b-x a|:=by dsimp[x];rw[←mul_sub,abs_mul,abs_of_nonneg hs]
  rw[heX]
  rcases le_total 0 (x b-x a) with hn|hn
  · rw[abs_of_nonneg hn]
    exact sub_le_lintegral hab Set.countable_empty hXc
      (fun u hu=>hXd u hu.1) (fun u hu=>hBound u hu.1)
  · rw[abs_of_nonpos hn,neg_sub]
    have h:=sub_le_lintegral (g:=fun u=>ρ (f u)*ENNReal.ofReal ‖v u‖) hab Set.countable_empty hXc.neg
       (fun u hu=>(hXd u hu.1).neg) (fun u hu=>by rw[abs_neg];exact hBound u hu.1)
    simpa[sub_eq_add_neg,add_comm] using h

end GeneralMultibrot.ActualPrimitivePseudoRealLiftLength
