/-
Actual analytic equality of the width of the full smooth crossing
family of a genuine one-hole annulus and reciprocal canonical height.
The lower bound integrates real embedded vertical leaves, while the
upper bound pushes an explicit flat annular metric via a holomorphic
immersion. No abstract extremal-length identity is postulated.
-/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.CanonicalPeripheralFarWidth
public import GeneralMultibrot.FoliatedRectangleFlow

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal Real
open GeneralMultibrot GeneralMultibrot.AnnularTurnLift GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.RectangularTrimming (smoothCurve flatMetric coordinate_image_length)
open GeneralMultibrot.CanonicalIdeal (peripheralDensity peripheralDensity_meas peripheral_flat_length
  peripheral_metric_area peripheral_descended_immersion smoothCurve_eqOn ev_lo ev_hi round_annulus_open det_smulRight)
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurveIn smooth_projection_scale actual_holomorphic_local_inj)
open GeneralMultibrot.PhysicalHolomorphicWidth (actual_holomorphic_overflow_width scale)
open GeneralMultibrot.HolomorphicImmersionArea (physicalArea)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx box_int sq_lintegral_unit_le)
open GeneralMultibrot.CanonicalQuadCore (bx_pt)
namespace GeneralMultibrot.ActualAnnularCrossWidth
set_option maxHeartbeats 7000000
abbrev Ipar:=Ioo (0:ℝ) 1

def LiftedCross {h:ℝ} {Y:Set ℂ} {P:ℂ→ℂ} (A:AnnularStripCover h Y P)
    (γ:Curve Ipar ℂ):Prop:=
  ∃ (f:ℝ→ℂ)(fd:DifferentiableOn ℝ f Ipar)(fm:MapsTo f Ipar (verticalStrip h)),
    γ=smoothCurve (P∘f) (A.holo.continuousOn.comp fd.continuousOn fm)∧
    Tendsto (fun t=>(f t).re) (𝓝[>] 0) (𝓝 0)∧
    Tendsto (fun t=>(f t).re) (𝓝[<] 1) (𝓝 h)

theorem strip_cross_len {h:ℝ} {f:ℝ→ℂ} (fd:DifferentiableOn ℝ f Ipar)
    (h0:Tendsto (fun t=>(f t).re) (𝓝[>] 0) (𝓝 0))
    (h1:Tendsto (fun t=>(f t).re) (𝓝[<] 1) (𝓝 h)) (hh:0<h):
    ENNReal.ofReal h≤length (smoothCurve f fd.continuousOn) (fun _=>1):=by
  have hc:Ioo 0 h⊆(reCLM∘f) '' (Ipar∩f ⁻¹' (univ:Set ℂ)):=by
    intro x hx
    obtain ⟨p,hp,hp'⟩:=(ev_lo h0).1 x hx.1
    obtain ⟨q,hq,hq'⟩:=(ev_hi h1).2 x hx.2
    obtain ⟨s,hs,he⟩:=isPreconnected_Ioo.intermediate_value hp hq
      (continuous_re.comp_continuousOn fd.continuousOn) ⟨hp'.le,hq'.le⟩
    exact ⟨s,⟨hs,mem_univ _⟩,he⟩
  have hL:volume (Ioo (0:ℝ) h)≤length (smoothCurve f fd.continuousOn) (flatMetric univ):=
    (measure_mono hc).trans (coordinate_image_length fd MeasurableSet.univ reCLM abs_re_le_norm)
  simpa only [Real.volume_Ioo,sub_zero,flatMetric,indicator_univ,Pi.one_def] using hL

/-- Arbitrary physical smooth paths with genuine annular crossing lifts.
The metric is the pulled-back normalized flat radial metric of height h. -/
theorem actual_annular_cross_width_upper {h:ℝ} {Y:Set ℂ} {P:ℂ→ℂ} (A:AnnularStripCover h Y P)
    (Γ:Set (Curve Ipar ℂ)) (hΓ:∀γ∈Γ,LiftedCross A γ):
    width volume Γ≤(ENNReal.ofReal h)⁻¹:=by
  obtain ⟨Q,Qd,Qm,Qne,Qp⟩:=peripheral_descended_immersion A
  let U:=roundAnnulus h
  have hU:IsOpen U:=round_annulus_open h
  have:PolishSpace U:=hU.polishSpace
  let p:U→ℂ:=fun z=>Q z
  have hp:Continuous p:=continuousOn_iff_continuous_restrict.1 Qd.continuousOn
  have hl:=actual_holomorphic_local_inj hU Qd Qne
  have Econt:Continuous annularExp:=by unfold annularExp;fun_prop
  let Γ':Set (Curve Ipar U):={β|∃ (f:ℝ→ℂ)(fd:DifferentiableOn ℝ f Ipar)(fm:MapsTo f Ipar (verticalStrip h)),
    β=smoothCurveIn (annularExp∘f) (Econt.comp_continuousOn fd.continuousOn) (fun t ht=>annularExp_maps (fm ht))∧
    Tendsto (fun t=>(f t).re) (𝓝[>] 0) (𝓝 0)∧Tendsto (fun t=>(f t).re) (𝓝[<] 1) (𝓝 h)}
  refine (actual_holomorphic_overflow_width hU Qd hp hl Γ Γ' ?_).trans ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hγ',h0,h1⟩:=hΓ γ hγ
    let g:=annularExp∘f
    have gd:DifferentiableOn ℝ g Ipar:=((show Differentiable ℂ annularExp from fun z=>(annularExp_deriv z).differentiableAt).differentiableOn.restrictScalars ℝ).comp fd (mapsTo_univ _ _)
    have gm:MapsTo g Ipar U:=fun t ht=>annularExp_maps (fm ht)
    refine ⟨smoothCurveIn g gd.continuousOn gm,⟨f,fd,fm,rfl,h0,h1⟩,?_⟩
    rw [smooth_projection_scale hU Qd hp gd gm,hγ']
    have he:EqOn (P∘f) (Q∘g) Ipar:=fun t ht=>(Qp _ (fm ht)).symm
    rw [smoothCurve_eqOn (hf:=Qd.continuousOn.comp gd.continuousOn gm) he]
    exact ⟨ContinuousMap.id _,by simp⟩
  let H:=ENNReal.ofReal h
  have hH0:H≠0:=by dsimp [H];exact ENNReal.ofReal_ne_zero_iff.2 A.pos
  have hHt:H≠∞:=ENNReal.ofReal_ne_top
  let ρ:U→ℝ≥0∞:=fun z=>H⁻¹*peripheralDensity z
  have hρ:Measurable ρ:=(peripheralDensity_meas.comp measurable_subtype_coe).const_mul _
  have ha:admissible Γ' ρ:=by
    refine ⟨hρ,?_⟩
    intro β hβ
    obtain ⟨f,fd,fm,rfl,h0,h1⟩:=hβ
    let β':=smoothCurve (annularExp∘f) (Econt.comp_continuousOn fd.continuousOn)
    change 1≤length β' (fun z=>H⁻¹*peripheralDensity z)
    have he:length β' (fun z=>H⁻¹*peripheralDensity z)=H⁻¹*length β' peripheralDensity:=by
      unfold length
      exact lintegral_const_mul _ (peripheralDensity_meas.comp β'.path.continuous.measurable)
    rw [he,peripheral_flat_length fd]
    calc
      1=H⁻¹*H:=(ENNReal.inv_mul_cancel hH0 hHt).symm
      _≤H⁻¹*length (smoothCurve f fd.continuousOn) (fun _=>1):=by gcongr;exact strip_cross_len fd h0 h1 A.pos
  refine (width_le_area (ν:=physicalArea U) ha).trans_eq ?_
  change (∫⁻ z : U,(H⁻¹*peripheralDensity z)^2 ∂volume.comap Subtype.val)=H⁻¹
  rw [lintegral_subtype_comap hU.measurableSet (fun z=>(H⁻¹*peripheralDensity z)^2)]
  simp only [mul_pow]
  rw [lintegral_const_mul _ (peripheralDensity_meas.pow_const 2),peripheral_metric_area A.pos]
  rw [pow_two,mul_assoc,ENNReal.inv_mul_cancel hH0 hHt,mul_one]

/-- Lower width of genuine embedded vertical foliation of a normalized
rectangle, in the physical holomorphic image. No external extremal
identity; exact Jacobian and Fubini on the actual straight leaves. -/
theorem actual_embedded_vertical_width_lower {a:ℝ} (ha:0<a) {Q:ℂ→ℂ}
    (Qd:DifferentiableOn ℂ Q (Bx a)) (Qi:InjOn Q (Bx a))
    (Γ:Set (Curve Ipar ℂ))
    (hLeaves:∀(x:ℝ)(hx:x∈Ioo 0 a),
      smoothCurve (fun t:ℝ=>Q ((x:ℂ)+(t:ℂ)*Complex.I))
        (Qd.continuousOn.comp (by fun_prop) (fun y hy=>bx_pt hx hy))∈Γ):
    ENNReal.ofReal a≤width volume Γ:=by
  classical
  unfold width
  refine le_iInf fun ρ=>?_
  let D:=Bx a
  have hD:IsOpen D:=isOpen_Bx _
  let Q0:=D.piecewise Q (fun _=>0)
  have hQ0:Measurable Q0:=Qd.continuousOn.measurable_piecewise continuous_const.continuousOn hD.measurableSet
  let σ:ℂ→ℝ≥0∞:=fun z=>ρ.1 (Q0 z)*‖deriv Q z‖ₑ
  have hσ:Measurable σ:=(ρ.2.1.comp hQ0).mul (measurable_deriv Q).eNorm
  have hLine(x:ℝ)(hx:x∈Ioo 0 a):1≤∫⁻ t in Ipar,σ ((x:ℂ)+(t:ℂ)*Complex.I):=by
    let g:ℝ→ℂ:=fun t=>Q ((x:ℂ)+(t:ℂ)*Complex.I)
    have gc:ContinuousOn g Ipar:=Qd.continuousOn.comp (by fun_prop) (fun y hy=>bx_pt hx hy)
    have hl:=ρ.2.2 (smoothCurve g gc) (hLeaves x hx)
    have hd(t:ℝ)(ht:t∈Ipar):deriv g t=Complex.I*deriv Q ((x:ℂ)+(t:ℂ)*Complex.I):=by
      have hx':HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) Complex.I t:=by
        convert (hasDerivAt_const t (x:ℂ)).add ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const Complex.I) using 1
        <;> first | rfl | simp [Pi.add_apply]
      exact ((Qd.differentiableAt (hD.mem_nhds (bx_pt hx ht))).hasDerivAt.scomp t hx').deriv
    have hMR:Measurable (fun t:Ipar=>ρ.1 (g t)):=ρ.2.1.comp (continuousOn_iff_continuous_restrict.1 gc).measurable
    have hMD:Measurable (fun t:Ipar=>‖deriv g t‖ₑ):=(measurable_deriv g).eNorm.comp measurable_subtype_coe
    change 1≤∫⁻ t:Ipar,ρ.1 (g t) ∂((volume.comap (Subtype.val:Ipar→ℝ)).withDensity (fun t=>‖deriv g t‖ₑ)) at hl
    rw [lintegral_withDensity_eq_lintegral_mul _ hMD hMR] at hl
    change 1≤∫⁻ t:Ipar,‖deriv g t‖ₑ*ρ.1 (g t) ∂volume.comap Subtype.val at hl
    rw [lintegral_subtype_comap measurableSet_Ioo (fun t:ℝ=>‖deriv g t‖ₑ*ρ.1 (g t))] at hl
    refine hl.trans_eq ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ‖deriv g t‖ₑ*ρ.1 (g t)=σ ((x:ℂ)+(t:ℂ)*Complex.I)
    rw [hd t ht,eNorm_mul,show ‖Complex.I‖ₑ=(1:ℝ≥0∞) by rw [←ofReal_norm,norm_I,ENNReal.ofReal_one],one_mul]
    dsimp [σ,Q0,g]
    rw [piecewise_eq_of_mem _ _ _ (bx_pt hx ht),mul_comm]
  have hLine2(x:ℝ)(hx:x∈Ioo 0 a):1≤∫⁻ t in Ipar,σ ((x:ℂ)+(t:ℂ)*Complex.I)^2:=by
    have hB:=sq_lintegral_unit_le (f:=fun t=>σ ((x:ℂ)+(t:ℂ)*Complex.I)) (hσ.comp (by fun_prop))
    exact (show 1≤(∫⁻ t in Ipar,σ ((x:ℂ)+(t:ℂ)*Complex.I))^2 from by simpa only [one_pow] using pow_le_pow_left' (hLine x hx) 2).trans hB
  have hMass:ENNReal.ofReal a≤∫⁻ z in D,(σ z)^2:=by
    rw [show D=Bx a from rfl,←box_int (hσ.pow_const 2)]
    have H: (∫⁻ x in Ioo 0 a,(1:ℝ≥0∞))≤_:=setLIntegral_mono' measurableSet_Ioo (fun x hx=>hLine2 x hx)
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,one_mul] at H
    exact H
  have hArea:(∫⁻ z in D,(σ z)^2)=∫⁻ w in Q '' D,(ρ.1 w)^2:=by
    have hd:∀z∈D,HasFDerivWithinAt Q ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Q z)).restrictScalars ℝ) D z:=
      fun z hz=>(((Qd.differentiableAt (hD.mem_nhds hz)).hasDerivAt).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD.measurableSet hd Qi]
    apply setLIntegral_congr_fun hD.measurableSet
    intro z hz
    change (σ z)^2=ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (deriv Q z)).restrictScalars ℝ).det| * (ρ.1 (Q z))^2
    rw [det_smulRight,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    dsimp [σ,Q0]
    rw [piecewise_eq_of_mem _ _ _ hz,mul_pow,mul_comm]
  exact hMass.trans (hArea.le.trans (lintegral_mono' Measure.restrict_le_self le_rfl))

end GeneralMultibrot.ActualAnnularCrossWidth
