/- Actual Euclidean supported metric in a holomorphic embedded
rectangle, transported back to the physical plane. Every competing
smooth physical path has metric length at least the transverse measure
of the actual selected vertical leaves it intersects. The area is
exactly the selected flat transverse mass (unit-height chart).
No globally defined inverse of a noninjective chart is assumed. -/
module
public import GeneralMultibrot.ActualMeasuredVerticalWidth
public import GeneralMultibrot.TransverseOverlap

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal Real
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.CanonicalIdeal (det_smulRight)
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.TransverseOverlap (transverse_image_le_arclength)
namespace GeneralMultibrot.ActualTransverseChartMetric
set_option maxHeartbeats 9000000

/-- True transverse hit set of a smooth physical path on the embedded
open vertical leaves, at actual physical intersection points. -/
def transverseHits {a:ℝ} (Q:ℂ→ℂ) (E:Set ℝ) (g:ℝ→ℂ):Set ℝ:=
  {x∈E|∃t∈Ipar,∃z∈Bx a,z.re=x∧Q z=g t}

/-- Area of the literal selected vertical flat support. -/
theorem flat_selected_support_area {a:ℝ} (E:Set ℝ) (hE:E⊆Ioo 0 a) (hEm:MeasurableSet E):
    volume (Bx a∩Complex.re ⁻¹' E)=volume E:=by
  let ρ:ℂ→ℝ≥0∞:=fun z=>E.indicator (fun _=>1) z.re
  have hρ:Measurable ρ:=(measurable_one.indicator hEm).comp continuous_re.measurable
  have he: (∫⁻ z in Bx a,ρ z)=volume (Bx a∩Complex.re ⁻¹' E):=by
    have hEq:ρ=(Complex.re ⁻¹' E).indicator (fun _=>1):=by
      funext z;by_cases hz:z.re∈E <;> simp [ρ,hz]
    rw [hEq,lintegral_indicator (hEm.preimage continuous_re.measurable),lintegral_const,Measure.restrict_apply_univ,
      Measure.restrict_apply (hEm.preimage continuous_re.measurable),one_mul,inter_comm]
  rw [←he,←box_int hρ]
  have hLine(x:ℝ):(∫⁻ t in Ipar,ρ ((x:ℂ)+(t:ℂ)*I))=E.indicator (fun _=>1) x:=by
    have he:(fun t:ℝ=>ρ ((x:ℂ)+(t:ℂ)*I))=fun _=>E.indicator (fun _=>1) x:=by funext t;simp [ρ]
    rw [he,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num
  simp_rw [hLine]
  rw [lintegral_indicator hEm,Measure.restrict_restrict hEm,inter_eq_left.mpr hE,lintegral_const,Measure.restrict_apply_univ,one_mul]

/-- Genuine physical metric with exact area and true transverse hit
lower bound, for every competing physical smooth path. -/
theorem actual_transverse_chart_metric {a:ℝ} {Q:ℂ→ℂ}
    (Qd:DifferentiableOn ℂ Q (Bx a)) (Qi:InjOn Q (Bx a))
    (E:Set ℝ) (hE:E⊆Ioo 0 a) (hEm:MeasurableSet E):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻z:ℂ,(ρ z)^2)=volume E∧
      ∀g:ℝ→ℂ,∀gd:DifferentiableOn ℝ g Ipar,
        volume (transverseHits (a:=a) Q E g)≤length (smoothCurve g gd.continuousOn) ρ:=by
  classical
  let U:=Bx a
  have hU:IsOpen U:=isOpen_Bx a
  let D:=Q '' U
  have hD:IsOpen D:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hU Qd Qi
  let ψ:=invFunOn Q U
  obtain ⟨hInv,ψd⟩:=inv_holo hU Qd Qi
  have hψL(z:ℂ)(hz:z∈U):ψ (Q z)=z:=Qi.leftInvOn_invFunOn hz
  let ψ0:=D.piecewise ψ (fun _=>0)
  have hψ0:Measurable ψ0:=ψd.continuousOn.measurable_piecewise continuous_const.continuousOn hD.measurableSet
  let K:=D∩(fun z=>(ψ z).re) ⁻¹' E
  have hK:MeasurableSet K:=by
    have he:K=D∩(fun z=>(ψ0 z).re) ⁻¹' E:=by
      ext z;constructor <;> rintro ⟨hz,ht⟩
      · exact ⟨hz,by simpa [ψ0,piecewise_eq_of_mem _ _ _ hz] using ht⟩
      · exact ⟨hz,by simpa [ψ0,piecewise_eq_of_mem _ _ _ hz] using ht⟩
    rw [he]
    exact hD.measurableSet.inter (hEm.preimage (continuous_re.measurable.comp hψ0))
  let ρ:=K.indicator (fun z=>‖deriv ψ z‖ₑ)
  have hρ:Measurable ρ:=(measurable_deriv ψ).eNorm.indicator hK
  have hKi:InjOn ψ K:=fun z hz w hw hEq=>by
    calc
      z=Q (ψ z):=(hInv z hz.1).2.symm
      _=Q (ψ w):=congrArg Q hEq
      _=w:=(hInv w hw.1).2
  have hJac:∀z∈K,HasFDerivWithinAt ψ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ z)).restrictScalars ℝ) K z:=fun z hz=>
    (((ψd.differentiableAt (hD.mem_nhds hz.1)).hasDerivAt).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hImg:ψ '' K=U∩Complex.re ⁻¹' E:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact ⟨(hInv w hw.1).1,hw.2⟩
    · rintro ⟨hz,hE⟩
      refine ⟨Q z,⟨mem_image_of_mem _ hz,?_⟩,hψL z hz⟩
      change (ψ (Q z)).re∈E;rw [hψL z hz];exact hE
  have hArea:∫⁻z:ℂ,(ρ z)^2=volume E:=by
    have hEq:(fun z=>(ρ z)^2)=K.indicator (fun z=>‖deriv ψ z‖ₑ^2):=by
      funext z;by_cases hz:z∈K <;> simp [ρ,hz]
    rw [hEq,lintegral_indicator hK,←flat_selected_support_area E hE hEm,←show ψ '' K=Bx a∩Complex.re ⁻¹' E from hImg]
    have hChange: (∫⁻w in ψ '' K,(1:ℝ≥0∞))=∫⁻z in K,ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ z)).restrictScalars ℝ).det| * 1:=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK hJac hKi (fun _=>1)
    rw [lintegral_const,Measure.restrict_apply_univ,one_mul] at hChange
    rw [hChange]
    apply setLIntegral_congr_fun hK
    intro z hz
    change ‖deriv ψ z‖ₑ^2=ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ z)).restrictScalars ℝ).det| * 1
    rw [det_smulRight,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,mul_one]
  refine ⟨ρ,hρ,hArea,?_⟩
  intro g gd
  let T:=Ipar∩g ⁻¹' K
  have hT:MeasurableSet T:=by
    let g0:ℝ→ℂ:=Ipar.piecewise g (fun _=>0)
    have hg0:Measurable g0:=gd.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
    have he:T=Ipar∩g0 ⁻¹' K:=by
      ext t;constructor <;> rintro ⟨ht,hk⟩ <;> exact ⟨ht,by simpa [g0,piecewise_eq_of_mem _ _ _ ht] using hk⟩
    rw [he];exact measurableSet_Ioo.inter (hK.preimage hg0)
  have hHit:transverseHits (a:=a) Q E g⊆(fun t=>(ψ (g t)).re) '' T:=by
    rintro x ⟨hx,t,ht,z,hz,hze,hq⟩
    refine ⟨t,⟨ht,?_⟩,?_⟩
    · refine ⟨⟨z,hz,hq⟩,?_⟩
      change (ψ (g t)).re∈E
      rw [←hq,hψL z hz,hze];exact hx
    · change (ψ (g t)).re=x
      rw [←hq,hψL z hz,hze]
  have hDer(t:ℝ)(ht:t∈T):HasDerivAt (ψ∘g) (deriv g t*deriv ψ (g t)) t:=
    ((ψd.differentiableAt (hD.mem_nhds ht.2.1)).hasDerivAt.scomp t (gd.differentiableAt (isOpen_Ioo.mem_nhds ht.1)).hasDerivAt)
  have hLen:volume ((fun t=>(ψ (g t)).re) '' T)≤∫⁻t in T,ENNReal.ofReal ‖deriv g t*deriv ψ (g t)‖:=
    transverse_image_le_arclength hT hDer
  have hPath:Measurable (fun t:Ipar=>g t):=(continuousOn_iff_continuous_restrict.1 gd.continuousOn).measurable
  have hMd:Measurable (fun t:Ipar=>‖deriv g t‖ₑ):=(measurable_deriv g).eNorm.comp measurable_subtype_coe
  have hLenEq:length (smoothCurve g gd.continuousOn) ρ=∫⁻t in T,ENNReal.ofReal ‖deriv g t*deriv ψ (g t)‖:=by
    change (∫⁻t:Ipar,ρ (g t) ∂((volume.comap (Subtype.val:Ipar→ℝ)).withDensity fun t=>‖deriv g t‖ₑ))=_
    have hM:Measurable (fun t:Ipar=>ρ (g t)):=hρ.comp hPath
    rw [lintegral_withDensity_eq_lintegral_mul _ hMd hM]
    change (∫⁻t:Ipar,‖deriv g t‖ₑ*ρ (g t) ∂volume.comap Subtype.val)=_
    rw [lintegral_subtype_comap measurableSet_Ioo (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t))]
    have he:EqOn (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t)) (T.indicator (fun t:ℝ=>ENNReal.ofReal ‖deriv g t*deriv ψ (g t)‖)) Ipar:=by
      intro t ht
      by_cases hg:g t∈K
      · have hT':t∈T:=⟨ht,hg⟩
        simp only [ρ,indicator_of_mem hg,indicator_of_mem hT',ofReal_norm,enorm_mul]
      · have hT':t∉T:=fun hn=>hg hn.2
        simp [ρ,indicator_of_notMem hg,indicator_of_notMem hT']
    rw [setLIntegral_congr_fun measurableSet_Ioo he,lintegral_indicator hT,Measure.restrict_restrict hT,inter_eq_left.mpr inter_subset_left]
  exact (measure_mono hHit).trans (hLen.trans_eq hLenEq.symm)

end GeneralMultibrot.ActualTransverseChartMetric
