/- Actual regular-band Fubini and Cauchy-Schwarz. Every physical
lifted sheet is counted once on its fundamental rectangle, so the
integrated lengths of the real physical horizontal separators
are bounded by the genuine hyperbolic area times the degree.
No abstract coarea formula is needed. -/
module
public import GeneralMultibrot.ActualFiniteStripBandLifts
public import GeneralMultibrot.FoliatedRectangleFlow

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualStripBandLengthArea
open GeneralMultibrot.ActualFiniteStripBandLifts
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.FoliatedRectangleFlow (sq_lintegral_mul_le)
set_option maxHeartbeats 3500000

theorem fundamentalBand_volume (a b:ℝ):volume (fundamentalBand a b)=ENNReal.ofReal (b-a):=by
  have h1:fundamentalBand a b=Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo a b):=by ext z;rfl
  rw [h1,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ioo]
  norm_num

/-- Exact Fubini integration on the physical fundamental rectangle,
also for arbitrary nonnegative measurable weights. -/
theorem fundamentalBand_fubini (a b:ℝ){h:ℂ→ℝ≥0∞}(hh:Measurable h):
    (∫⁻ y in Ioo a b,∫⁻ x in Ico (0:ℝ) 1,h ((x:ℂ)+(y:ℂ)*I))=
      ∫⁻ z in fundamentalBand a b,h z:=by
  have e:Measurable (fun z:ℝ × ℝ=>h ((z.1:ℂ)+(z.2:ℂ)*I)):=hh.comp (by fun_prop)
  have h1:fundamentalBand a b=Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo a b):=by ext z;rfl
  have h2:=Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
    (measurableSet_Ico.prod measurableSet_Ioo) (s:=Ico 0 1 ×ˢ Ioo a b) e
  rw [←h1] at h2
  have h3:∀z:ℂ,h ((Complex.measurableEquivRealProd z).1+
      (Complex.measurableEquivRealProd z).2*I)=h z:=fun z=>congrArg h (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2,Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod_symm _ e.aemeasurable]

/-- The actual analytic horizontal path area/length inequality on a
finite family of genuinely disjoint holomorphic sheet lifts. -/
theorem actual_strip_band_area_lower {a b:ℝ}(hab:a<b){e:ℕ}
    {φ:Fin e→ℂ→ℂ}(hdφ:∀i,DifferentiableOn ℂ (φ i) (extendedBand a b))
    (hi:∀i,InjOn (φ i) (fundamentalBand a b))
    (hDis:Pairwise (fun i j=>Disjoint (φ i '' fundamentalBand a b) (φ j '' fundamentalBand a b)))
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ){L:ℝ≥0∞}
    (hL:∀y∈Ioo a b,L≤∑i:Fin e,∫⁻x in Ico (0:ℝ) 1,
      ρ (φ i ((x:ℂ)+(y:ℂ)*I))*‖deriv (φ i) ((x:ℂ)+(y:ℂ)*I)‖ₑ):
    (L*ENNReal.ofReal (b-a))^2≤
      ((e:ℝ≥0∞)*ENNReal.ofReal (b-a))*
      (∫⁻ z in ⋃i,φ i '' fundamentalBand a b,(ρ z)^2):=by
  classical
  let S:=fundamentalBand a b
  let R:=extendedBand a b
  let Ψ:Fin e × ℂ→ℂ:=fun p=>R.piecewise (φ p.1) (fun _=>0) p.2
  have hΨ:Measurable Ψ:=measurable_from_prod_countable_right fun i=>
    (hdφ i).continuousOn.measurable_piecewise continuousOn_const (extendedBand_open a b).measurableSet
  let G:Fin e × ℂ→ℝ≥0∞:=fun p=>ρ (Ψ p)*‖deriv (φ p.1) p.2‖ₑ
  have hD:Measurable (fun p:Fin e × ℂ=>deriv (φ p.1) p.2):=
    measurable_from_prod_countable_right fun i=>measurable_deriv (φ i)
  have hG:Measurable G:=(hρ.comp hΨ).mul hD.enorm
  have hGi(i:Fin e):Measurable (fun z:ℂ=>G (i,z)):=hG.comp (measurable_const.prodMk measurable_id)
  have hEq(i:Fin e)(w:ℂ)(hw:w∈S):G (i,w)=ρ (φ i w)*‖deriv (φ i) w‖ₑ:=by
    have hR:w∈R:=fundamentalBand_sub a b hw
    simp [G,Ψ,hR]
  let ν:Measure (Fin e × ℂ):=(Measure.count:Measure (Fin e)).prod (volume.restrict S)
  have hν:ν univ=(e:ℝ≥0∞)*ENNReal.ofReal (b-a):=by
    dsimp [ν]
    rw [←Set.univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,fundamentalBand_volume]
    simp
  have hInt:(∫⁻ p,G p ∂ν)=∑i:Fin e,∫⁻ z in S,G (i,z):=by
    dsimp [ν]
    rw [lintegral_prod _ hG.aemeasurable,lintegral_count,tsum_fintype]
  have hInt2:(∫⁻ p,(G p)^2 ∂ν)=∑i:Fin e,∫⁻ z in S,(G (i,z))^2:=by
    dsimp [ν]
    rw [lintegral_prod _ (hG.pow_const 2).aemeasurable,lintegral_count,tsum_fintype]
  have hLength:L*ENNReal.ofReal (b-a)≤∫⁻p,G p ∂ν:=by
    have hPt(y:ℝ)(hy:y∈Ioo a b):L≤∑i:Fin e,∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I):=by
      refine (hL y hy).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i hi
      apply setLIntegral_congr_fun measurableSet_Ico
      intro x hx
      have hzMem:((x:ℂ)+(y:ℂ)*I)∈S:=by
        change ((x:ℂ)+(y:ℂ)*I).re∈Ico (0:ℝ) 1 ∧ ((x:ℂ)+(y:ℂ)*I).im∈Ioo a b
        exact ⟨by simpa [add_re,mul_re] using hx,by simpa [add_im,mul_im] using hy⟩
      exact (hEq i _ hzMem).symm
    have H:=setLIntegral_mono' (μ:=volume) measurableSet_Ioo hPt
    rw [setLIntegral_const,Real.volume_Ioo] at H
    have hMeas(i:Fin e):Measurable (fun y:ℝ=>∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I)):=by
      have hm:Measurable (fun p:ℝ × ℝ=>G (i,(p.2:ℂ)+(p.1:ℂ)*I)):=(hGi i).comp (by fun_prop)
      exact hm.lintegral_prod_right'
    have hSwap:(∫⁻ y in Ioo a b,∑i:Fin e,∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I))=
        ∑i:Fin e,∫⁻ y in Ioo a b,∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I):=
      lintegral_finsetSum (μ:=volume.restrict (Ioo a b))
        (f:=fun i:Fin e=>fun y:ℝ=>∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I))
        Finset.univ (fun i _=>hMeas i)
    rw [hInt]
    calc
      _≤∫⁻ y in Ioo a b,∑i:Fin e,∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I):=H
      _=∑i:Fin e,∫⁻ y in Ioo a b,∫⁻x in Ico (0:ℝ) 1,G (i,(x:ℂ)+(y:ℂ)*I):=hSwap
      _=∑i:Fin e,∫⁻z in S,G (i,z):=
        Finset.sum_congr rfl (fun i _=>fundamentalBand_fubini a b (hGi i))
  have hArea:(∫⁻ p,(G p)^2 ∂ν)=∫⁻ z in ⋃i,φ i '' S,(ρ z)^2:=by
    rw [hInt2,lintegral_iUnion
      (fun i=>measurableSet_image_holo (fundamentalBand_meas a b)
        (fun z hz=>(hdφ i).differentiableAt ((extendedBand_open a b).mem_nhds (fundamentalBand_sub a b hz))) (hi i))
      hDis,tsum_fintype]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [lintegral_image_holo (fundamentalBand_meas a b)
      (fun z hz=>(hdφ i).differentiableAt ((extendedBand_open a b).mem_nhds (fundamentalBand_sub a b hz))) (hi i)]
    apply setLIntegral_congr_fun (fundamentalBand_meas a b)
    intro z hz
    change G (i,z)^2=ENNReal.ofReal (‖deriv (φ i) z‖^2)*(ρ (φ i z))^2
    rw [hEq i z hz,mul_pow,mul_comm,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
  have hCS:=sq_lintegral_mul_le ν (measurable_const (a:=(1:ℝ≥0∞))) hG
  simp only [one_mul,one_pow,lintegral_const] at hCS
  rw [hν,hArea] at hCS
  exact (pow_le_pow_left' hLength 2).trans hCS

end GeneralMultibrot.ActualStripBandLengthArea
