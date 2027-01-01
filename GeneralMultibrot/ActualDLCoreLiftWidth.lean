/-
Private general-degree Multibrot. Actual measured core width and
its preservation as a lower bound under true holomorphic lifts.
This links the analytic DL wave bound with genuine local covering
and AL good-leaf lift families.
-/
module
public import GeneralMultibrot.ActualDLEmbeddedCore
public import GeneralMultibrot.ActualDLSmoothMetricPush

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLOrderedStrip GeneralMultibrot.ActualDLCoreGeometry
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLEmbeddedCore GeneralMultibrot.ActualDLSmoothMetricPush
noncomputable section
namespace GeneralMultibrot.ActualDLCoreLiftWidth
set_option maxHeartbeats 1600000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Actual projected smooth family width never exceeds the width
of its actual smooth lifted family (W3). No full-degree factor is
charged for holomorphic immersion lifts. -/
theorem actual_smooth_lift_width_lower {U:Set ℂ}(hU:IsOpen U)
    {P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P U)(Pn:∀z∈U,deriv P z≠0)
    (Γ Δ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      smoothCurve g gd.continuousOn∈Δ∧
      γ=smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)):
    width volume Γ≤width volume Δ:=by
  unfold width at ⊢
  refine le_iInf fun ρ=>?_
  refine actual_smooth_metric_overflow hU Pd Pn ρ.prop.1 Γ ?_
  intro γ hγ
  obtain ⟨g,gd,gm,hΔ,he⟩:=hΓ γ hγ
  exact ⟨g,gd,gm,he,ρ.prop.2 _ hΔ⟩

variable {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}

/-- The projected actual conformal core chart is genuinely
injective on its own width K−4 model, from the true deck fibers
and the verified nonzero integer overlap impossibility. -/
theorem actual_core_chart_inj (H:WaveRect h u v K Q q X Y)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃j:ℤ,w=z+(j:ℂ)):
    InjOn (fun z:ℂ=>P (q (z+4))) (Bx (K-4)):=by
  have hShift:MapsTo (fun z:ℂ=>z+4) (Bx (K-4)) (Bx K):=by
    intro z hz
    exact ⟨⟨by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.1],
      by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.2]⟩,by simpa using hz.2⟩
  intro z hz w hw he
  have hzQ:q (z+4)∈rightOf h 4 Q:=⟨H.rect.qm (hShift hz),by rw [H.rect.right _ (hShift hz)];simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.1]⟩
  have hwQ:q (w+4)∈rightOf h 4 Q:=⟨H.rect.qm (hShift hw),by rw [H.rect.right _ (hShift hw)];simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hw.1.1]⟩
  obtain ⟨j,hj⟩:=hFib _ hzQ.1 _ hwQ.1 he
  by_cases h:j=0
  · rw [h,Int.cast_zero,add_zero] at hj
    exact add_right_cancel (H.qi (hShift hw) (hShift hz) hj).symm
  · have he:q (z+4)=q (w+4)-(j:ℂ):=by rw [hj,add_sub_cancel_right]
    exact False.elim (actual_embedded_core H h hwQ (he ▸ hzQ))

/-- Exact physical measured width of the genuine core chart,
not merely an upper estimate by the universal rectangle width. -/
theorem actual_projected_core_width (H:WaveRect h u v K Q q X Y)(hK:4<K)
    (Pd:DifferentiableOn ℂ P (S h))
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃j:ℤ,w=z+(j:ℂ)):
    ∃ F:ℂ→ℂ, F=(fun z=>P (q (z+4)))∧
      ∃ Fd:DifferentiableOn ℂ F (Bx (K-4)),
        InjOn F (Bx (K-4))∧
        width volume (leafFamily Fd (Ioo 0 (K-4)) Subset.rfl)=ENNReal.ofReal (K-4):=by
  let F:ℂ→ℂ:=fun z=>P (q (z+4))
  have hShift:MapsTo (fun z:ℂ=>z+4) (Bx (K-4)) (Bx K):=by
    intro z hz
    exact ⟨⟨by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.1],
      by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.2]⟩,by simpa using hz.2⟩
  have Fd:DifferentiableOn ℂ F (Bx (K-4)):=
    Pd.comp (H.rect.qd.comp (by fun_prop) hShift) (H.rect.qm.comp hShift)
  have Fi:InjOn F (Bx (K-4)):=actual_core_chart_inj H hFib
  refine ⟨F,rfl,Fd,Fi,?_⟩
  rw [actual_smooth_leaf_width Fd Fi _ _ measurableSet_Ioo,Real.volume_Ioo,sub_zero]

end GeneralMultibrot.ActualDLCoreLiftWidth
