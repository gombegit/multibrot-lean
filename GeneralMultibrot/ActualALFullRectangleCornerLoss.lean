/-
Private general-degree Multibrot AL8.1. Actual full canonical
rectangle end-window exceptional width: either real endpoint is
within two units of a vertical edge. Each side costs at most
three units of width, even after an actual holomorphic (possibly
noninjective) local immersion into the physical surface. The
central support and right-edge loss are not counted by a finite
branch model. Together with actual W4 this is the exact analytic
per-class endpoint trimming step.
-/
module
public import GeneralMultibrot.RectangularTrimming
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalIdeal (strip_vol)
noncomputable section
namespace GeneralMultibrot.ActualALFullRectangleCornerLoss
set_option maxHeartbeats 1900000
abbrev Ipar:=Ioo (0:ℝ) 1

theorem actual_right_end_trim {B:ℝ}(hB:5<B){g:ℝ→ℂ}
    (hg:DifferentiableOn ℝ g Ipar)(hm:MapsTo g Ipar (Bx B))
    (hbot:∀t>0,∃y∈Ipar,(g y).im<t)(htop:∀t<1,∃y∈Ipar,t<(g y).im)
    (hright:∀t<B-2,∃y∈Ipar,t<(g y).re):
    1≤length (smoothCurve g hg.continuousOn) (flatMetric (Icc (B-3) B ×ℂ Ioo (0:ℝ) 1)):=by
  let Z:Set ℂ:=Icc (B-3) B ×ℂ Ioo (0:ℝ) 1
  have hZ:MeasurableSet Z:=by
    change MeasurableSet ((re ⁻¹' Icc (B-3) B)∩(im ⁻¹' Ioo (0:ℝ) 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have hRe:=continuous_re.comp_continuousOn hg.continuousOn
  have hIm:=continuous_im.comp_continuousOn hg.continuousOn
  by_cases hL:∃y∈Ipar,(g y).re<B-3
  · apply unit_of_coordinate hg hZ reCLM abs_re_le_norm (a:=B-3)
    intro t ht
    obtain ⟨a,ha,ha'⟩:=hL
    obtain ⟨b,hb,hb'⟩:=hright t (by linarith [ht.2])
    obtain ⟨s,hs,he⟩:=isPreconnected_Ioo.intermediate_value ha hb hRe ⟨ha'.le.trans ht.1.le,hb'.le⟩
    refine ⟨s,⟨hs,⟨?_,(hm hs).2⟩⟩,he⟩
    change (g s).re=t at he
    change (g s).re∈Icc (B-3) B
    rw [he];exact ⟨ht.1.le,by linarith [ht.2]⟩
  · apply unit_of_coordinate hg hZ imCLM abs_im_le_norm (a:=0)
    intro t ht
    obtain ⟨a,ha,ha'⟩:=hbot t ht.1
    obtain ⟨b,hb,hb'⟩:=htop t (by simpa using ht.2)
    obtain ⟨s,hs,he⟩:=isPreconnected_Ioo.intermediate_value ha hb hIm ⟨ha'.le,hb'.le⟩
    exact ⟨s,⟨hs,⟨⟨le_of_not_gt (fun h=>hL ⟨s,hs,h⟩),(hm hs).1.2.le⟩,(hm hs).2⟩⟩,he⟩

/-- Actual left or right corner family in the physical image of
a genuine full rectangle under a local holomorphic immersion.
No finite-multiplicity restriction on this particular immersion. -/
theorem actual_AL_physical_rectangle_one_corner_width {B:ℝ}(hB:5<B){L:ℂ→ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(Ln:∀z∈Bx B,deriv L z≠0)
    (right:Bool)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (Bx B)),
      γ=smoothCurve (L∘g) (Ld.continuousOn.comp gd.continuousOn gm)∧
      (∀t>0,∃s∈Ipar,(g s).im<t)∧(∀t<1,∃s∈Ipar,t<(g s).im)∧
      (if right then ∀t<B-2,∃s∈Ipar,t<(g s).re
       else ∀t>2,∃s∈Ipar,(g s).re<t)):
    width volume Γ≤3:=by
  let Z:Set ℂ:=(if right then Icc (B-3) B else Icc 0 3) ×ℂ Ioo (0:ℝ) 1
  have hZ:MeasurableSet Z:=by
    change MeasurableSet ((re ⁻¹'(if right then Icc (B-3) B else Icc 0 3))∩(im ⁻¹' Ioo (0:ℝ) 1))
    have hI:MeasurableSet (if right then Icc (B-3) B else Icc 0 3):=by split_ifs <;> exact measurableSet_Icc
    exact (hI.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  letI:PolishSpace (Bx B):=(isOpen_Bx B).polishSpace
  refine (actual_smooth_overflow_window (isOpen_Bx B) hZ Ld Ln Γ ?_).trans_eq ?_
  · intro γ hg
    obtain ⟨g,gd,gm,hEq,hLo,hHi,hSide⟩:=hΓ γ hg
    refine ⟨g,gd,gm,hEq,?_⟩
    cases right
    · simpa [Z] using left_end_trim gd gm hLo hHi hSide
    · simpa [Z] using actual_right_end_trim hB gd gm hLo hHi hSide
  cases right
  · change volume (Icc (0:ℝ) 3 ×ℂ Ioo (0:ℝ) 1)=3
    rw [strip_vol measurableSet_Icc,Real.volume_Icc];norm_num
  · change volume (Icc (B-3) B ×ℂ Ioo (0:ℝ) 1)=3
    rw [strip_vol measurableSet_Icc,Real.volume_Icc,show B-(B-3)=3 by ring];norm_num

end GeneralMultibrot.ActualALFullRectangleCornerLoss
