/-
Private general-degree Multibrot. The exact actual central
width-one-trimmed rectangle metric from AL8.1. A proper path
whose ends lie in the width-two-trimmed window has unit length
in the width-one-trimmed OPEN support: either it crosses it
vertically, or it crosses one physical unit horizontal margin.
The boundary of the support need not be assigned positive
density. No family measurability or curve embedding required.
-/
module
public import GeneralMultibrot.RectangularTrimming

@[expose] public section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ParametricWidth

/-- A true central proper crossing, with at least one actual
point arbitrarily close to each central horizontal bound. -/
theorem actual_central_end_trim {B:ℝ} (hB:5<B) {g:ℝ→ℂ}
    (hg:DifferentiableOn ℝ g I)
    (hm:MapsTo g I (Ioo 0 B ×ℂ Ioo 0 1))
    (hbot:∀ t>0,∃ y∈I,(g y).im<t)
    (htop:∀ t<1,∃ y∈I,t<(g y).im)
    (hcenterL:∀ t<2,∃ y∈I,t<(g y).re)
    (hcenterR:∀ t>B-2,∃ y∈I,(g y).re<t) :
    1≤length (smoothCurve g hg.continuousOn) (flatMetric (Ioo 1 (B-1) ×ℂ Ioo 0 1)) := by
  let P:Set ℂ:=Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1
  have hP:MeasurableSet P:=(isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hRe:=continuous_re.comp_continuousOn hg.continuousOn
  have hIm:=continuous_im.comp_continuousOn hg.continuousOn
  by_cases hL:∃ y∈I,(g y).re≤1
  · apply unit_of_coordinate hg hP reCLM (fun z=>abs_re_le_norm z) (a:=1)
    intro t ht
    obtain ⟨y,hy,hyt⟩:=hL
    obtain ⟨v,hv,hvt⟩:=hcenterL t (by linarith [ht.2])
    obtain ⟨w,hw,he⟩:=isPreconnected_Ioo.intermediate_value hy hv hRe
      ⟨hyt.trans ht.1.le,hvt.le⟩
    refine ⟨w,⟨hw,⟨?_,(hm hw).2⟩⟩,he⟩
    change (g w).re=t at he
    change (g w).re∈Ioo 1 (B-1)
    rw [he]
    exact ⟨ht.1,by linarith [ht.2]⟩
  by_cases hR:∃ y∈I,B-1≤(g y).re
  · apply unit_of_coordinate hg hP reCLM (fun z=>abs_re_le_norm z) (a:=B-2)
    intro t ht
    obtain ⟨y,hy,hyt⟩:=hR
    obtain ⟨v,hv,hvt⟩:=hcenterR t ht.1
    obtain ⟨w,hw,he⟩:=isPreconnected_Ioo.intermediate_value hv hy hRe
      ⟨hvt.le,le_trans (by linarith [ht.2]:t≤B-1) hyt⟩
    refine ⟨w,⟨hw,⟨?_,(hm hw).2⟩⟩,he⟩
    change (g w).re=t at he
    change (g w).re∈Ioo 1 (B-1)
    rw [he]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · apply unit_of_coordinate hg hP imCLM (fun z=>abs_im_le_norm z) (a:=0)
    intro t ht
    obtain ⟨y,hy,hyt⟩:=hbot t ht.1
    obtain ⟨v,hv,hvt⟩:=htop t (by simpa using ht.2)
    obtain ⟨w,hw,he⟩:=isPreconnected_Ioo.intermediate_value hy hv hIm ⟨hyt.le,hvt.le⟩
    refine ⟨w,⟨hw,⟨⟨lt_of_not_ge (fun e=>hL ⟨w,hw,e⟩),
      lt_of_not_ge (fun e=>hR ⟨w,hw,e⟩)⟩,(hm hw).2⟩⟩,he⟩

/-- Exact energy of the width-one-trimmed open support, used by
the star metric sum rather than a larger exceptional window. -/
theorem actual_central_trimmed_area {B:ℝ} (hB:2≤B) :
    (∫⁻ z,(flatMetric (Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1) z)^2)=ENNReal.ofReal (B-2) := by
  let P:Set ℂ:=Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1
  have hp:MeasurableSet P:=(isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have he : (fun z=>(flatMetric P z)^2)=P.indicator (fun _=>(1:ℝ≥0∞)) := by
    funext z;by_cases hz:z∈P <;> simp [flatMetric,hz]
  change (∫⁻ z,(flatMetric P z)^2)=_
  rw [he,lintegral_indicator_const hp,one_mul]
  change volume (Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1)=_
  rw [GeneralMultibrot.CanonicalIdeal.strip_vol measurableSet_Ioo,Real.volume_Ioo]
  rw [ENNReal.ofReal_one,mul_one]
  congr 1
  ring

end GeneralMultibrot.RectangularTrimming
