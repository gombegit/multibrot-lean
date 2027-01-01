/-
Private general-degree Multibrot. Actual arbitrary smooth proper marked
side-path families have the same overlap +2 bound as genuine conformal
rectangles. Uses the checked physical arclength/coordinate image method,
not a presumed measurable family or all-lifts assumption.
-/
module
public import GeneralMultibrot.RectangularTrimming
public import GeneralMultibrot.CanonicalActualMarkedFlowerList

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.CanonicalIdeal (ev_lo ev_hi strip_vol)

/-- Arbitrary proper smooth path joining both horizontal sides and with
points beyond each inner margin has unit length in the actual window. -/
theorem window_trim {B L R : ℝ} (hLR : L+2≤R) {g : ℝ→ℂ}
    (hg : DifferentiableOn ℝ g I) (hm : MapsTo g I (Ioo 0 B ×ℂ Ioo 0 1))
    (hR : ∃ y∈I,L+1<(g y).re) (hL : ∃ y∈I,(g y).re<R-1)
    (hbot : ∀ t>0,∃ y∈I,(g y).im<t) (htop : ∀ t<1,∃ y∈I,t<(g y).im) :
    1≤length (smoothCurve g hg.continuousOn) (flatMetric (Icc L R ×ℂ Ioo 0 1)) := by
  let S : Set ℂ := Icc L R ×ℂ Ioo 0 1
  have hS : MeasurableSet S := by
    change MeasurableSet ((re ⁻¹' Icc L R) ∩ (im ⁻¹' Ioo 0 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have hRe := continuous_re.comp_continuousOn hg.continuousOn
  have hIm := continuous_im.comp_continuousOn hg.continuousOn
  by_cases hlo : ∃ y∈I,(g y).re<L
  · apply unit_of_coordinate hg hS reCLM (fun z=>abs_re_le_norm z) (a:=L)
    intro x hx
    obtain ⟨y,hy,hyl⟩ := hlo
    obtain ⟨z,hz,hzr⟩ := hR
    obtain ⟨t,ht,he⟩ := isPreconnected_Ioo.intermediate_value hy hz hRe
      ⟨(hyl.trans hx.1).le,(hx.2.trans hzr).le⟩
    refine ⟨t,⟨ht,⟨?_,(hm ht).2⟩⟩,he⟩
    change (g t).re∈Icc L R
    change (g t).re=x at he
    rw [he]; exact ⟨hx.1.le,by linarith [hx.2]⟩
  by_cases hhi : ∃ y∈I,R<(g y).re
  · apply unit_of_coordinate hg hS reCLM (fun z=>abs_re_le_norm z) (a:=R-1)
    intro x hx
    obtain ⟨y,hy,hyl⟩ := hL
    obtain ⟨z,hz,hzr⟩ := hhi
    obtain ⟨t,ht,he⟩ := isPreconnected_Ioo.intermediate_value hy hz hRe
      ⟨(hyl.trans hx.1).le,(show x<(g z).re by linarith [hx.2,hzr]).le⟩
    refine ⟨t,⟨ht,⟨?_,(hm ht).2⟩⟩,he⟩
    change (g t).re∈Icc L R
    change (g t).re=x at he
    rw [he]; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · apply unit_of_coordinate hg hS imCLM (fun z=>abs_im_le_norm z) (a:=0)
    intro x hx
    obtain ⟨y,hy,hyl⟩ := hbot x hx.1
    obtain ⟨z,hz,hzr⟩ := htop x (by simpa using hx.2)
    obtain ⟨t,ht,he⟩ := isPreconnected_Ioo.intermediate_value hy hz hIm ⟨hyl.le,hzr.le⟩
    refine ⟨t,⟨ht,⟨⟨?_,?_⟩,(hm ht).2⟩⟩,he⟩
    · exact le_of_not_gt (fun h=>hlo ⟨t,ht,h⟩)
    · exact le_of_not_gt (fun h=>hhi ⟨t,ht,h⟩)

/-- True arbitrary path-family side width, measured by the Euclidean
canonical coordinate, with overlap +2 constant and no embedding or
measurability assumptions on the family. -/
theorem side_path_width_overlap {B a b c d : ℝ} (Γ : Set (Curve I ℂ))
    (hΓ : ∀ γ∈Γ,∃ (g : ℝ→ℂ) (hg : DifferentiableOn ℝ g I),
      γ=smoothCurve g hg.continuousOn ∧ MapsTo g I (Ioo 0 B ×ℂ Ioo 0 1) ∧
      (∃ x∈Ioo a b,Tendsto g (𝓝[>] 0) (𝓝 (x:ℂ))) ∧
      (∃ x∈Ioo c d,Tendsto g (𝓝[<] 1) (𝓝 ((x:ℂ)+Complex.I)))) :
    width volume Γ≤ENNReal.ofReal (max 0 (min b d-max a c)+2) := by
  let u := max a c
  let v := min b d
  let L := min u v-1
  let R := v+1
  have hLR : L+2≤R := by dsimp [L,R]; linarith [min_le_right u v]
  have hor : R-L=max 0 (v-u)+2 := by
    dsimp [L,R]
    rcases le_total u v with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]; ring
  let S : Set ℂ := Icc L R ×ℂ Ioo 0 1
  have hS : MeasurableSet S := by
    change MeasurableSet ((re ⁻¹' Icc L R)∩(im ⁻¹' Ioo 0 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have ha : admissible Γ (flatMetric S) := by
    refine ⟨measurable_one.indicator hS,?_⟩
    intro γ hγ
    obtain ⟨g,hg,rfl,hm,⟨x,hx,hbot⟩,⟨y,hy,htop⟩⟩ := hΓ γ hγ
    apply window_trim hLR hg hm
    · rcases le_total a c with h|h
      · have e : L+1<y := by dsimp [L,u]; rw [max_eq_right h]; linarith [min_le_left c v,hy.1]
        exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp htop)).2 _ e
      · have e : L+1<x := by dsimp [L,u]; rw [max_eq_left h]; linarith [min_le_left a v,hx.1]
        exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hbot)).2 _ e
    · rcases le_total b d with h|h
      · have e : x<R-1 := by dsimp [R,v]; rw [min_eq_left h]; linarith [hx.2]
        exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hbot)).1 _ e
      · have e : y<R-1 := by dsimp [R,v]; rw [min_eq_right h]; linarith [hy.2]
        exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp htop)).1 _ e
    · exact (ev_lo (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hbot)).1
    · exact (ev_hi (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp htop)).2
  refine (width_le_area (ν:=volume) ha).trans_eq ?_
  have he : (fun z=>(flatMetric S z)^2)=S.indicator (fun _=>(1:ℝ≥0∞)) := by
    funext z; by_cases h : z∈S <;> simp [flatMetric,h]
  rw [he,lintegral_indicator_const hS,one_mul]
  change volume (Icc L R ×ℂ Ioo 0 1)=_
  rw [strip_vol measurableSet_Icc,Real.volume_Icc,ENNReal.ofReal_one,mul_one,hor]

end GeneralMultibrot.RectangularTrimming
