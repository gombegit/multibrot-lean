/-
Private general-degree Multibrot. The complete actual marked HP
rectangle's intrinsic width bounds all true smooth physical
side paths, after the genuine strip-to-half-plane coordinate
change. This is the exact W3 bridge that turns W_side≤5 into a
bound on the corresponding whole physical light class family.
Both different-flower and same-flower side classes are included.
-/
module
public import GeneralMultibrot.CanonicalActualWideSideFamily
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity
public import GeneralMultibrot.CanonicalPeripheralClassCount

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth (Curve width)
noncomputable section
namespace GeneralMultibrot.CanonicalActualKnownPhysicalSideWidth
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_exp_lower_mark (h x:ℝ):se h (x:ℂ)=((lowerMark h x:ℝ):ℂ):=by
  rw [se,lowerMark,Complex.ofReal_exp]
  push_cast <;> rfl

/-- True physical flower side family is bounded by its already
chosen marked HP rectangle's exact width. -/
theorem actual_known_flower_side_physical_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){l u c d:ℝ}{r:ℝ→ℝ}
    (hr:∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))
    {W:ℝ}{F G:ℂ→ℂ}
    (R:FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r '' Ioo c d) F G)
    (Γ:Set (Curve Ipar ℂ))(hΓ:∀γ∈Γ,SmoothMarkedSide (H:=H) a l u c d γ):
    width volume Γ≤ENNReal.ofReal W:=by
  apply physical_marked_HP_width R (actual_physicalHP_diff H a.e) (actual_physicalHP_deriv_ne H a.e) Γ
  intro γ hγ
  obtain ⟨ζ,ζd,ζm,he,⟨x,hx,hL⟩,⟨y,hy,hU⟩⟩:=hΓ γ hγ
  let g:=se (h a.e)∘ζ
  have gd:DifferentiableOn ℝ g Ipar:=((se_diff _).differentiableOn.restrictScalars ℝ).comp ζd (mapsTo_univ _ _)
  have gm:MapsTo g Ipar upperHP:=(se_maps (H.pos _)).comp ζm
  have ge:EqOn (P a.e∘ζ) (physicalHP (P a.e) (h a.e)∘g) Ipar:=by
    intro t ht
    change P a.e (ζ t)=P a.e (sl (h a.e) (se (h a.e) (ζ t)))
    rw [sl_se (H.pos _) (ζm ht)]
  have hS:Tendsto (a.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (y:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨hU,?_⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using a.L.m (ζm ht)
  have hU':Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((r y:ℂ)+h a.e*I)):=by
    refine (((hr y).comp hS).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using a.L.l _ (ζm ht)
  refine ⟨g,gd,gm,he.trans (smoothCurve_eqOn ge),?_,?_⟩
  · refine ⟨lowerMark (h a.e) x,mem_image_of_mem _ hx,?_⟩
    have e:=((se_diff (h a.e)).continuous.continuousAt.tendsto.comp hL)
    rwa [actual_exp_lower_mark] at e
  · refine ⟨farMark (h a.e) r y,mem_image_of_mem _ hy,?_⟩
    have e:=((se_diff (h a.e)).continuous.continuousAt.tendsto.comp hU')
    have heq:se (h a.e) ((r y:ℂ)+h a.e*I)=((farMark (h a.e) r y:ℝ):ℂ):=exp_up (H.pos _) _
    rwa [heq] at e

/-- True same-flower side class with one exact relative deck
turn, bounded by the actual rectangle for its two lower marked
HP intervals. -/
theorem actual_known_peripheral_side_physical_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(e:ι){l u c d:ℝ}{n:ℤ}
    {W:ℝ}{F G:ℂ→ℂ}
    (R:FullMarkedHPRectangle W (lowerMark (h e) '' Ioo l u)
      (lowerMark (h e) '' Ioo (c+n) (d+n)) F G)
    (Γ:Set (Curve Ipar ℂ))(hΓ:∀γ∈Γ,SmoothPeripheralSide H e l u c d n γ):
    width volume Γ≤ENNReal.ofReal W:=by
  apply physical_marked_HP_width R (actual_physicalHP_diff H e) (actual_physicalHP_deriv_ne H e) Γ
  intro γ hγ
  obtain ⟨ζ,ζd,ζm,he,⟨x,hx,hL⟩,⟨y,hy,hU⟩⟩:=hΓ γ hγ
  let g:=se (h e)∘ζ
  have gd:DifferentiableOn ℝ g Ipar:=((se_diff _).differentiableOn.restrictScalars ℝ).comp ζd (mapsTo_univ _ _)
  have gm:MapsTo g Ipar upperHP:=(se_maps (H.pos _)).comp ζm
  have ge:EqOn (P e∘ζ) (physicalHP (P e) (h e)∘g) Ipar:=by
    intro t ht
    change P e (ζ t)=P e (sl (h e) (se (h e) (ζ t)))
    rw [sl_se (H.pos _) (ζm ht)]
  refine ⟨g,gd,gm,he.trans (smoothCurve_eqOn ge),?_,?_⟩
  · refine ⟨lowerMark (h e) x,mem_image_of_mem _ hx,?_⟩
    have ee:=((se_diff (h e)).continuous.continuousAt.tendsto.comp hL)
    rwa [actual_exp_lower_mark] at ee
  · refine ⟨lowerMark (h e) y,mem_image_of_mem _ hy,?_⟩
    have ee:=((se_diff (h e)).continuous.continuousAt.tendsto.comp hU)
    rwa [actual_exp_lower_mark] at ee

end GeneralMultibrot.CanonicalActualKnownPhysicalSideWidth
