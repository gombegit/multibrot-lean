/- Genuine full-width quadrilaterals for actual positive ordinary
side intervals. Light means NOT in the single complete intrinsic
W>5 class set; the metric bound is derived from that exact class
rather than independently assuming a physical width ≤5.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.CanonicalActualLightSideWidth
public import GeneralMultibrot.CanonicalActualIntrinsicPruningSet
public import GeneralMultibrot.CanonicalHPFourSides

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualKnownPhysicalSideWidth
open GeneralMultibrot.ParametricWidth
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)

include H

theorem actual_AL_nontrivial_full_rectangle (a:Arc P h){l u l' u':ℝ}
    (hlu:l<u)(hlu':l'<u'):
    ∃r:ℝ→ℝ,∃W F G,
      (∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))∧
      FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u)
        (farMark (h a.e) r '' Ioo l' u') F G:=by
  obtain ⟨r,hrC,hrM,_,hr,_⟩:=actual_far_boundary_both H a
  have hA:=lowerMark_mono (H.pos a.e)
  have hB:=farMark_mono (H.pos a.e) hrM
  have hSep:farMark (h a.e) r u'<lowerMark (h a.e) l:=
    (farMark_neg _ _ _).trans (lowerMark_pos _ _)
  obtain ⟨W,F,G,R⟩:=actual_hp_four_sides (hA hlu) (hB hlu') (Or.inl hSep)
  exact ⟨r,W,F,G,hr,by
    rw [(lowerMark_cont _).image_Ioo_of_strictMono hA,(farMark_cont _ hrC).image_Ioo_of_strictMono hB]
    exact R⟩

theorem actual_AL_peripheral_full_rectangle (e:ι){l u l' u':ℝ}
    (hlu:l<u)(hlu':l'<u')(hSep:u'<l∨u<l'):
    ∃W F G,FullMarkedHPRectangle W (lowerMark (h e) '' Ioo l u)
      (lowerMark (h e) '' Ioo l' u') F G:=by
  have hA:=lowerMark_mono (H.pos e)
  obtain ⟨W,F,G,R⟩:=actual_hp_four_sides (hA hlu) (hA hlu') (hSep.elim (fun h=>Or.inl (hA h)) (fun h=>Or.inr (hA h)))
  refine ⟨W,F,G,?_⟩
  rw [(lowerMark_cont _).image_Ioo_of_strictMono hA,(lowerMark_cont _).image_Ioo_of_strictMono hA]
  exact R

variable {b:ℕ}(l u:ι→Fin b→ℝ)

theorem actual_AL_actual_nontrivial_light_rectangle (D:SideDatum P h b)
    (hL:l D.arc.e D.left<u D.arc.e D.left)(hR:l D.arc.f D.right<u D.arc.f D.right)
    (hLight:Sum.inl (Quotient.mk (actualSideSetoid P h b) D)∉ActualGlobalIntrinsicWide l u):
    ∃r:ℝ→ℝ,∃W F G,W≤5∧
      (∀x:ℝ,Tendsto D.arc.T' (𝓝[S (h D.arc.f)] (x:ℂ)) (𝓝[S (h D.arc.e)] ((r x:ℂ)+h D.arc.e*I)))∧
      FullMarkedHPRectangle W
        (lowerMark (h D.arc.e) '' Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
        (farMark (h D.arc.e) r '' Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx)) F G:=by
  obtain ⟨r,W,F,G,hr,Q⟩:=actual_AL_nontrivial_full_rectangle H D.arc
    (l:=l D.arc.e D.left + (D.lx:ℝ)) (u:=u D.arc.e D.left + (D.lx:ℝ))
    (l':=l D.arc.f D.right + (D.rx:ℝ)) (u':=u D.arc.f D.right + (D.rx:ℝ))
    (by linarith) (by linarith)
  refine ⟨r,W,F,G,?_,hr,Q⟩
  by_contra! he
  exact hLight (Or.inl ⟨Quotient.mk _ D,⟨D,rfl,r,W,F,G,he,hr,Q⟩,rfl⟩)

theorem actual_AL_actual_peripheral_light_rectangle (D:PeripheralDatum ι b)
    (hL:l D.endId D.left<u D.endId D.left)(hR:l D.endId D.right<u D.endId D.right)
    (hSep:u D.endId D.left<l D.endId D.right+D.turn∨u D.endId D.right+D.turn<l D.endId D.left)
    (hLight:Sum.inr D∉ActualGlobalIntrinsicWide (P:=P) (h:=h) l u):
    ∃W F G,W≤5∧FullMarkedHPRectangle W
      (lowerMark (h D.endId) '' Ioo (l D.endId D.left) (u D.endId D.left))
      (lowerMark (h D.endId) '' Ioo (l D.endId D.right+D.turn) (u D.endId D.right+D.turn)) F G:=by
  obtain ⟨W,F,G,Q⟩:=actual_AL_peripheral_full_rectangle H D.endId
    (l:=l D.endId D.left) (u:=u D.endId D.left)
    (l':=l D.endId D.right + (D.turn:ℝ)) (u':=u D.endId D.right + (D.turn:ℝ))
    hL (by linarith) hSep.symm
  refine ⟨W,F,G,?_,Q⟩
  by_contra! he
  exact hLight (Or.inr ⟨D,⟨W,F,G,he,Q⟩,rfl⟩)

end GeneralMultibrot.ActualALMeasuredSelection
