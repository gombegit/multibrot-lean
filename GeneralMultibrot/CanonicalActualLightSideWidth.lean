/-
Private general-degree Multibrot AL5.3. All genuine light path
families at one selected peripheral side have a width bound
depending only on the number of holes and actual mark count.
The three sources are the actual omitted flower families,
actual retained oriented flower families and same-flower
families of arbitrary winding. Their physical metrics were
separately constructed; only genuine single-light-class width
≤5 and the ordinary marked path census are input.
-/
module
public import GeneralMultibrot.CanonicalActualOmittedFlowerWidth
public import GeneralMultibrot.CanonicalActualPeripheralLightWidth
public import GeneralMultibrot.CanonicalActualKnownPhysicalSideWidth

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real Classical
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSelectedGapIntervals
open GeneralMultibrot.CanonicalActualOmittedFlowerWidth
open GeneralMultibrot.CanonicalActualRetainedLightWidth
open GeneralMultibrot.CanonicalActualPeripheralLightWidth
open GeneralMultibrot.CanonicalActualKnownPhysicalSideWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.CanonicalActualLightSideWidth
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Actual nontrivial marked physical path whose oriented flower
class is not one of the retained classes at its marked source
end. True upper ideal mark, not an arbitrary chosen far number. -/
def OmittedFlowerPath {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (γ:Curve Ipar ℂ):Prop:=
    ∃(b:Arc P h),(b.e=e)∧(∀i:ChosenEnd H A K e,¬b.Eqv (ori H.pos A i.val))∧
      ∃(ζ:ℝ→ℂ)(ζd:DifferentiableOn ℝ ζ Ipar)(ζm:MapsTo ζ Ipar (S (h e))),
      γ=smoothCurve (P e∘ζ) ((H.af e).diff.continuousOn.comp ζd.continuousOn ζm)∧
      ContinuousOn (deriv ζ) Ipar∧∃u v:ℝ,v∈b.J∧
      Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ))∧
      Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((v:ℂ)+h e*Complex.I))

/-- For a true actual marked lift, a low far-end limit in its
actual other peripheral strip automatically determines the correct
finite upper ideal mark in the source strip. Thus the omitted
family accepts the genuine original marked proper piece, not a
separately assumed finite upper coordinate. -/
theorem actual_marked_piece_finite_upper {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(b:Arc P h){ζ:ℝ→ℂ}
    (ζm:MapsTo ζ Ipar (S (h b.e))){y:ℝ}
    (hy:Tendsto (b.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ))):
    ∃v∈b.J,Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((v:ℂ)+h b.e*I)):=by
  obtain ⟨v,hv,hvL⟩:=Arc.low H (b.rev H.pos) y
  have hS:Tendsto (b.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h b.f)] (y:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy,?_⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using b.L.m (ζm ht)
  refine ⟨v,by simpa using hv,?_⟩
  refine ((hvL.comp hS).mono_right nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  exact b.L.l _ (ζm ht)

/-- Convert a bona fide marked nontrivial proper physical curve
whose flower class is omitted and whose chosen smooth lift is C¹
to the exact common residual-width path type. -/
theorem actual_omitted_flower_of_marked_piece {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (b:Arc P h)(hb:b.e=e)(ho:∀i:ChosenEnd H A K e,¬b.Eqv (ori H.pos A i.val))
    {ζ:ℝ→ℂ}(ζd:DifferentiableOn ℝ ζ Ipar)(ζm:MapsTo ζ Ipar (S (h b.e)))
    (ζc:ContinuousOn (deriv ζ) Ipar){x y:ℝ}
    (hx:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))(hy:Tendsto (b.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ))):
    OmittedFlowerPath H A K e (smoothCurve (P b.e∘ζ) ((H.af b.e).diff.continuousOn.comp ζd.continuousOn ζm)):=by
  obtain ⟨v,hv,hvL⟩:=actual_marked_piece_finite_upper H b ζm hy
  subst e
  exact ⟨b,rfl,ho,ζ,ζd,ζm,rfl,ζc,x,v,hv,hx,hvL⟩

/-- Whole physical light-side width, uniform in the actual
canonical widths and all absolute periods. The genuine specified
marked-path census classifies each selected physical curve into
one of the three actual types. The exact upper bounds for the
individual light classes come from actual marked quadrilaterals
and W3, not assumed for their whole union. -/
theorem actual_light_side_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsOpen Y){m p b:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (hneq:∀i j,i≠j→¬(A i).Rel H.pos (A j))(hcard:K.card≤3*p)
    (hdef:1/h e-∑k∈K,incid A k e*(A k).ell≤53*p)(hh:h e≤1)
    (l u:ι→Fin b→ℝ)(base:ι→ℝ)
    (hL:∀i j,base i≤l i j)(hU:∀i j,u i j≤base i+1)
    (s:Fin b)
    (σ:ChosenEnd H A K e→(Fin b×ℤ)→(Fin b×ℤ)→Prop)
    (Γ Γper:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,OmittedFlowerPath H A K e γ∨γ∈Γper∨
      ∃i:ChosenEnd H A K e,∃j k,σ i j k∧
        SmoothMarkedSide (H:=H) (ori H.pos A i.val)
        (l (ori H.pos A i.val).e j.1+j.2) (u (ori H.pos A i.val).e j.1+j.2)
        (l (ori H.pos A i.val).f k.1+k.2) (u (ori H.pos A i.val).f k.1+k.2) γ)
    (hPer:∀γ∈Γper,∃j:Fin b,∃n:ℤ,SmoothPeripheralSide H e (l e s) (u e s) (l e j) (u e j) n γ)
    (hSmallPer:∀j:Fin b,∀n:ℤ,width volume {γ|γ∈Γper∧
      SmoothPeripheralSide H e (l e s) (u e s) (l e j) (u e j) n γ}≤5)
    (hSmallRet:∀i:ChosenEnd H A K e,∀j k,σ i j k→width volume
      {γ|SmoothMarkedSide (H:=H) (ori H.pos A i.val)
        (l (ori H.pos A i.val).e j.1+j.2) (u (ori H.pos A i.val).e j.1+j.2)
        (l (ori H.pos A i.val).f k.1+k.2) (u (ori H.pos A i.val).f k.1+k.2) γ}≤5):
    width volume Γ≤ENNReal.ofReal (65*p)+(15*(b:ℝ≥0∞)+1)+
      (6*(p:ℝ≥0∞))*(6+45*(b:ℝ≥0∞)^2):=by
  let ΓO:Set (Curve Ipar ℂ):={γ|OmittedFlowerPath H A K e γ}
  let ΓR(i:ChosenEnd H A K e):Set (Curve Ipar ℂ):={γ|∃j k,σ i j k∧
    SmoothMarkedSide (H:=H) (ori H.pos A i.val)
      (l (ori H.pos A i.val).e j.1+j.2) (u (ori H.pos A i.val).e j.1+j.2)
      (l (ori H.pos A i.val).f k.1+k.2) (u (ori H.pos A i.val).f k.1+k.2) γ}
  have hω:width volume ΓO≤ENNReal.ofReal (65*p):=
    actual_omitted_flower_family_width H hY A K e hneq hcard hdef ΓO (fun γ hγ=>hγ)
  have hper:width volume Γper≤15*(b:ℝ≥0∞)+1:=
    actual_peripheral_light_width H hY e hh (l e) (u e) (hL e s) (hU e s) (hL e) (hU e) Γper hPer hSmallPer
  have hret (i:ChosenEnd H A K e):width volume (ΓR i)≤6+45*(b:ℝ≥0∞)^2:=by
    let a:=ori H.pos A i.val
    obtain ⟨M⟩:=exists_marked_flower H a
    exact actual_one_retained_light_width M (l a.e) (u a.e) (l a.f) (u a.f)
      (fun j=>by linarith [hL a.e j,hU a.e j]) (fun j=>by linarith [hL a.f j,hU a.f j]) (σ i) (ΓR i)
      (fun γ hγ=>hγ) (hSmallRet i)
  have hRetUnion:width volume (⋃i,ΓR i)≤(6*(p:ℝ≥0∞))*(6+45*(b:ℝ≥0∞)^2):=by
    refine (actual_width_finite_iUnion_le volume ΓR).trans ((Finset.sum_le_sum fun i _=>hret i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hCount:Fintype.card (ChosenEnd H A K e)≤6*p:=(actual_chosen_end_count A K e).trans (by omega)
    exact mul_le_mul_left (by exact_mod_cast hCount) _
  have hsub:Γ⊆ΓO∪Γper∪⋃i,ΓR i:=by
    intro γ hγ
    rcases hΓ γ hγ with h|h|⟨i,hi⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  exact (actual_width_mono hsub).trans ((actual_width_union_le _ _).trans
    (add_le_add ((actual_width_union_le _ _).trans (add_le_add hω hper)) hRetUnion))


/-- AL5.3 with genuine actual ideal rectangles instead of separate
one-class physical estimate hypotheses: each nonempty actual
light side class is given its true marked HP quadrilateral
of width at most five. The exact physical W3 comparisons above
then yield both one-class metric bounds automatically. -/
theorem actual_light_side_from_true_rectangle_widths {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsOpen Y){m p b:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (hneq:∀i j,i≠j→¬(A i).Rel H.pos (A j))(hcard:K.card≤3*p)
    (hdef:1/h e-∑k∈K,incid A k e*(A k).ell≤53*p)(hh:h e≤1)
    (l u:ι→Fin b→ℝ)(base:ι→ℝ)
    (hL:∀i j,base i≤l i j)(hU:∀i j,u i j≤base i+1)
    (s:Fin b)
    (σ:ChosenEnd H A K e→(Fin b×ℤ)→(Fin b×ℤ)→Prop)
    (Γ Γper:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,OmittedFlowerPath H A K e γ∨γ∈Γper∨
      ∃i:ChosenEnd H A K e,∃j k,σ i j k∧SmoothMarkedSide (H:=H) (ori H.pos A i.val)
        (l (ori H.pos A i.val).e j.1+j.2) (u (ori H.pos A i.val).e j.1+j.2)
        (l (ori H.pos A i.val).f k.1+k.2) (u (ori H.pos A i.val).f k.1+k.2) γ)
    (hPer:∀γ∈Γper,∃j:Fin b,∃n:ℤ,SmoothPeripheralSide H e (l e s) (u e s) (l e j) (u e j) n γ)
    (hRectPer:∀j:Fin b,∀n:ℤ,
      ({γ|γ∈Γper∧SmoothPeripheralSide H e (l e s) (u e s) (l e j) (u e j) n γ}).Nonempty→
      ∃W F G,W≤5∧FullMarkedHPRectangle W (lowerMark (h e) '' Ioo (l e s) (u e s))
        (lowerMark (h e) '' Ioo (l e j+n) (u e j+n)) F G)
    (hRectRet:∀i:ChosenEnd H A K e,∀j k,σ i j k→
      let a:=ori H.pos A i.val
      ∃(r:ℝ→ℝ)(W:ℝ)(F G:ℂ→ℂ),W≤5∧
        (∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))∧
        FullMarkedHPRectangle W
          (lowerMark (h a.e) '' Ioo (l a.e j.1+j.2) (u a.e j.1+j.2))
          (farMark (h a.e) r '' Ioo (l a.f k.1+k.2) (u a.f k.1+k.2)) F G):
    width volume Γ≤ENNReal.ofReal (65*p)+(15*(b:ℝ≥0∞)+1)+
      (6*(p:ℝ≥0∞))*(6+45*(b:ℝ≥0∞)^2):=by
  apply actual_light_side_width H hY A K e hneq hcard hdef hh l u base hL hU s σ Γ Γper hΓ hPer
  · intro j n
    let Θ:Set (Curve Ipar ℂ):={γ|γ∈Γper∧SmoothPeripheralSide H e (l e s) (u e s) (l e j) (u e j) n γ}
    by_cases hΘ:Θ.Nonempty
    · obtain ⟨W,F,G,hW,R⟩:=hRectPer j n hΘ
      exact (actual_known_peripheral_side_physical_width H e R Θ (fun γ hγ=>hγ.2)).trans (by
        simpa using ENNReal.ofReal_le_ofReal hW)
    · have hEmpty:Θ=∅:=Set.not_nonempty_iff_eq_empty.mp hΘ
      change width volume Θ≤5
      rw [hEmpty]
      have h0:admissible (∅:Set (Curve Ipar ℂ)) (fun _:ℂ=>(0:ℝ≥0∞)):=⟨measurable_const,by simp⟩
      exact (width_le_area (ν:=volume) h0).trans (by simp)
  · intro i j k hi
    let a:=ori H.pos A i.val
    obtain ⟨r,W,F,G,hW,hr,R⟩:=hRectRet i j k hi
    let Θ:Set (Curve Ipar ℂ):={γ|SmoothMarkedSide (H:=H) a (l a.e j.1+j.2) (u a.e j.1+j.2)
      (l a.f k.1+k.2) (u a.f k.1+k.2) γ}
    exact (actual_known_flower_side_physical_width H a hr R Θ (fun γ hγ=>hγ)).trans (by
      simpa using ENNReal.ofReal_le_ofReal hW)

end GeneralMultibrot.CanonicalActualLightSideWidth
