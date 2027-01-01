/- An ACTUAL tested smooth projected gap, with its literal
completed intrinsic proper representative, belongs to the
true nonwide light-side family. The prescribed proper lift
is smooth with continuous derivative on the whole open
interval. No new representative is chosen for the mass test.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALInnerTimeClass
public import GeneralMultibrot.ActualALWideOrientedPairs
public import GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
public import GeneralMultibrot.CanonicalActualALClassType
public import GeneralMultibrot.CanonicalActualCompleteLiftSegment

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {p:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys Y N P h)
    {b:ℕ}(num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)

/-- Exact physical smooth-path classification of the literal selected
nonwide non-hop completed gap. Both ideal endpoints and the actual
analytic speed are preserved by the class witness. -/
theorem actual_AL_literal_smooth_inner_light_class
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)(gdc:ContinuousOn (deriv g) Ipar)
    (δ:C(I,ℂ))(hLink:∀t∈Ioo (0:I) 1,δ t=g (t:ℝ))
    (c:IntrinsicClass P h b)
    (hRep:actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c δ)
    (hLight:c∉ActualGlobalIntrinsicWide (paddedLo num r) (paddedHi num r))
    (hClass:InnerEssentialClass num r c):
    (∃e:Fin p,ActualNontrivialLightPath (b:=b) H (paddedLo num r) (paddedHi num r) (some e)
      (smoothCurve g gd.continuousOn))∨
      ∃(e:Fin p) (s:Fin b),ActualPeripheralLightPath (b:=b) H num r (some e) s (smoothCurve g gd.continuousOn):=by
  cases c with
  | inl q=>
    obtain ⟨D,hD,β,hβ0,hβ,y,hy,hY⟩:=hRep
    obtain ⟨D₀,hD₀,hE₀,hF₀⟩:=hClass.1
    have he':D.Equiv D₀:=Quotient.exact (hD.trans hD₀.symm)
    have hInner:D.arc.e≠none:=fun hn=>hE₀ (he'.1.symm.trans hn)
    obtain ⟨e,he⟩:∃e:Fin p,D.arc.e=some e:=by
      cases h:D.arc.e with
      | none=>exact False.elim (hInner h)
      | some i=>exact ⟨i,rfl⟩
    let f:ℝ→ℂ:=(actualProperPath β).extend
    have fm:MapsTo f Ipar (S (h D.arc.e)):=by
      intro t ht
      change (actualProperPath β).extend t∈_
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact β.interior _ ht
    have hEq:∀t∈Ipar,P D.arc.e (f t)=g t:=by
      intro t ht
      let u:I:=⟨t,ht.1.le,ht.2.le⟩
      change P D.arc.e ((actualProperPath β).extend t)=g t
      rw [Path.extend_apply _ u.property]
      exact (hβ u ht).trans (hLink u ht)
    obtain ⟨fd,fC⟩:=actual_AL_selected_lift_C1 (isOpen_S _) (H.af D.arc.e).diff
      (H.af D.arc.e).deriv_ne gd gdc (actualProperPath β).continuous_extend.continuousOn fm hEq
    have hγ:smoothCurve g gd.continuousOn=smoothCurve (P D.arc.e∘f)
        ((H.af D.arc.e).diff.continuousOn.comp fd.continuousOn fm):=
      smoothCurve_eqOn (fun t ht=>(hEq t ht).symm)
    have hlo:= (actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds
    have hhi:= (hY.comp (actual_AL_terminal_strip_limit β)).mono_right nhdsWithin_le_nhds
    refine Or.inl ⟨e,D,he,?_,f,fd,fm,hγ,fC,⟨(β.path 0).re,hβ0,hlo⟩,y,hy,hhi⟩
    rwa [hD]
  | inr D=>
    obtain ⟨n,β,hβ0,hβ1,hβ⟩:=hRep
    have hInner:D.endId≠none:=hClass.1
    obtain ⟨e,he⟩:∃e:Fin p,D.endId=some e:=by
      cases h:D.endId with
      | none=>exact False.elim (hInner h)
      | some i=>exact ⟨i,rfl⟩
    let f:=fun t:ℝ=>(actualProperPath β).extend t-(n:ℂ)
    have fm:MapsTo f Ipar (S (h D.endId)):=by
      intro t ht
      have hh:=CanonicalIdeal.add_mem (β.interior ⟨t,ht.1.le,ht.2.le⟩ ht) (-n)
      change (actualProperPath β).extend t-(n:ℂ)∈_
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      change β.path ⟨t,ht.1.le,ht.2.le⟩-(n:ℂ)∈_
      simpa [sub_eq_add_neg] using hh
    have hEq:∀t∈Ipar,P D.endId (f t)=g t:=by
      intro t ht
      let u:I:=⟨t,ht.1.le,ht.2.le⟩
      have he:((actualProperPath β).extend t)=β.path u:=by rw [Path.extend_apply _ u.property];rfl
      change P D.endId ((actualProperPath β).extend t-(n:ℂ))=g t
      rw [he,sub_eq_add_neg,←Int.cast_neg,(H.af D.endId).per (β.interior u ht) (-n),hβ u ht,hLink u ht]
    obtain ⟨fd,fC⟩:=actual_AL_selected_lift_C1 (isOpen_S _) (H.af D.endId).diff
      (H.af D.endId).deriv_ne gd gdc
      ((actualProperPath β).continuous_extend.continuousOn.sub continuousOn_const) fm hEq
    let x:ℝ:=(β.path 0).re-n
    let y:ℝ:=(β.path 1).re-n
    have hγ:smoothCurve g gd.continuousOn=smoothCurve (P D.endId∘f)
        ((H.af D.endId).diff.continuousOn.comp fd.continuousOn fm):=
      smoothCurve_eqOn (fun t ht=>(hEq t ht).symm)
    have hx:x∈Ioo (paddedLo num r D.endId D.left) (paddedHi num r D.endId D.left):=by
      dsimp [x];exact ⟨by linarith [hβ0.1],by linarith [hβ0.2]⟩
    have hy:y∈Ioo (paddedLo num r D.endId D.right+D.turn) (paddedHi num r D.endId D.right+D.turn):=by
      dsimp [y];push_cast at hβ1;exact ⟨by linarith [hβ1.1],by linarith [hβ1.2]⟩
    have hlo:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
      dsimp [x,f];push_cast
      exact ((actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds).sub_const _
    have hEnd:β.path 1=((β.path 1).re:ℂ):=by apply Complex.ext <;> simp [β.finish.2]
    have hhi:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
      dsimp [y,f];push_cast;rw [←hEnd]
      exact ((actual_AL_terminal_strip_limit β).mono_right nhdsWithin_le_nhds).sub_const _
    refine Or.inr ⟨e,D.left,D,he,rfl,hClass.2,hLight,
      ⟨f,fd,fm,hγ,⟨x,hx,hlo⟩,y,hy,hhi⟩,δ,?_,?_⟩
    · exact ⟨n,β,hβ0,hβ1,hβ⟩
    · intro t ht
      rw [hLink t ht]
      rfl


end GeneralMultibrot.ActualALMeasuredSelection
