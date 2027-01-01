/- Actual light paths are classified by their true complete global
intrinsic marked class, not by an assumed local numerical test.
True omitted flowers, retained flower deck shifts, and peripheral
nonhop class uniqueness exhaust the smooth marked cases.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALLightTrueRectangles
public import GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualLightSideWidth GeneralMultibrot.CanonicalActualSelectedGapIntervals
open GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000
local notation "Ipar"=>Ioo (0:ℝ) 1
variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)

theorem actual_AL_marked_smooth_deck_shift {a b:Arc P h}
    (he:a.e=b.e)(hf:a.f=b.f){n m:ℤ}
    (hSq:∀z∈S (h a.e),b.T (z+n)=a.T z+m)
    {l u l' u':ℝ}{γ:Curve Ipar ℂ}
    (hγ:SmoothMarkedSide (H:=H) a l u l' u' γ):
    SmoothMarkedSide (H:=H) b (l+n) (u+n) (l'+m) (u'+m) γ:=by
  obtain ⟨f,fd,fm,hEq,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩:=hγ
  let g:=fun t:ℝ=>f t+n
  have gd:DifferentiableOn ℝ g Ipar:=fd.add_const _
  have gm:MapsTo g Ipar (S (h b.e)):=fun t ht=>he ▸ CanonicalIdeal.add_mem (fm ht) n
  have hγ':EqOn (P a.e∘f) (P b.e∘g) Ipar:=by
    intro t ht
    change P a.e (f t)=P b.e (f t+n)
    rw [←he,(H.af a.e).per (fm ht) n]
  have hL:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 ((x+n:ℝ):ℂ)):=by
    push_cast;exact hxL.add_const _
  have hR:Tendsto (b.T∘g) (𝓝[<] (1:ℝ)) (𝓝 ((y+m:ℝ):ℂ)):=by
    push_cast
    refine (hyL.add_const (m:ℂ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact (hSq _ (fm ht)).symm
  exact ⟨g,gd,gm,hEq.trans (smoothCurve_eqOn hγ'),
    ⟨x+n,⟨by linarith [hx.1],by linarith [hx.2]⟩,hL⟩,
    ⟨y+m,⟨by linarith [hy.1],by linarith [hy.2]⟩,hR⟩⟩

variable {b:ℕ}(l u:ι→Fin b→ℝ)

def ActualNontrivialLightPath (e:ι)(γ:Curve Ipar ℂ):Prop:=
  ∃D:SideDatum P h b,D.arc.e=e∧
    Sum.inl (Quotient.mk (actualSideSetoid P h b) D)∉ActualGlobalIntrinsicWide l u∧
    ∃(f:ℝ→ℂ)(fd:DifferentiableOn ℝ f Ipar)(fm:MapsTo f Ipar (S (h D.arc.e))),
      γ=smoothCurve (P D.arc.e∘f) ((H.af D.arc.e).diff.continuousOn.comp fd.continuousOn fm)∧
      ContinuousOn (deriv f) Ipar∧
      (∃x∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx),Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ)))∧
      (∃y∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx),Tendsto (D.arc.T∘f) (𝓝[<] 1) (𝓝 (y:ℂ)))

/-- The actual retained class codes encode the genuine two side
indices plus both turns, with exact nonwide membership. -/
def actualRetainedLightCode {m:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (i:ChosenEnd H A K e)(j k:Fin b×ℤ):Prop:=
  let a:=ori H.pos A i.val
  l a.e j.1<u a.e j.1∧l a.f k.1<u a.f k.1∧
    Sum.inl (Quotient.mk (actualSideSetoid P h b) ⟨a,j.1,k.1,j.2,k.2⟩)∉ActualGlobalIntrinsicWide l u

theorem actual_AL_nontrivial_light_dispatch {m:ℕ}
    (A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι){γ:Curve Ipar ℂ}
    (hγ:ActualNontrivialLightPath H l u e γ):
    OmittedFlowerPath H A K e γ∨
      ∃i:ChosenEnd H A K e,∃j k,actualRetainedLightCode H l u A K e i j k∧
        SmoothMarkedSide (H:=H) (ori H.pos A i.val)
        (l (ori H.pos A i.val).e j.1+j.2) (u (ori H.pos A i.val).e j.1+j.2)
        (l (ori H.pos A i.val).f k.1+k.2) (u (ori H.pos A i.val).f k.1+k.2) γ:=by
  classical
  obtain ⟨D,hD,hLight,f,fd,fm,hEq,hC,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩:=hγ
  by_cases ho:∀i:ChosenEnd H A K e,¬D.arc.Eqv (ori H.pos A i.val)
  · left
    have hh:=actual_omitted_flower_of_marked_piece H A K e D.arc hD ho fd fm hC hxL hyL
    rwa [←hEq] at hh
  · right
    push_neg at ho
    obtain ⟨i,he,hf,n,m',hSq⟩:=ho
    let a:=ori H.pos A i.val
    let D':SideDatum P h b:=⟨a,D.left,D.right,D.lx+n,D.rx+m'⟩
    have hClass:Quotient.mk (actualSideSetoid P h b) D=Quotient.mk _ D':=
      Quotient.sound ⟨he,hf,rfl,rfl,n,m',rfl,rfl,hSq⟩
    have hL:l a.e D.left<u a.e D.left:=by rw [←he];linarith [hx.1,hx.2]
    have hU:l a.f D.right<u a.f D.right:=by rw [←hf];linarith [hy.1,hy.2]
    have hRep:SmoothMarkedSide (H:=H) D.arc
        (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)
        (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx) γ:=
      ⟨f,fd,fm,hEq,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩
    have hShift:=actual_AL_marked_smooth_deck_shift H he hf hSq hRep
    refine ⟨i,(D.left,D.lx+n),(D.right,D.rx+m'),⟨hL,hU,?_⟩,?_⟩
    · change Sum.inl (Quotient.mk (actualSideSetoid P h b) D')∉ActualGlobalIntrinsicWide l u
      rwa [←hClass]
    · rw [he,hf] at hShift
      simpa only [Int.cast_add,add_assoc] using hShift

variable (num:ι→ℕ)(r:ι→ℕ→ℝ)

def ActualPeripheralLightPath (e:ι)(s:Fin b)(γ:Curve Ipar ℂ):Prop:=
  ∃D:PeripheralDatum ι b,D.endId=e∧D.left=s∧
    (paddedHi num r D.endId D.left<paddedLo num r D.endId D.right+D.turn∨
      paddedHi num r D.endId D.right+D.turn<paddedLo num r D.endId D.left)∧
    Sum.inr D∉ActualGlobalIntrinsicWide (P:=P) (h:=h) (paddedLo num r) (paddedHi num r)∧
    SmoothPeripheralSide H D.endId (paddedLo num r D.endId D.left) (paddedHi num r D.endId D.left)
      (paddedLo num r D.endId D.right) (paddedHi num r D.endId D.right) D.turn γ∧
    ∃δ:C(I,ℂ),
      actualIntrinsicPathRep (P:=P) (h:=h) (paddedLo num r) (paddedHi num r) (Sum.inr D) δ∧
      ∀(t:I)(ht:t∈Ioo (0:I) 1),δ t=γ.path ⟨(t:ℝ),⟨ht.1,ht.2⟩⟩

/-- Any smooth representation of the same literal completed
peripheral path gives its true intrinsic class. -/
theorem actual_AL_peripheral_smooth_rep (D:PeripheralDatum ι b)(γ:Curve Ipar ℂ)(δ:C(I,ℂ))
    (hγ:SmoothPeripheralSide H D.endId (paddedLo num r D.endId D.left) (paddedHi num r D.endId D.left)
      (paddedLo num r D.endId D.right) (paddedHi num r D.endId D.right) D.turn γ)
    (hLink:∀(t:I)(ht:t∈Ioo (0:I) 1),δ t=γ.path ⟨(t:ℝ),⟨ht.1,ht.2⟩⟩):
    actualIntrinsicPathRep (P:=P) (h:=h) (paddedLo num r) (paddedHi num r) (Sum.inr D) δ:=by
  obtain ⟨f,fd,fm,hEq,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩:=hγ
  obtain ⟨β,hβ0,hβ1,hβ⟩:=actual_complete_strip_path (e:=0) (f:=0) fd.continuousOn fm hxL hyL (by simp) (by simp)
  refine ⟨0,β,?_,?_,?_⟩
  · simpa [hβ0] using hx
  · simpa [hβ1] using hy
  · intro t ht
    rw [hβ t ht,hLink t ht,hEq]
    rfl

/-- True one-class light upper bound for EVERY realized peripheral
slice: exact class uniqueness identifies its original chosen code. -/
theorem actual_AL_peripheral_light_dispatch
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    (e:ι)(s j:Fin b)(n:ℤ)
    (hNon:({γ:Curve Ipar ℂ|ActualPeripheralLightPath H num r e s γ∧
      SmoothPeripheralSide H e (paddedLo num r e s) (paddedHi num r e s)
        (paddedLo num r e j) (paddedHi num r e j) n γ}).Nonempty):
    ∃W F G,W≤5∧FullMarkedHPRectangle W (lowerMark (h e) '' Ioo (paddedLo num r e s) (paddedHi num r e s))
      (lowerMark (h e) '' Ioo (paddedLo num r e j+n) (paddedHi num r e j+n)) F G:=by
  obtain ⟨γ,hγ,hπ⟩:=hNon
  obtain ⟨D,hDe,hDs,hSep,hLight,_,δ,hRep,hLink⟩:=hγ
  let E:PeripheralDatum ι b:=⟨e,s,j,n⟩
  have hRep':actualIntrinsicPathRep (P:=P) (h:=h) (paddedLo num r) (paddedHi num r) (Sum.inr E) δ:=
    actual_AL_peripheral_smooth_rep H num r E γ δ hπ hLink
  have he:D=E:=Sum.inr.inj (actual_intrinsic_rep_unique_sorted H num r hr hper δ hRep hRep')
  rw [he] at hSep hLight
  obtain ⟨f,fd,fm,hEq,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩:=hπ
  exact actual_AL_actual_peripheral_light_rectangle H (paddedLo num r) (paddedHi num r) E
    (hx.1.trans hx.2) (by linarith [hy.1,hy.2]) hSep hLight

/-- Actual complete per-side light family. The two retained and
peripheral small-family width inputs of the length-area theorem
are now derived from the true global class set. -/
theorem actual_AL_complete_light_side_width
    (hr:∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1))(hper:∀i,r i (num i)=r i 0+1)
    (hY:IsOpen Y){m p:ℕ}(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (hneq:∀i j,i≠j→¬(A i).Rel H.pos (A j))(hcard:K.card≤3*p)
    (hdef:1/h e-∑k∈K,incid A k e*(A k).ell≤53*p)(hh:h e≤1)
    (base:ι→ℝ)(hL:∀(i:ι)(j:Fin b),base i≤paddedLo num r i j)(hU:∀(i:ι)(j:Fin b),paddedHi num r i j≤base i+1)
    (s:Fin b)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,ActualNontrivialLightPath (b:=b) H (paddedLo (b:=b) num r) (paddedHi (b:=b) num r) e γ∨
      ActualPeripheralLightPath H num r e s γ):
    width volume Γ≤ENNReal.ofReal (65*p)+(15*(b:ℝ≥0∞)+1)+
      (6*(p:ℝ≥0∞))*(6+45*(b:ℝ≥0∞)^2):=by
  let l:=paddedLo (b:=b) num r
  let u:=paddedHi (b:=b) num r
  let Γper:Set (Curve Ipar ℂ):={γ|ActualPeripheralLightPath H num r e s γ}
  let code : ChosenEnd H A K e → (Fin b×ℤ) → (Fin b×ℤ) → Prop := actualRetainedLightCode H l u A K e
  apply actual_light_side_from_true_rectangle_widths H hY A K e hneq hcard hdef hh l u base hL hU s code Γ Γper
  · intro γ hγ
    rcases hΓ γ hγ with hn|hp
    · rcases actual_AL_nontrivial_light_dispatch H l u A K e hn with ho|hret
      · exact Or.inl ho
      · exact Or.inr (Or.inr hret)
    · exact Or.inr (Or.inl hp)
  · intro γ hγ
    obtain ⟨D,hD,hLeft,_,_,hπ,_⟩:=hγ
    exact ⟨D.right,D.turn,by simpa only [l,u,hD,hLeft] using hπ⟩
  · intro j n hNon
    exact actual_AL_peripheral_light_dispatch H num r hr hper e s j n hNon
  · intro i j k hσ
    let D:SideDatum P h b:=⟨ori H.pos A i.val,j.1,k.1,j.2,k.2⟩
    exact actual_AL_actual_nontrivial_light_rectangle H l u D hσ.1 hσ.2.1 hσ.2.2

end GeneralMultibrot.ActualALMeasuredSelection
