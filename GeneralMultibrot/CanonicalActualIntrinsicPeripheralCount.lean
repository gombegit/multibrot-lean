/-
Private general-degree Multibrot AL5.2. Intrinsically wide
same-flower proper marked side classes cannot make a whole extra
turn: the original marked ideal intervals and their genuine
peripheral deck translate then strictly interlace, contradicting
the actual linked quadrilateral product bound. This avoids the
incorrect inference that intrinsic width is lower bounded by
physical projected family width.
-/
module
public import GeneralMultibrot.CanonicalWideSimultaneous
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity
public import GeneralMultibrot.CanonicalPeripheralClassCount

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicPeripheralCount
set_option maxHeartbeats 1800000

/-- A positive real dilation in the actual HP coordinate preserves
the same marked rectangle width, and scales both actual endpoints. -/
theorem actual_marked_HP_dilation {W scl:ℝ}(hscl:0<scl){A B:Set ℝ}{F G:ℂ→ℂ}
    (R:MarkedHPRectangle W A B F G):
    MarkedHPRectangle W ((scl*·) '' A) ((scl*·) '' B) (fun z=>(scl:ℂ)*F z) (fun z=>G (z/(scl:ℂ))):=by
  have hn:(scl:ℂ)≠0:=ofReal_ne_zero.mpr hscl.ne'
  have hm:MapsTo (fun z:ℂ=>(scl:ℂ)*z) upperHP upperHP:=by
    intro z hz
    change 0<((scl:ℂ)*z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hscl hz
  have hd:MapsTo (fun z:ℂ=>z/(scl:ℂ)) upperHP upperHP:=by
    intro z hz
    change 0<(z/(scl:ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos hz hscl
  refine ⟨R.pos,R.d.const_mul _,R.d'.comp (by fun_prop) hd,hm.comp R.m,R.m'.comp hd,?_,?_,?_,?_⟩
  · intro z hz
    rw [show (scl:ℂ)*F z/(scl:ℂ)=F z by field_simp]
    exact R.l z hz
  · intro w hw
    rw [R.r _ (hd hw)]
    field_simp
  · intro s hs
    obtain ⟨x,hx,hxL⟩:=R.start s hs
    exact ⟨scl*x,mem_image_of_mem _ hx,by simpa only [ofReal_mul] using hxL.const_mul (scl:ℂ)⟩
  · intro s hs
    obtain ⟨x,hx,hxL⟩:=R.fin s hs
    exact ⟨scl*x,mem_image_of_mem _ hx,by simpa only [ofReal_mul] using hxL.const_mul (scl:ℂ)⟩

lemma actual_lower_mark_deck_shift {h:ℝ}(x:ℝ):
    lowerMark h 1*lowerMark h x=lowerMark h (x+1):=by
  simp only [lowerMark,←Real.exp_add]
  congr 1
  ring

/-- Two exact same-end marked ideal intervals whose deck translate
interlaces with the original cannot have rectangle width>1. -/
theorem actual_intrinsic_same_end_shift_bound {h W:ℝ}(hh:0<h)
    {A B:Set ℝ}{F G:ℂ→ℂ}
    (R:MarkedHPRectangle W (lowerMark h '' A) (lowerMark h '' B) F G)
    (hOrder:∀x∈A,∀y∈B,∀u∈A,∀v∈B,x<u+1∧u+1<y∧y<v+1):
    W*W≤1:=by
  let scl:=lowerMark h 1
  have hp:0<scl:=Real.exp_pos _
  have K:=actual_marked_HP_dilation hp R
  apply actual_linked_rectangle_width R K
  intro a ha b hb c hc d hd
  obtain ⟨x,hx,rfl⟩:=ha
  obtain ⟨y,hy,rfl⟩:=hb
  obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩:=hc
  obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩:=hd
  have hO:=hOrder x hx y hy u hu v hv
  simp only [scl,actual_lower_mark_deck_shift]
  exact ⟨lowerMark_mono hh hO.1,lowerMark_mono hh hO.2.1,
    fun e=>not_le_of_gt (lowerMark_mono hh hO.2.2) e.2⟩

/-- Any true normalized intrinsic-wide same-end rectangle has
relative deck turn among -1,0,+1. Both actual winding signs are
included, no assumption on physical family width is needed. -/
theorem actual_intrinsic_wide_peripheral_turn {h W l u c d base:ℝ}{n:ℤ}(hh:0<h)
    (hl:base≤l)(hu:u≤base+1)(hc:base≤c)(hd:d≤base+1)
    {F G:ℂ→ℂ}
    (R:MarkedHPRectangle W (lowerMark h '' Ioo l u) (lowerMark h '' Ioo (c+n) (d+n)) F G)
    (hW:1<W):-1≤n∧n≤1:=by
  by_contra! hfar
  have hn:n< -1∨1<n:=by omega
  have hSq:W*W≤1:=by
    rcases hn with hn|hn
    · have hn':(n:ℝ)≤ -2:=by exact_mod_cast (show n≤ -2 by omega)
      apply actual_intrinsic_same_end_shift_bound hh R.reverse
      intro x hx y hy x' hx' y' hy'
      exact ⟨by linarith [hx.2,hx'.1],by linarith [hx'.2,hy.1],by linarith [hy.2,hy'.1]⟩
    · have hn':(2:ℝ)≤n:=by exact_mod_cast (show 2≤n by omega)
      apply actual_intrinsic_same_end_shift_bound hh R
      intro x hx y hy x' hx' y' hy'
      exact ⟨by linarith [hx.2,hx'.1],by linarith [hx'.2,hy.1],by linarith [hy.2,hy'.1]⟩
  nlinarith [mul_pos (sub_pos.mpr hW) (sub_pos.mpr hW)]

/-- Intrinsic-wide same-end classes, not projected-wide families,
have a finite bound in the exact normalized ordinary deck data. -/
theorem actual_intrinsic_wide_peripheral_count {ι:Type*}[Fintype ι]{h:ι→ℝ}
    (hh:∀e,0<h e){b n:ℕ}(l u:ι→Fin b→ℝ)(base:ι→ℝ)
    (hl:∀e i,base e≤l e i)(hu:∀e i,u e i≤base e+1)
    (D:Fin n→PeripheralDatum ι b)(hi:Injective D)
    (rect:∀j,∃W F G,1<W∧MarkedHPRectangle W
      (lowerMark (h (D j).endId) '' Ioo (l (D j).endId (D j).left) (u (D j).endId (D j).left))
      (lowerMark (h (D j).endId) '' Ioo (l (D j).endId (D j).right+(D j).turn) (u (D j).endId (D j).right+(D j).turn)) F G):
    n≤3*Fintype.card ι*b^2:=by
  have ht:∀j,-1≤(D j).turn∧(D j).turn≤1:=by
    intro j
    obtain ⟨W,F,G,hW,R⟩:=rect j
    exact actual_intrinsic_wide_peripheral_turn (hh _) (hl _ _) (hu _ _) (hl _ _) (hu _ _) R hW
  let F:Fin n→ι×Fin b×Fin b×Fin 3:=fun j=>
    ⟨(D j).endId,(D j).left,(D j).right,⟨((D j).turn+1).toNat,by have e:=ht j;omega⟩⟩
  have hF:Injective F:=by
    intro j k he
    have e0:(D j).endId=(D k).endId:=congrArg (fun z:ι×Fin b×Fin b×Fin 3=>z.1) he
    have e1:(D j).left=(D k).left:=congrArg (fun z:ι×Fin b×Fin b×Fin 3=>z.2.1) he
    have e2:(D j).right=(D k).right:=congrArg (fun z:ι×Fin b×Fin b×Fin 3=>z.2.2.1) he
    have e3:((D j).turn+1).toNat=((D k).turn+1).toNat:=congrArg (fun z:ι×Fin b×Fin b×Fin 3=>z.2.2.2.val) he
    have e4:=ht j
    have e5:=ht k
    have et:(D j).turn=(D k).turn:=by omega
    apply hi
    cases dj:D j
    cases dk:D k
    simp_all
  have hcard:=Fintype.card_le_of_injective F hF
  simpa [Fintype.card_prod,pow_two,mul_comm,mul_left_comm,mul_assoc] using hcard

end GeneralMultibrot.CanonicalActualIntrinsicPeripheralCount
