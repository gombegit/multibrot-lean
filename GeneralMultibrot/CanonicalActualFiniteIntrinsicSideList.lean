/-
Private general-degree Multibrot AL5.2/6.1. Form the single
finite class list of ALL genuinely intrinsic-wide nontrivial
and same-flower marked side classes in the chosen global
surface. The actual two deck displacements define an
equivalence relation; the finite bound follows by applying
the checked geometry to an arbitrary finite list of distinct
classes, not by truncating winding beforehand.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicWideClassCount
public import GeneralMultibrot.CanonicalActualIntrinsicPeripheralCount
public import GeneralMultibrot.CanonicalActualIntrinsicHPToSide

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicWideClassCount
open GeneralMultibrot.CanonicalActualIntrinsicPeripheralCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
set_option maxHeartbeats 2400000

variable {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}

theorem side_equiv_refl (x:SideDatum P h b):x.Equiv x:=by
  exact ⟨rfl,rfl,rfl,rfl,0,0,add_zero _,add_zero _,by simp⟩

theorem side_equiv_symm {x y:SideDatum P h b}(e:x.Equiv y):y.Equiv x:=by
  obtain ⟨he,hf,hl,hr,n,m,hn,hm,hT⟩:=e
  refine ⟨he.symm,hf.symm,hl.symm,hr.symm,-n,-m,by omega,by omega,?_⟩
  intro z hz
  have e:=hT (z+(-n:ℤ)) (CanonicalIdeal.add_mem (by rw [he];exact hz) (-n))
  push_cast at e ⊢
  rw [neg_add_cancel_right] at e
  rw [e];ring

theorem side_equiv_trans {x y z:SideDatum P h b}(e:x.Equiv y)(f:y.Equiv z):x.Equiv z:=by
  obtain ⟨he,hf,hl,hr,n,m,hn,hm,hT⟩:=e
  obtain ⟨ke,kf,kl,kr,n',m',hn',hm',kT⟩:=f
  refine ⟨he.trans ke,hf.trans kf,hl.trans kl,hr.trans kr,n+n',m+m',by omega,by omega,?_⟩
  intro w hw
  have e:=kT (w+n) (CanonicalIdeal.add_mem (by rw [←he];exact hw) n)
  push_cast
  rw [←add_assoc,e,hT w hw];ring

def actualSideSetoid (P:ι→ℂ→ℂ)(h:ι→ℝ)(b:ℕ):Setoid (SideDatum P h b):=
  ⟨SideDatum.Equiv,side_equiv_refl,side_equiv_symm,side_equiv_trans⟩

/-- Complete finite set from a bound on every finite family of
distinct actual elements. Importantly, no initial finite cutoff. -/
theorem actual_list_of_all_bounded_distinct {α:Type*}(S:Set α)(B:ℕ)
    (h:∀n,∀f:Fin n→S,Injective f→n≤B):
    ∃K:Finset α,(K:Set α)=S∧K.card≤B:=by
  classical
  have hFinite:S.Finite:=by
    by_contra hn
    have hInf:S.Infinite:=hn
    let f:Fin (B+1)→S:=fun i=>(Set.Infinite.natEmbedding S hInf) i.val
    have hf:Injective f:=fun i j e=>Fin.ext ((Set.Infinite.natEmbedding S hInf).injective e)
    have hb:=h (B+1) f hf
    omega
  letI:Fintype S:=hFinite.fintype
  let K:=hFinite.toFinset
  have hcard:K.card=Fintype.card S:=by
    rw [show K=hFinite.toFinset from rfl]
    exact hFinite.card_toFinset
  refine ⟨K,by simp [K],?_⟩
  rw [hcard]
  exact h _ (Fintype.equivFin S).symm (Fintype.equivFin S).symm.injective

/-- True intrinsic-wide oriented nontrivial marked side classes
for this one actual boundary partition. -/
def IntrinsicWideClassSet (l u:ι→Fin b→ℝ):Set (Quotient (actualSideSetoid P h b)):=
  {c|∃D:SideDatum P h b,Quotient.mk _ D=c∧∃W F,4<W∧ActualSideRectangle D.arc
    (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)
    (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx) W F}

/-- One actual complete nontrivial wide class list, not only a
bound on an arbitrary previously supplied finite list. -/
theorem actual_complete_intrinsic_wide_class_list {Y:Set ℂ}{N:ι→Filter ℂ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)(M:∀i,MarkedFlower H (A i))
    (complete:∀a:Arc P h,2<a.wid→∃i,a.Eqv (A i))
    (l u:ι→Fin b→ℝ)(hlen:∀e j,u e j-l e j≤1):
    ∃K:Finset (Quotient (actualSideSetoid P h b)),(K:Set _)=IntrinsicWideClassSet (P:=P) (h:=h) l u∧
      K.card≤9*m*b^2:=by
  apply actual_list_of_all_bounded_distinct _ (9*m*b^2)
  intro n f hf
  have hRep(j:Fin n):∃D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=(f j).val∧
      ∃W F,4<W∧ActualSideRectangle D.arc
        (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)
        (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx) W F:=(f j).2
  choose D hD hRect using hRep
  have hNe:∀i j,i≠j→¬(D i).Equiv (D j):=by
    intro i j hij he
    have same:Quotient.mk (actualSideSetoid P h b) (D i)=Quotient.mk _ (D j):=Quotient.sound he
    rw [hD i,hD j] at same
    exact hij (hf (Subtype.ext same))
  exact actual_intrinsic_wide_classes_bound H A M complete l u hlen D hNe hRect

/-- Exact genuinely wide FULL marked HP rectangle classes. The
prior structural list used actual strip rectangles; here the
predicate is the actual full intrinsic width itself, as needed
for the checked cross-surface width comparison and invariant
side-class pruning. -/
def IntrinsicWideHPClassSet (l u:ι→Fin b→ℝ):Set (Quotient (actualSideSetoid P h b)):=
  {c|∃D:SideDatum P h b,Quotient.mk _ D=c∧
    ∃(r:ℝ→ℝ)(W:ℝ)(F G:ℂ→ℂ),5<W∧
      (∀x:ℝ,Tendsto D.arc.T' (𝓝[S (h D.arc.f)] (x:ℂ)) (𝓝[S (h D.arc.e)] ((r x:ℂ)+h D.arc.e*I)))∧
      FullMarkedHPRectangle W
        (lowerMark (h D.arc.e) '' Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
        (farMark (h D.arc.e) r '' Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx)) F G}

/-- Entire actual intrinsically-wide HP class set in one fixed
global surface; actual full marked width monotonicity yields
membership in this very set, not a different chosen list. -/
theorem actual_complete_intrinsic_HP_wide_class_list {Y:Set ℂ}{N:ι→Filter ℂ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)(M:∀i,MarkedFlower H (A i))
    (complete:∀a:Arc P h,2<a.wid→∃i,a.Eqv (A i))
    (l u:ι→Fin b→ℝ)(hlen:∀e j,u e j-l e j≤1):
    ∃K:Finset (Quotient (actualSideSetoid P h b)),(K:Set _)=IntrinsicWideHPClassSet (P:=P) (h:=h) l u∧
      K.card≤9*m*b^2:=by
  apply actual_list_of_all_bounded_distinct _ (9*m*b^2)
  intro n f hf
  have hRep(j:Fin n):∃D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=(f j).val∧
      ∃W F,4<W∧ActualSideRectangle D.arc
        (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)
        (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx) W F:=by
    obtain ⟨D,hD,r,W,F,G,hW,hr,R⟩:=(f j).2
    have hmid:W/2∈Ioo 0 W:=⟨by linarith,by linarith⟩
    obtain ⟨_,⟨x,hx,_⟩,_⟩:=R.rect.start _ hmid
    obtain ⟨_,⟨y,hy,_⟩,_⟩:=R.rect.fin _ hmid
    have hl:l D.arc.e D.left+D.lx<u D.arc.e D.left+D.lx:=hx.1.trans hx.2
    have hr':l D.arc.f D.right+D.rx<u D.arc.f D.right+D.rx:=hy.1.trans hy.2
    exact ⟨D,hD,W,sl (h D.arc.e)∘F,by linarith,
      GeneralMultibrot.CanonicalActualIntrinsicHPToSide.actual_intrinsic_HP_to_opposite_side H D.arc
        hl hr' hr R.rect⟩
  choose D hD hRect using hRep
  have hNe:∀i j,i≠j→¬(D i).Equiv (D j):=by
    intro i j hij he
    have same:Quotient.mk (actualSideSetoid P h b) (D i)=Quotient.mk _ (D j):=Quotient.sound he
    rw [hD i,hD j] at same
    exact hij (hf (Subtype.ext same))
  exact actual_intrinsic_wide_classes_bound H A M complete l u hlen D hNe hRect

/-- True normalized same-flower wide marked classes. These
retain the relative deck turn explicitly. -/
def IntrinsicWidePeripheralSet (h:ι→ℝ)(l u:ι→Fin b→ℝ):Set (PeripheralDatum ι b):=
  {D|∃W F G,5<W∧FullMarkedHPRectangle W
    (lowerMark (h D.endId) '' Ioo (l D.endId D.left) (u D.endId D.left))
    (lowerMark (h D.endId) '' Ioo (l D.endId D.right+D.turn) (u D.endId D.right+D.turn)) F G}

/-- Entire normalized same-flower intrinsic-wide class list. -/
theorem actual_complete_intrinsic_peripheral_list [Fintype ι]
    (hh:∀e,0<h e)(l u:ι→Fin b→ℝ)(base:ι→ℝ)
    (hl:∀e i,base e≤l e i)(hu:∀e i,u e i≤base e+1):
    ∃K:Finset (PeripheralDatum ι b),(K:Set _)=IntrinsicWidePeripheralSet h l u∧K.card≤3*Fintype.card ι*b^2:=by
  apply actual_list_of_all_bounded_distinct _ (3*Fintype.card ι*b^2)
  intro n f hf
  have hD:Injective (fun i:Fin n=>(f i).val):=fun j k he=>hf (Subtype.ext he)
  apply actual_intrinsic_wide_peripheral_count hh l u base hl hu _ hD
  intro j
  obtain ⟨W,F,G,hW,R⟩:=(f j).2
  exact ⟨W,F,G,by linarith,R.rect⟩

end GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
