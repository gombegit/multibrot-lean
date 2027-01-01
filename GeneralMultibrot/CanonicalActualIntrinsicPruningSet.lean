/-
Private general-degree Multibrot AL6.1. A single complete finite
class set in the same actual physical diagram, including both
orientations of every true canonical flower and the complete
real peripheral winding classes. Padded zero-length inactive
side slots cannot contribute a positive intrinsic rectangle.
-/
module
public import GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
public import GeneralMultibrot.CanonicalFullSuccessorPruning
public import GeneralMultibrot.CanonicalAreaG

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicPruningSet
set_option maxHeartbeats 2400000

variable {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}

abbrev IntrinsicClass (P:ι→ℂ→ℂ)(h:ι→ℝ)(b:ℕ):=
  Sum (Quotient (actualSideSetoid P h b)) (PeripheralDatum ι b)

/-- Exact intrinsic width semantics for BOTH mutually exclusive
types of true side class in one chosen actual end system. -/
def ActualGlobalIntrinsicWide (l u:ι→Fin b→ℝ):Set (IntrinsicClass P h b):=
  Sum.inl '' IntrinsicWideHPClassSet (P:=P) (h:=h) l u ∪
  Sum.inr '' IntrinsicWidePeripheralSet h l u

/-- The ENTIRE actual set of intrinsic-wide marked side classes
is finite, with an absolute count linear in the actual full
unoriented canonical list and number of true ends. -/
theorem actual_global_intrinsic_side_list [Fintype ι] {Y:Set ℂ}{N:ι→Filter ℂ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)
    (complete:∀a:Arc P h,2<a.wid→∃j,a.Rel H.pos (A j))
    (l u:ι→Fin b→ℝ)(base:ι→ℝ)(hl:∀e j,base e≤l e j)
    (hu:∀e j,u e j≤base e+1):
    ∃S:Finset (IntrinsicClass P h b),(S:Set _)=ActualGlobalIntrinsicWide (P:=P) (h:=h) l u∧
      S.card≤18*m*b^2+3*Fintype.card ι*b^2:=by
  classical
  let e:Fin (2*m)≃Fin m×Bool:=
    (finCongr (by simp [Fintype.card_prod,Nat.mul_comm])).trans (Fintype.equivFin (Fin m×Bool)).symm
  let B:Fin (2*m)→Arc P h:=fun j=>ori H.pos A (e j)
  let M:∀j,MarkedFlower H (B j):=fun j=>(exists_marked_flower H (B j)).some
  have hC:∀a:Arc P h,2<a.wid→∃j,a.Eqv (B j):=by
    intro a ha
    obtain ⟨j,hj|hj⟩:=complete a ha
    · refine ⟨e.symm (j,true),?_⟩
      simpa [B,ori] using hj
    · refine ⟨e.symm (j,false),?_⟩
      simpa [B,ori] using hj
  have hlen:∀e j,u e j-l e j≤1:=fun e j=>by linarith [hl e j,hu e j]
  obtain ⟨S,hS,hs⟩:=actual_complete_intrinsic_HP_wide_class_list H B M hC l u hlen
  obtain ⟨T,hT,ht⟩:=actual_complete_intrinsic_peripheral_list H.pos l u base hl hu
  refine ⟨S.disjSum T,?_,?_⟩
  · ext x
    cases x <;> simp [ActualGlobalIntrinsicWide,←hS,←hT]
  · rw [Finset.card_disjSum]
    calc
      _ ≤ 9*(2*m)*b^2+3*Fintype.card ι*b^2:=Nat.add_le_add hs ht
      _ = _:=by ring

/-- Exact finite pruning on this actual intrinsic-wide set,
and no previously truncated winding list. The sole remaining
semantic input is the genuine all-piece physical realization
relation (proved separately from actual finite-gap transport).
-/
theorem actual_intrinsic_prune_complete [Fintype ι] {Y:Set ℂ}{N:ι→Filter ℂ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)
    (complete:∀a:Arc P h,2<a.wid→∃j,a.Rel H.pos (A j))
    (l u:ι→Fin b→ℝ)(base:ι→ℝ)(hl:∀e j,base e≤l e j)
    (hu:∀e j,u e j≤base e+1)
    (Realizes:IntrinsicClass P h b→Finset (IntrinsicClass P h b)→Prop)
    (n:ℕ)(X:ℕ→Finset (IntrinsicClass P h b))
    (hX:∀t≤n,∀x∈X t,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u)
    (hNext:∀t<n,∀x∈X t,∃T⊆X (t+1),Realizes x T):
    ∃S:Finset (IntrinsicClass P h b),
      (∀x∈S,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u)∧
      (∀x∈S,∃T⊆S,Realizes x T)∧
      ∀t,t+(18*m*b^2+3*Fintype.card ι*b^2)≤n→X t⊆S:=by
  classical
  obtain ⟨K,hK,hcard⟩:=actual_global_intrinsic_side_list H A complete l u base hl hu
  have hSub(t:ℕ)(ht:t≤n):X t⊆K:=fun x hx=>by
    change x∈(K:Set _)
    rw [hK]
    exact hX t ht x hx
  obtain ⟨S,hS,hI,hEarly⟩:=all_early_pieces_in_full_invariant Realizes K n X hSub hNext
  refine ⟨S,fun x hx=>?_,hI,fun t ht=>hEarly t (by omega)⟩
  rw [←hK]
  exact hS hx

/-- Remove precisely the classes excluded by the actual geometry:
side-trivial returns, hops, unused padding slots and any unmarked
orientation. The finite class set is still the EXACT complete set
satisfying both the actual >5 intrinsic width and the supplied
genuine side-class condition, and no extra such class can persist
in the invariant set. -/
theorem actual_allowed_intrinsic_pruning [Fintype ι] {Y:Set ℂ}{N:ι→Filter ℂ}
    (H:Sys Y N P h){m:ℕ}(A:Fin m→Arc P h)
    (complete:∀a:Arc P h,2<a.wid→∃j,a.Rel H.pos (A j))
    (l u:ι→Fin b→ℝ)(base:ι→ℝ)(hl:∀e j,base e≤l e j)
    (hu:∀e j,u e j≤base e+1)
    (Allowed:IntrinsicClass P h b→Prop)
    (Realizes:IntrinsicClass P h b→Finset (IntrinsicClass P h b)→Prop)
    (n:ℕ)(X:ℕ→Finset (IntrinsicClass P h b))
    (hX:∀t≤n,∀x∈X t,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u∧Allowed x)
    (hNext:∀t<n,∀x∈X t,∃T⊆X (t+1),Realizes x T):
    ∃S:Finset (IntrinsicClass P h b),
      (∀x∈S,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u∧Allowed x)∧
      (∀x∈S,∃T⊆S,Realizes x T)∧
      ∀t,t+(18*m*b^2+3*Fintype.card ι*b^2)≤n→X t⊆S:=by
  classical
  obtain ⟨K,hK,hcard⟩:=actual_global_intrinsic_side_list H A complete l u base hl hu
  let L:=K.filter Allowed
  have hL:L.card≤K.card:=Finset.card_filter_le _ _
  have hSub(t:ℕ)(ht:t≤n):X t⊆L:=by
    intro x hx
    obtain ⟨hw,hAllow⟩:=hX t ht x hx
    apply Finset.mem_filter.mpr
    refine ⟨?_,hAllow⟩
    change x∈(K:Set _)
    rwa [hK]
  obtain ⟨S,hS,hI,hEarly⟩:=all_early_pieces_in_full_invariant Realizes L n X hSub hNext
  refine ⟨S,fun x hx=>?_,hI,fun t ht=>hEarly t (by omega)⟩
  obtain ⟨hKx,hAx⟩:=Finset.mem_filter.mp (hS hx)
  exact ⟨by rw [←hK];exact hKx,hAx⟩

end GeneralMultibrot.CanonicalActualIntrinsicPruningSet
