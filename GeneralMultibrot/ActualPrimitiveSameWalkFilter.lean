/- Source-only finite structural lemma for same-walk coarsening.
Once the two UNPRUNED center block lists are pointwise Hom, deleting
trivial blocks preserves equality of length, order and same marked
proper class. No proof of nontriviality at the coarser level is needed
in the previous unpruned comparison. -/
module
public import GeneralMultibrot.ActualPrimitiveCoarseSameClass
public import Mathlib.Data.List.OfFn
@[expose] public section
noncomputable section
open Set Function Topology unitInterval
open scoped Classical
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCoarseSameClass
namespace GeneralMultibrot.ActualPrimitiveSameWalkFilter
variable {X:Type*}[TopologicalSpace X](K:Set X)
theorem actual_hom_triv_iff{a b:C(I,X)}(h:Hom K a b):Trivial K a↔Trivial K b:=
  ⟨triv_congr h.symm,triv_congr h⟩
theorem actual_same_filtered_list {L L':List C(I,X)}(h:List.Forall₂ (Hom K) L L'):
    List.Forall₂ (Hom K)
      (L.filter (fun a=>decide (¬Trivial K a))) (L'.filter (fun a=>decide (¬Trivial K a))):=by
  induction h with
  | nil=>exact List.Forall₂.nil
  | @cons a b L L' hab hl ih=>
    have he:¬Trivial K a↔¬Trivial K b:=not_congr (actual_hom_triv_iff K hab)
    by_cases h:¬Trivial K a
    · have hb:¬Trivial K b:=he.1 h
      simp only[List.filter_cons,decide_eq_true h,decide_eq_true hb,if_true]
      exact List.Forall₂.cons hab ih
    · have hb:¬¬Trivial K b:=fun hb=>h (he.2 hb)
      simp only[List.filter_cons,decide_eq_false h,decide_eq_false hb,if_false]
      exact ih
theorem actual_same_raw_index_list {r q:ℕ}(f g:Fin q→C(I,X))(ix:Fin r→Fin q)
    (h:∀i,Hom K (f i) (g i)):
    List.Forall₂ (Hom K) (List.ofFn (f∘ix)) (List.ofFn (g∘ix)):=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw[List.ofFn_succ,List.ofFn_succ]
    exact List.Forall₂.cons (h (ix 0)) (ih (ix∘Fin.succ))

theorem actual_forall₂_ofFn{n n':ℕ}(hn:n=n')
    (f:Fin n→C(I,X))(g:Fin n'→C(I,X))
    (h:∀j:Fin n,Hom K (f j) (g (Fin.cast hn j))):
    List.Forall₂ (Hom K) (List.ofFn f) (List.ofFn g):=by
  subst n'
  induction n with
  | zero=>simp
  | succ n ih=>
    rw[List.ofFn_succ,List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (f∘Fin.succ) (g∘Fin.succ) (fun j=>h j.succ))

variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(Old:Set ι)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
variable {q r:ℕ}(f g:Fin q→C(I,ℂ))(ix:Fin r→Fin q)
variable (hFine:∀i,Hom (fineCore E) (f i) (g i))
include hB hD hFine in
/-- For literally the same top-position sublist, the two actual
physical fillings give the same coarse class, including if that
class is trivial. This is prior to any retained filtering. -/
theorem actual_same_coarse_from_top {a a' c c':C(I,ℂ)}
    (hC:Conc (newCore E Old) (List.ofFn (f∘ix)) c)
    (hH:Hom (oldCore E Old) c a)
    (hC':Conc (newCore E Old) (List.ofFn (g∘ix)) c')
    (hH':Hom (oldCore E Old) c' a'):
    Hom (oldCore E Old) a a':=
  actual_coarse_same_class E B Old hB hD hC hH hC' hH' (actual_same_raw_index_list (fineCore E) f g ix hFine)
end GeneralMultibrot.ActualPrimitiveSameWalkFilter
