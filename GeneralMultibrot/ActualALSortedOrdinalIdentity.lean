/- A newly continuous, strictly ordered contact census is exactly
the existing physical sorted raw ordinal census whenever their ranges
are the same. The equality is ordinal by ordinal, not up to a
permutation of raw contact times. -/
module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.ActualALSortedOrdinalIdentity
theorem actual_sorted_ordinal_identity {n m:ℕ}(f:Fin n→ℝ)(g:Fin m→ℝ)
    (hf:StrictMono f)(hg:StrictMono g)(hRange:range f=range g):
    ∃he:n=m,∀i:Fin n,f i=g (Fin.cast he i):=by
  have hCard:Fintype.card (Fin n)=Fintype.card (Fin m):=
    Fintype.card_congr ((Equiv.ofInjective f hf.injective).trans
      ((Equiv.cast (congrArg (fun s : Set ℝ => ↥s) hRange)).trans (Equiv.ofInjective g hg.injective).symm))
  have he:n=m:=by simpa using hCard
  subst m
  have heq:f=g:=(hf.range_inj_of_wellFoundedLT hg).1 hRange
  exact ⟨rfl,fun i=>congrFun heq i⟩
end GeneralMultibrot.ActualALSortedOrdinalIdentity
