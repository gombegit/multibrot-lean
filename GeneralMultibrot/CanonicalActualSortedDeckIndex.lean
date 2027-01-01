/-
Private all-degree Multibrot AL6.2. The exact marked real
interval labels in a strictly sorted complete one-turn
physical ray portrait are unique under integer deck
translation. This converts actual common-cover side
coincidence into the original label/turn equalities,
not merely equality of abstract ideal intervals.
-/
module
public import GeneralMultibrot.CanonicalActualWideClassDeckIdentity

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualWideClassDeckIdentity
noncomputable section
namespace GeneralMultibrot.CanonicalActualSortedDeckIndex

/-- Strict monotonicity on the actual finite sorted list,
including the final one-turn endpoint. -/
theorem actual_sorted_mark_strict {m:ℕ}(r:ℕ→ℝ)(hlt:∀j<m,r j<r (j+1))
    {i j:ℕ}(hj:j≤m)(hij:i<j):r i<r j:=by
  induction j generalizing i with
  | zero=>omega
  | succ j ih=>
    by_cases e:i=j
    · simpa [e] using hlt j (by omega)
    · exact (ih (by omega) (by omega)).trans (hlt j (by omega))

/-- The starting real marked endpoint of a true translated
actual side has uniquely determined side index and integer
turn (using only the actual sorted one-turn normalization).
-/
theorem actual_sorted_mark_and_turn_unique {m:ℕ}(r:ℕ→ℝ)
    (hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1)
    {i j:Fin m}{n k:ℤ}(he:r i+n=r j+k):
    i=j∧n=k:=by
  have l₁:r 0≤r i:=by
    by_cases hi:i.val=0
    · simpa [hi]
    · exact (actual_sorted_mark_strict r hlt i.isLt.le (Nat.pos_of_ne_zero hi)).le
  have l₂:r 0≤r j:=by
    by_cases hj:j.val=0
    · simpa [hj]
    · exact (actual_sorted_mark_strict r hlt j.isLt.le (Nat.pos_of_ne_zero hj)).le
  have h₁:r i<r 0+1:=by rw [←hper];exact actual_sorted_mark_strict r hlt le_rfl i.isLt
  have h₂:r j<r 0+1:=by rw [←hper];exact actual_sorted_mark_strict r hlt le_rfl j.isLt
  have hn:(-1:ℝ)<(n:ℝ)-(k:ℝ):=by linarith
  have hk:(n:ℝ)-(k:ℝ)<1:=by linarith
  have hn':-1<n-k:=by exact_mod_cast hn
  have hk':n-k<1:=by exact_mod_cast hk
  have hnk:n=k:=by omega
  have hij:r i=r j:=by rw [hnk] at he;linarith
  refine ⟨?_,hnk⟩
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hij'|h|hij'
  · exact False.elim ((actual_sorted_mark_strict r hlt j.isLt.le hij').ne hij)
  · exact h
  · exact False.elim ((actual_sorted_mark_strict r hlt i.isLt.le hij').ne hij.symm)

/-- Same actual translated ordinary interval after a true
comparison deck means exactly the same sorted mark side,
with offset adjusted by precisely the actual deck index.
-/
theorem actual_sorted_side_deck_unique {m:ℕ}(r:ℕ→ℝ)
    (hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1)
    {i j:Fin m}{n k a:ℤ}(he:r i+n+a=r j+k):
    i=j∧n+a=k:=by
  apply actual_sorted_mark_and_turn_unique r hlt hper
  push_cast
  linarith

end GeneralMultibrot.CanonicalActualSortedDeckIndex
