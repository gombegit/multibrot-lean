/-
SPDX-License-Identifier: Apache-2.0
Physical canonical arcs: split the complete measured diagram into
oriented horizontal support and its actual outer-vertical weights.
All incidence, deficit and vertical capacity equations are preserved.
The exact 3p support cap, when available, installs the source Arcs
record without discarding any positive class. Otherwise the same
bookkeeping retains all wide classes with a larger linear cap.
-/
module
public import GeneralMultibrot.PrimitiveCanonicalFullDiagram
public import GeneralMultibrot.PrimitiveQuantitative

@[expose] public section
open Set Function
open scoped Classical Finset BigOperators
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.PrimitiveActualArcBookkeeping
noncomputable section
set_option maxHeartbeats 3000000

variable {p m : ℕ} [NeZero p]
variable (e f : Fin m→Option (ZMod p)) (X : Fin m→ℝ)
def inner (k : Fin m) : Prop := (e k≠none∧f k≠none) ∧ 0<X k
abbrev Horizontal := {k : Fin m // inner e f X k}
abbrev Oriented := Horizontal e f X × Bool

def ends (a : Oriented e f X) : Option (ZMod p) := if a.2 then e a.1.val else f a.1.val
def source (a : Oriented e f X) : ZMod p := (ends e f X a).getD 0
def reverse (a : Oriented e f X) : Oriented e f X := (a.1,!a.2)
def target (a : Oriented e f X) : ZMod p := source e f X (reverse e f X a)
def weight (a : Oriented e f X) : ℝ := X a.1.val

def incidence (k : Fin m) (i : Option (ZMod p)) : ℝ :=
  (if e k=i then 1 else 0)+(if f k=i then 1 else 0)
def verticalWeight (i : ZMod p) : ℝ :=
  ∑ k, if e k=none ∨ f k=none then incidence e f k (some i)*X k else 0

lemma incidence_nonneg (k : Fin m) (i : Option (ZMod p)) : 0≤ incidence e f k i := by
  unfold incidence;split_ifs <;> norm_num

theorem vertical_nonneg (hX : ∀ k,0≤X k) (i : ZMod p) :
    0≤verticalWeight e f X i := by
  refine Finset.sum_nonneg fun k _=>?_
  split_ifs
  · exact mul_nonneg (incidence_nonneg e f k _) (hX k)
  · norm_num

theorem reverse_reverse (a : Oriented e f X) : reverse e f X (reverse e f X a)=a := by
  rcases a with ⟨a,_|_⟩ <;> rfl

theorem source_reverse (a : Oriented e f X) : source e f X (reverse e f X a)=target e f X a := rfl
theorem weight_reverse (a : Oriented e f X) : weight e f X (reverse e f X a)=weight e f X a := rfl

theorem horizontal_card (B : ℕ) (hm : m≤B*p) :
    Fintype.card (Oriented e f X)≤2*B*p := by
  have hs : Fintype.card (Horizontal e f X)≤m := by
    exact (Fintype.card_le_of_injective (Subtype.val : Horizontal e f X→Fin m) Subtype.val_injective).trans (by simp)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_assoc,Nat.mul_comm (Fintype.card (Horizontal e f X)) 2]
  exact Nat.mul_le_mul_left 2 (hs.trans hm)

/-- True inner incidence is exactly its horizontal oriented mass plus
the vertical mass; a returning horizontal class is counted twice. -/
theorem incidence_split (hX : ∀ k,0≤X k) (i : ZMod p) :
    (∑ a with source e f X a=i,weight e f X a)+verticalWeight e f X i
      =∑ k,incidence e f k (some i)*X k := by
  have hHor : (∑ a with source e f X a=i,weight e f X a)=
      ∑ k, if inner e f X k then incidence e f k (some i)*X k else 0 := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have hEach (k : Horizontal e f X) :
        (∑ b : Bool,if source e f X (k,b)=i then weight e f X (k,b) else 0)=
          incidence e f k.val (some i)*X k.val := by
      rw [Fintype.sum_bool]
      have he : e k.val≠none := k.2.1.1
      have hf : f k.val≠none := k.2.1.2
      unfold source ends weight incidence
      cases heq : e k.val with
      | none=>exact (he heq).elim
      | some a=>
        cases hfq : f k.val with
        | none=>exact (hf hfq).elim
        | some b=>
          simp [heq,hfq]
          split_ifs <;> ring
    simp_rw [hEach]
    rw [←Finset.sum_subtype (Finset.univ.filter (inner e f X)) (fun k=>by simp) (fun k=>incidence e f k (some i)*X k)]
    rw [Finset.sum_filter]
  rw [hHor,verticalWeight,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _=>?_
  by_cases hi : inner e f X k
  · have hh : ¬(e k=none∨f k=none) := fun ho=>ho.elim hi.1.1 hi.1.2
    simp [hi,hh]
  · by_cases hh : e k=none∨f k=none
    · simp [hi,hh]
    · have h0 : X k=0 := by
        have hIn : e k≠none∧f k≠none := not_or.1 hh
        exact le_antisymm (le_of_not_gt fun h=>hi ⟨hIn,h⟩) (hX k)
      simp [hi,hh,h0]

/-- Vertical mass cannot exceed actual incidence at the external end;
a class returning to the external end contributes no inner vertical
mass and is counted twice by external incidence. -/
theorem vertical_le_outer (hX : ∀ k,0≤X k) :
    ∑ i,verticalWeight e f X i≤∑ k,incidence e f k none*X k := by
  unfold verticalWeight
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _=>?_
  by_cases hh : e k=none∨f k=none
  · simp only [if_pos hh]
    rw [←Finset.sum_mul]
    have hI : ∑ i : ZMod p,incidence e f k (some i)≤ incidence e f k none := by
      unfold incidence
      rw [Finset.sum_add_distrib]
      cases he : e k with
      | none=>
        cases hf : f k with
        | none=>simp [he,hf]
        | some j=>simp [he,hf,eq_comm]
      | some j=>
        cases hf : f k with
        | none=>simp [he,hf,eq_comm]
        | some t=>exfalso;rcases hh with h|h <;> simp_all
    exact mul_le_mul_of_nonneg_right hI (hX k)
  · simp only [if_neg hh,Finset.sum_const_zero]
    exact mul_nonneg (incidence_nonneg e f k _) (hX k)

/-- Actual source Arcs from the complete physical diagram, conditional
only on a sharper 3p support bound and the genuine collar scale
comparison. All sum inequalities are consequences of the actual
end incidence capacities and deficit. -/
def toArcs (L : Option (ZMod p)→ℝ)
    {κ w : ℝ} (hw : 0<w) (hκ : 1≤κ) (hκ' : κ≤1.05)
    (hl : ∀ i,L (some i)≤κ*w)
    (hX : ∀ k,0≤X k) (hCard : Fintype.card (Horizontal e f X)≤3*p)
    (hInc : ∀ i,∑ k,incidence e f k i*X k≤L i)
    (hErr : ∑ i,(L i-∑ k,incidence e f k i*X k)≤53*p) :
    Arcs p κ w (L none) 53 where
  Arc := Oriented e f X
  rev := reverse e f X
  asrc := source e f X
  atgt := target e f X
  X := weight e f X
  V := verticalWeight e f X
  lw i := L (some i)
  rev_rev := reverse_reverse e f X
  asrc_rev := source_reverse e f X
  X_rev := weight_reverse e f X
  X_nonneg := fun a=>hX a.1.val
  V_nonneg := vertical_nonneg e f X hX
  card_arc := by rw [Fintype.card_prod,Fintype.card_bool];omega
  w_pos := hw
  κ_ge := hκ
  κ_le := hκ'
  inc_le i := by rw [incidence_split e f X hX];exact hInc (some i)
  lw_le := hl
  err := by
    simp_rw [incidence_split e f X hX]
    rw [Fintype.sum_option] at hErr
    linarith [hInc none]
  vert := (vertical_le_outer e f X hX).trans (hInc none)

end
end GeneralMultibrot.PrimitiveActualArcBookkeeping
