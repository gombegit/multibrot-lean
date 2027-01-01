/-  The physical residue index cardinality is uniformly bounded
by b^l, independent of absolute period/depth. The proof uses the
actual residue quotient and period inequalities only. -/
module
public import GeneralMultibrot.ActualB14SidePhysicalPiecePackets
public import GeneralMultibrot.ActualB14PieceQcFiniteCardUniformity
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2800000

lemma actual_side_period_growth {p:ℕ→ℕ}{l b:ℕ}{δ:ℝ}(B:ActualSideCombinatorics p l b δ)(n t:ℕ):p (n+t)≤b^t*p n:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw[pow_succ]
    calc p (n+(t+1))=p (n+t+1):=by rfl
      _≤b*p (n+t):=B.bounded _
      _≤b*(b^t*p n):=Nat.mul_le_mul_left _ ih
      _=b^t*b*p n:=by ring

/-- Finite residue quotient is injective on a fixed residue fiber. -/
theorem actual_residue_fiber_card_le {N m q i:ℕ}(hm:0<m)(hN:N≤q*m):
    Fintype.card {k:Fin N // (k:ℕ)%m=i}≤q:=by
  let f:{k:Fin N // (k:ℕ)%m=i}→Fin q:=fun k=>⟨(k.1:ℕ)/m,(Nat.div_lt_iff_lt_mul hm).2 (k.1.2.trans_le hN)⟩
  have hi:Injective f:=by
    intro x y h
    have he:(x.1:ℕ)/m=(y.1:ℕ)/m:=congrArg Fin.val h
    apply Subtype.ext
    apply Fin.ext
    have h1:=Nat.mod_add_div (x.1:ℕ) m
    have h2:=Nat.mod_add_div (y.1:ℕ) m
    rw[x.2,he] at h1
    rw[y.2] at h2
    exact h1.symm.trans h2
  simpa only[Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem actual_side_middle_card_bound {p:ℕ→ℕ}{l b:ℕ}{δ:ℝ}(B:ActualSideCombinatorics p l b δ)(j i:ℕ):
    Fintype.card (SideMiddleIndex p l j i)≤b^l:=by
  apply actual_residue_fiber_card_le (side_period_pos B _)
  rw[Nat.mul_succ]
  exact actual_side_period_growth B _ _

theorem actual_side_last_card_bound {p:ℕ→ℕ}{l b:ℕ}{δ:ℝ}(B:ActualSideCombinatorics p l b δ)(j i:ℕ):
    Fintype.card (SideLastIndex p l j i)≤b^l:=by
  have hp:0<p (l*j):=side_period_pos B _
  have hb:1≤b:=by
    by_contra! h
    have hb0:b=0:=by omega
    have hBad:=B.bounded 0
    rw[hb0,zero_mul] at hBad
    exact (side_period_pos B 1).not_ge hBad
  have hbl:b≤b^l:=by
    have he:l=(l-1)+1:=by have h:=B.stride;omega
    rw[he,pow_succ]
    exact le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ hb)
  apply actual_residue_fiber_card_le hp
  exact (B.bounded _).trans (Nat.mul_le_mul_right _ hbl)

end GeneralMultibrot.ActualB14PieceQc
