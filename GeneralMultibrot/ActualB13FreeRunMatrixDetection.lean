/- Finite unitriangular detector of a run-reduced free word.
A generator has ones only on the first superdiagonal positions
at which it occurs as a run. Adjacent runs have distinct
letters, so each such N has square zero. The top-right entry
of the ordered run-power product is the product of the
nonzero signed exponents. No Magnus power-series model needed. -/
module
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NoncommRing
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

def freeRunN {α:Type*}[DecidableEq α]{r:ℕ}(l:Fin r→α)(a:α):
    Matrix (Fin (r+1)) (Fin (r+1)) ℤ:=
  fun i j=>if h:i.val<r then
    if j.val=i.val+1∧l ⟨i.val,h⟩=a then 1 else 0
  else 0

theorem freeRunN_nonzero {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(a:α){i j:Fin (r+1)}(h:freeRunN l a i j≠0):
    ∃hi:i.val<r,j.val=i.val+1∧l ⟨i.val,hi⟩=a:=by
  by_cases hi:i.val<r
  · simp only[freeRunN,hi,if_true] at h
    exact ⟨hi,not_not.1 (fun he=>h (if_neg he))⟩
  · exact False.elim (h (by simp[freeRunN,hi]))

theorem freeRunN_adjacent_entry {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(i:Fin r):
    freeRunN l (l i) ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩=1:=by simp[freeRunN,i.isLt]

theorem freeRunN_square {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(hAdj:∀i j:Fin r,j.val=i.val+1→l i≠l j)(a:α):
    freeRunN l a*freeRunN l a=0:=by
  ext i j
  rw[Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_contra he
  have h₁:freeRunN l a i k≠0:=fun hn=>he (by rw[hn,zero_mul])
  have h₂:freeRunN l a k j≠0:=fun hn=>he (by rw[hn,mul_zero])
  obtain ⟨hi,hik,hia⟩:=freeRunN_nonzero l a h₁
  obtain ⟨hk',hkj,hka⟩:=freeRunN_nonzero l a h₂
  exact hAdj ⟨i.val,hi⟩ ⟨k.val,hk'⟩ hik (hia.trans hka.symm)

def freeRunFactor {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ)(i:Fin r):Matrix (Fin (r+1)) (Fin (r+1)) ℤ:=
  1+m i • freeRunN l (l i)

def freeRunPrefix {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ):ℕ→Matrix (Fin (r+1)) (Fin (r+1)) ℤ
  | 0=>1
  | k+1=>if hk:k<r then freeRunPrefix l m k * freeRunFactor l m ⟨k,hk⟩ else freeRunPrefix l m k

theorem freeRunFactor_nonzero {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ)(k:Fin r){i j:Fin (r+1)}
    (h:freeRunFactor l m k i j≠0):
    j.val=i.val∨j.val=i.val+1:=by
  by_cases he:i=j
  · exact Or.inl (congrArg Fin.val he.symm)
  · right
    have hD:freeRunN l (l k) i j≠0:=by
      intro hn
      apply h
      simp only[freeRunFactor,Matrix.add_apply,Matrix.one_apply,if_neg he,Matrix.smul_apply,hn,smul_zero,add_zero]
    exact (freeRunN_nonzero l (l k) hD).choose_spec.1

theorem freeRunFactor_step {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ)(k:Fin r):
    freeRunFactor l m k ⟨k.val,by omega⟩ ⟨k.val+1,by omega⟩=m k:=by
  have hNe:(⟨k.val,by omega⟩:Fin (r+1))≠⟨k.val+1,by omega⟩:=by
    intro h;have e:=congrArg (fun t:Fin (r+1)=>t.val) h;change k.val=k.val+1 at e;omega
  simp only[freeRunFactor,Matrix.add_apply,Matrix.one_apply,if_neg hNe,Matrix.smul_apply,freeRunN_adjacent_entry,zero_add];simp

theorem freeRunPrefix_top_row_support {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ):
    ∀k≤r,∀j:Fin (r+1),k<j.val→freeRunPrefix l m k 0 j=0:=by
  intro k
  induction k with
  | zero=>
    intro hk j hj
    have hNe:(0:Fin (r+1))≠j:=by
      intro h;have e:=congrArg Fin.val h;simp at e;omega
    simp[freeRunPrefix,Matrix.one_apply,hNe]
  | succ k ih=>
    intro hk j hj
    have hk':k<r:=by omega
    rw[freeRunPrefix,dif_pos hk',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h:freeRunFactor l m ⟨k,hk'⟩ i j=0
    · rw[h,mul_zero]
    · have e:=freeRunFactor_nonzero l m ⟨k,hk'⟩ h
      have hki:k<i.val:=by rcases e with e|e <;> omega
      rw[ih hk'.le i hki,zero_mul]

theorem freeRunPrefix_top_step {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ)(k:ℕ)(hk:k<r):
    freeRunPrefix l m (k+1) 0 ⟨k+1,by omega⟩=
      freeRunPrefix l m k 0 ⟨k,by omega⟩*m ⟨k,hk⟩:=by
  let i₀:Fin (r+1):=⟨k,by omega⟩
  let j₀:Fin (r+1):=⟨k+1,by omega⟩
  rw[freeRunPrefix,dif_pos hk,Matrix.mul_apply]
  rw[Finset.sum_eq_single i₀]
  · rw[freeRunFactor_step l m ⟨k,hk⟩]
  · intro i hi hne
    by_cases h:freeRunFactor l m ⟨k,hk⟩ i j₀=0
    · rw[h,mul_zero]
    · have e:=freeRunFactor_nonzero l m ⟨k,hk⟩ h
      have hki:k<i.val:=by
        rcases e with e|e
        · dsimp[j₀] at e;omega
        · have eq:i=i₀:=Fin.ext (by dsimp[i₀,j₀] at *;omega)
          exact False.elim (hne eq)
      rw[freeRunPrefix_top_row_support l m k hk.le i hki,zero_mul]
  · simp

theorem freeRunPrefix_top_right_nonzero {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(m:Fin r→ℤ)(hM:∀i,m i≠0):
    freeRunPrefix l m r 0 ⟨r,by omega⟩≠0:=by
  have H:∀k,∀hk:k≤r,freeRunPrefix l m k 0 ⟨k,by omega⟩≠0:=by
    intro k
    induction k with
    | zero=>
      intro hk
      change (1:Matrix (Fin (r+1)) (Fin (r+1)) ℤ) 0 ⟨0,by omega⟩≠0
      have he:(0:Fin (r+1))=⟨0,by omega⟩:=Fin.ext (by simp)
      rw[Matrix.one_apply,if_pos he]
      exact one_ne_zero
    | succ k ih=>
      intro hk
      have hk':k<r:=by omega
      rw[freeRunPrefix_top_step l m k hk']
      exact mul_ne_zero (ih hk'.le) (hM _)
  exact H r le_rfl

/-- Every generator's signed integral powers have the stated
matrix expression, since its nonidentity part squares to zero.
Use explicit inverse matrices, not determinant existence. -/
def freeRunUnit {α:Type*}[DecidableEq α]{r:ℕ}
    (l:Fin r→α)(hAdj:∀i j:Fin r,j.val=i.val+1→l i≠l j)(a:α):
    (Matrix (Fin (r+1)) (Fin (r+1)) ℤ)ˣ where
  val:=1+freeRunN l a
  inv:=1-freeRunN l a
  val_inv:=by
    have h:=freeRunN_square l hAdj a
    calc
      (1+freeRunN l a)*(1-freeRunN l a)=1-freeRunN l a*freeRunN l a:=by noncomm_ring
      _=1:=by rw[h,sub_zero]
  inv_val:=by
    have h:=freeRunN_square l hAdj a
    calc
      (1-freeRunN l a)*(1+freeRunN l a)=1-freeRunN l a*freeRunN l a:=by noncomm_ring
      _=1:=by rw[h,sub_zero]

end GeneralMultibrot.ActualNormalizedFilledEnd
