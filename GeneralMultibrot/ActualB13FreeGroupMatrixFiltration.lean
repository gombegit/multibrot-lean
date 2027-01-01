module
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NoncommRing
@[expose] public section
open Matrix
open scoped commutatorElement

namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1000000

abbrev ZMat (r:ℕ) := Matrix (Fin (r+1)) (Fin (r+1)) ℤ

def matrixAbove {r:ℕ}(k:ℕ)(A:ZMat r):Prop :=
  ∀ i j:Fin (r+1), j.val < i.val+k → A i j=0

theorem matrixAbove_mono {r k l:ℕ}{A:ZMat r}(hkl:k≤l)(h:matrixAbove l A):
    matrixAbove k A:=by
  intro i j hij
  exact h i j (by omega)

theorem matrixAbove_zero (r k:ℕ):matrixAbove k (0:ZMat r):=by
  intro i j hij; rfl

theorem matrixAbove_add {r k:ℕ}{A B:ZMat r}
    (hA:matrixAbove k A)(hB:matrixAbove k B):matrixAbove k (A+B):=by
  intro i j h
  change A i j+B i j=0
  rw[hA i j h,hB i j h]; simp

theorem matrixAbove_sub {r k:ℕ}{A B:ZMat r}
    (hA:matrixAbove k A)(hB:matrixAbove k B):matrixAbove k (A-B):=by
  intro i j h
  change A i j-B i j=0
  rw[hA i j h,hB i j h]; simp

theorem matrixAbove_mul {r k l:ℕ}{A B:ZMat r}
    (hA:matrixAbove k A)(hB:matrixAbove l B):matrixAbove (k+l) (A*B):=by
  intro i j h
  rw[Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t ht
  by_cases h₁ : t.val < i.val+k
  · rw[hA i t h₁,zero_mul]
  · rw[hB t j (by omega),mul_zero]

theorem matrixAbove_one (r:ℕ):matrixAbove 0 (1:ZMat r):=by
  intro i j h
  rw[Matrix.one_apply]
  split
  · rename_i he; subst j; omega
  · rfl

/-- Keep the inverse filtration too, so no nilpotent inverse formula is needed. -/
def matrixUnitFiltration (r k:ℕ):Subgroup (ZMat r)ˣ where
  carrier:={U|matrixAbove k ((U:ZMat r)-1) ∧
    matrixAbove k (((U⁻¹: (ZMat r)ˣ):ZMat r)-1)}
  one_mem':=by
    change matrixAbove k ((↑(1:(ZMat r)ˣ):ZMat r)-1) ∧ matrixAbove k ((↑((1:(ZMat r)ˣ)⁻¹):ZMat r)-1)
    simp only[Units.val_one,inv_one,sub_self]
    exact ⟨matrixAbove_zero r k,matrixAbove_zero r k⟩
  mul_mem':=by
    intro A B hA hB
    have h {U V:(ZMat r)ˣ}(hU:matrixAbove k ((U:ZMat r)-1))
        (hV:matrixAbove k ((V:ZMat r)-1)):
        matrixAbove k (((U*V:(ZMat r)ˣ):ZMat r)-1):=by
      have hh:=matrixAbove_add (matrixAbove_add hU hV)
        (matrixAbove_mono (show k≤k+k by omega) (matrixAbove_mul hU hV))
      have he:((U*V:(ZMat r)ˣ):ZMat r)-1=
          ((U:ZMat r)-1+((V:ZMat r)-1))+((U:ZMat r)-1)*((V:ZMat r)-1):=by
        change (U:ZMat r)*(V:ZMat r)-1=_
        noncomm_ring
      rw[he]; exact hh
    exact ⟨h hA.1 hB.1,by simpa only[mul_inv_rev] using h hB.2 hA.2⟩
  inv_mem':=by
    intro A hA
    exact ⟨hA.2,by simpa only[inv_inv] using hA.1⟩

theorem matrixUnitFiltration_valAbove {r k:ℕ}{U:(ZMat r)ˣ}
    (hU:U∈matrixUnitFiltration r k):matrixAbove 0 (U:ZMat r):=by
  have h:=matrixAbove_add (matrixAbove_mono (Nat.zero_le k) hU.1) (matrixAbove_one r)
  simpa only[sub_add_cancel] using h

theorem matrixUnitFiltration_commutator {r k l:ℕ}{U V:(ZMat r)ˣ}
    (hU:U∈matrixUnitFiltration r k)(hV:V∈matrixUnitFiltration r l):
    ⁅U,V⁆∈matrixUnitFiltration r (k+l):=by
  have aux {A B:(ZMat r)ˣ}{k l:ℕ}
      (hA:A∈matrixUnitFiltration r k)(hB:B∈matrixUnitFiltration r l):
      matrixAbove (k+l) ((↑(⁅A,B⁆):(ZMat r))-1):=by
    have hD:matrixAbove (k+l) ((A:ZMat r)*(B:ZMat r)-(B:ZMat r)*(A:ZMat r)):=by
      have he:(A:ZMat r)*(B:ZMat r)-(B:ZMat r)*(A:ZMat r)=
          ((A:ZMat r)-1)*((B:ZMat r)-1)-((B:ZMat r)-1)*((A:ZMat r)-1):=by
        noncomm_ring
      rw[he]
      apply matrixAbove_sub (matrixAbove_mul hA.1 hB.1)
      simpa only[Nat.add_comm] using matrixAbove_mul hB.1 hA.1
    have hAi:matrixAbove 0 (↑(A⁻¹):ZMat r):=
      matrixUnitFiltration_valAbove ((matrixUnitFiltration r k).inv_mem hA)
    have hBi:matrixAbove 0 (↑(B⁻¹):ZMat r):=
      matrixUnitFiltration_valAbove ((matrixUnitFiltration r l).inv_mem hB)
    have h:=matrixAbove_mul (matrixAbove_mul hD hAi) hBi
    have he:(↑(⁅A,B⁆):ZMat r)-1=
        ((A:ZMat r)*(B:ZMat r)-(B:ZMat r)*(A:ZMat r))*
          (↑(A⁻¹):ZMat r)*(↑(B⁻¹):ZMat r):=by
      simp only[commutatorElement_def,Units.val_mul,sub_mul]
      congr 1
      rw[mul_assoc (B:ZMat r),Units.mul_inv, mul_one,Units.mul_inv]
    rw[he]
    simpa only[Nat.add_zero] using h
  refine ⟨aux hU hV,?_⟩
  have h:=aux hV hU
  simpa only[commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc,Nat.add_comm] using h

/-- Every sufficiently deep lower-central element maps to the identity under
any homomorphism into integer upper-unitriangular units. -/
theorem matrixUnitFiltration_lowerCentral {G:Type*}[Group G]{r:ℕ}
    (f:G→*(ZMat r)ˣ)(h1:∀x:G,f x∈matrixUnitFiltration r 1):
    ∀n x,x∈(⊤:Subgroup G).lowerCentralSeries n →
      f x∈matrixUnitFiltration r (n+1):=by
  intro n
  induction n with
  | zero=>intro x hx; exact h1 x
  | succ n ih=>
    have hC:(⊤:Subgroup G).lowerCentralSeries (n+1)≤
        (matrixUnitFiltration r (n+1+1)).comap f:=by
      change ⁅(⊤:Subgroup G).lowerCentralSeries n,⊤⁆≤_
      apply Subgroup.commutator_le.2
      intro x hx y hy
      change f ⁅x,y⁆∈matrixUnitFiltration r (n+1+1)
      rw[map_commutatorElement]
      exact matrixUnitFiltration_commutator (ih x hx) (h1 y)
    intro x hx;exact hC hx

theorem matrixUnitFiltration_terminal {r:ℕ}{U:(ZMat r)ˣ}
    (hU:U∈matrixUnitFiltration r (r+1)):U=1:=by
  apply Units.ext
  apply sub_eq_zero.1
  ext i j
  exact hU.1 i j (by omega)

end GeneralMultibrot.ActualNormalizedFilledEnd
