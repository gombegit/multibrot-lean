/- Recovery reconstruction: retaining only genuinely nontrivial
raw intervals still preserves the exact physical path between two
successive retained edges. A finite skipped chain is glued relative
to its literal parameter endpoints, not reselected by homotopy. -/
module
public import GeneralMultibrot.ActualALSewnLocalPas
public import GeneralMultibrot.PrimitiveFiniteRelativeGapHomotopy
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.PrimitiveFiniteRelativeGapHomotopy
namespace GeneralMultibrot.ActualALSewnRetainedPassages
set_option maxHeartbeats 3200000
variable {X Isl:Type}[TopologicalSpace X](A:Arch X Isl)
variable (Q:Isl→Set X)(hDis:∀I J z,z∈Q I→z∈Q J→I=J)
variable (hAllow:∀I,Q I⊆A.S {I})
variable (hClosed:∀I J z,z∈Q I→z∈A.isle J→J=I)
variable (g:ℝ→X)(t:ℕ→ℝ)(N:ℕ)
variable (ht:MonotoneOn t (Iic N))
variable (hg:ContinuousOn g (Icc (t 0) (t N)))
variable (hW:MapsTo g (Icc (t 0) (t N)) A.W)
variable (hContact:∀j≤N,∃I,g (t j)∈Q I)
variable (hLocal:∀k<N,∃I,
  g (t k)∈Q I∧g (t (k+1))∈Q I∧
  (∀y∈Icc (t k) (t (k+1)),∀J,g y∈A.isle J→J=I)∧
  ∃b:unitInterval→X,Continuous b∧(∀u,b u∈Q I)∧
    Hom (A.S {I}) {g (t k)} {g (t (k+1))} b (cut g (t k) (t (k+1))))

include hDis hAllow hClosed ht hg hW hContact hLocal in
theorem actual_retained_passage {I:Isl}(h0:g (t 0)∈Q I):
    (∀j≤N,g (t j)∈Q I)∧
    (∀y∈Icc (t 0) (t N),∀J,g y∈A.isle J→J=I)∧
    ∃b:unitInterval→X,Continuous b∧(∀u,b u∈Q I)∧
      Hom (A.S {I}) {g (t 0)} {g (t N)} b (cut g (t 0) (t N)):=by
  have hQ(j:ℕ)(hj:j≤N):g (t j)∈Q I:=by
    induction j with
    | zero=>exact h0
    | succ k ih=>
      have hk:k<N:=by omega
      obtain ⟨J,hJ0,hJ1,_,_⟩:=hLocal k hk
      have he:=hDis J I _ hJ0 (ih hk.le)
      exact he ▸ hJ1
  have hPass:∀k<N,∀y∈Icc (t k) (t (k+1)),∀J,g y∈A.isle J→J=I:=by
    intro k hk y hy J hJ
    obtain ⟨L,hL0,_,hLP,_⟩:=hLocal k hk
    exact (hLP y hy J hJ).trans (hDis L I _ hL0 (hQ k hk.le))
  have hAll:∀y∈Icc (t 0) (t N),∀J,g y∈A.isle J→J=I:=by
    intro y hy J hJ
    by_cases hNz:N=0
    · have hy0:y=t 0:=le_antisymm (by simpa[hNz] using hy.2) hy.1
      exact hClosed I J _ (hy0.symm ▸ h0) hJ
    · have hEx:∃k,k≤N∧y≤t k:=⟨N,le_rfl,hy.2⟩
      let k:=Nat.find hEx
      have hk:=Nat.find_spec hEx
      by_cases hk0:k=0
      · have hy0:y=t 0:=le_antisymm (by simpa[k,hk0] using hk.2) hy.1
        exact hPass 0 (Nat.pos_of_ne_zero hNz) y
          ⟨hy.1,hy0.symm ▸ ht (Nat.zero_le _) (show 1≤N from Nat.pos_of_ne_zero hNz) (by omega)⟩ J hJ
      · have hk' : k-1<N:=by omega
        have hLT:t (k-1)<y:=by
          by_contra! hle
          exact Nat.find_min hEx (show k-1<Nat.find hEx from by omega) ⟨by omega,hle⟩
        have hEnd:t (k-1+1)=t k:=by rw[Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
        exact hPass (k-1) hk' y ⟨hLT.le,hEnd.symm ▸ hk.2⟩ J hJ
  have hS:MapsTo g (Icc (t 0) (t N)) (A.S {I}):=by
    intro y hy
    apply (Arch.mem_S A).2
    refine ⟨hW hy,fun J hJ hBad=>hJ ?_⟩
    rw[hAll y hy J (A.sub _ hBad)]
    simp
  have hLoc:∀k<N,∃b:unitInterval→X,Continuous b∧(∀u,b u∈Q I)∧
      Hom (A.S {I}) {g (t k)} {g (t (k+1))} b (cut g (t k) (t (k+1))):=by
    intro k hk
    obtain ⟨J,hJ0,_,_,b,hbc,hb,hH⟩:=hLocal k hk
    have he:=hDis J I _ hJ0 (hQ k hk.le)
    subst J
    exact ⟨b,hbc,hb,hH⟩
  exact ⟨hQ,hAll,actual_finite_gap_fixed t N ht hg hS hQ (hAllow I) hLoc⟩
end GeneralMultibrot.ActualALSewnRetainedPassages
