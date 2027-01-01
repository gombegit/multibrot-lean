/- Every true indexed closed corrected source-island contact is
exactly a physical inner component frontier or outer frontier.
The index relabeling retains the literal finite physical sets. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSourceArch
public import GeneralMultibrot.ActualFiniteContactWalk
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoSourceArch
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
namespace GeneralMultibrot.ActualPrimitivePseudoSourceContact
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
local notation "n"=>τ*p
local notation "G"=>(criticalIter d c∘φ)^[n]

def pseudoEndBoundary {q:ℕ}(U:Set ℂ)(K:Fin q→Set ℂ)(j:Option (Fin q)):Set ℂ:=j.elim Uᶜ K

def pseudoSourceContact (O:Outer M)(z:ℂ):Prop:=
  (∃Y:M.level n,z∈frontier Y.val)∨z∈frontier (G⁻¹'O.U)

def reindexArch {X D E:Type}[TopologicalSpace X](A:Arch X D)(e:E≃D):Arch X E where
  isle:=A.isle∘e
  intr:=A.intr∘e
  W:=A.W
  fin:=letI:=A.fin;Finite.of_injective e e.injective
  closed:=fun i=>A.closed (e i)
  io:=fun i=>A.io (e i)
  disj:=fun i j x hi hj=>e.injective (A.disj (e i) (e j) x hi hj)
  sub:=fun i=>A.sub (e i)
  dense:=fun i=>A.dense (e i)

theorem actual_pseudo_indexed_source_arch (O:Outer M)(hd:2≤d)
    (hReg:interior (closure O.U)=O.U)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U)
    {q:ℕ}(e:Fin q≃M.level n):
    ∃A:Arch ℂ (Option (Fin q)),(∀i,A.isle i=pseudoEndBoundary (G⁻¹'O.U) (fun j=>closure (e j).val) i)∧
      ∀g:ℝ→ℂ,{y∈Ioo (0:ℝ) 1|pseudoSourceContact (τ:=τ) O (g y)}.Finite→
        ∀a b:ℝ,0<a→b<1→(boundaryContacts A g a b).Finite:=by
  let B:=actual_pseudo_source_arch («n»:=τ*p) O hd hReg hJ hClosed hSub
  let A:=reindexArch B (Equiv.optionCongr e)
  refine ⟨A,?_,?_⟩
  · rintro (_|i) <;> rfl
  · intro g hFin a b ha hb
    apply hFin.subset
    rintro u ⟨hu,i,hI,hN⟩
    refine ⟨⟨ha.trans_le hu.1,hu.2.trans_lt hb⟩,?_⟩
    rcases i with _|i
    · right
      change g u∈(G⁻¹'O.U)ᶜ at hI
      change g u∉(closure (G⁻¹'O.U))ᶜ at hN
      rw[frontier,(O.Uopen.preimage (iterate_proper (c:=c) (φ:=φ) hd n).continuous).interior_eq]
      exact ⟨not_not.1 hN,hI⟩
    · left
      change g u∈closure (e i).val at hI
      change g u∉(e i).val at hN
      refine ⟨e i,?_⟩
      rw[frontier,((M.level_geometry hd n (e i)).1.interior_eq)]
      exact ⟨hI,hN⟩
end GeneralMultibrot.ActualPrimitivePseudoSourceContact
