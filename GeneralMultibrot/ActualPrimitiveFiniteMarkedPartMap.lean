/- Reconstructed finite compact part and marked-map data. These
definitions preserve literal physical inverse sets and maps, but the
lost original kernel artifact must be rebuilt independently. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedCollapse

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
namespace GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
set_option autoImplicit false

def un (n:ℕ)(E:ℕ→Set ℂ):Set ℂ := {z|∃i<n,z∈E i}
def core (F:ℂ→ℂ)(K:Set ℂ)(t:ℕ):Set ℂ := (F^[t])⁻¹'K
def lev (F:ℂ→ℂ)(K:Set ℂ)(t:ℕ):Set ℂ := (core F K t)ᶜ

structure Parts (K:Set ℂ) where
  n:ℕ
  E:Fin n→Set ℂ
  compact:∀i,IsCompact (E i)
  connected:∀i,IsPreconnected (E i)
  full:∀i,IsPreconnected (E i)ᶜ
  nontriv:∀i,(E i).Nontrivial
  disj:Pairwise (Disjoint on E)
  whole:K={z:ℂ|∃(j:ℕ)(hj:j<n),z∈E ⟨j,hj⟩}

namespace Parts
variable {K:Set ℂ}(P:Parts K)
theorem nonempty(i:Fin P.n):(P.E i).Nonempty:=(P.nontriv i).nonempty
theorem sub(i:Fin P.n):P.E i⊆K:=by
  intro z hz
  rw[P.whole]
  exact ⟨i.val,i.isLt,hz⟩
theorem actual_whole_union:K=⋃i,P.E i:=by
  ext z
  constructor
  · intro hz
    have he:=P.whole▸hz
    obtain ⟨j,hj,hz'⟩:=he
    exact mem_iUnion.2 ⟨⟨j,hj⟩,hz'⟩
  · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    exact P.whole.symm▸(show z∈{z:ℂ|∃(j:ℕ)(hj:j<P.n),z∈P.E ⟨j,hj⟩} from ⟨j.val,j.isLt,hj⟩)
end Parts

structure PartTower (F:ℂ→ℂ)(K:Set ℂ) where
  P:∀t:ℕ,Parts (core F K t)
  old:∀t:ℕ,Fin (P t).n→Fin (P (t+1)).n
  old_eq:∀t i,(P (t+1)).E (old t i)=(P t).E i

/-- Total extension of a physically marked complement map, irrelevant
on the removed compact sets. -/
def totalHomeo {X Y:Set ℂ}(H:↥X≃ₜ↥Y)(z:ℂ):ℂ:=
  if hz:z∈X then (H ⟨z,hz⟩).val else 0

theorem totalHomeo_apply {X Y:Set ℂ}(H:↥X≃ₜ↥Y){z:ℂ}(hz:z∈X):
    totalHomeo H z=(H ⟨z,hz⟩).val:=by simp[totalHomeo,hz]

structure MarkedParts (F G:ℂ→ℂ)(K L:Set ℂ)(P:PartTower F K)(Q:PartTower G L) where
  e:∀t:ℕ,Fin (P.P t).n≃Fin (Q.P t).n
  H:∀t:ℕ,↥(lev F K t)≃ₜ↥(lev G L t)
  endF:∀t i,EndTo ((P.P t).E i) ((Q.P t).E (e t i)) (totalHomeo (H t))
  endB:∀t j,EndTo ((Q.P t).E j) ((P.P t).E ((e t).symm j)) (totalHomeo (H t).symm)
  stepF:∀t z,z∈lev F K (t+1)→totalHomeo (H t) (F z)=G (totalHomeo (H (t+1)) z)

namespace MarkedParts
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)
def h (t:ℕ):ℂ→ℂ:=totalHomeo (M.H t)
def k (t:ℕ):ℂ→ℂ:=totalHomeo (M.H t).symm
end MarkedParts
end GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
