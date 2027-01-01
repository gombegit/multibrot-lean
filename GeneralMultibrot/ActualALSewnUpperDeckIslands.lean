/- Recovery reconstruction: real deck homeomorphisms send all
actual enlarged connected components and their fine open/closed
physical pieces to the corresponding actual island. -/
module
public import GeneralMultibrot.ActualALSewnUpperArch
public import GeneralMultibrot.RouteOrderE
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualALSewnUpperDeckIslands
set_option maxHeartbeats 2100000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S₀:Type}[TopologicalSpace S₀]
variable (G:S₀→target R)
variable (E:S₀≃ₜS₀)(hE:∀x,G (E x)=G x)

include hE in
theorem actual_deck_region_image(i:ZMod p):E '' islandRegion Q G i=islandRegion Q G i:=by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    change G (E v)∈Q.large i
    rw[hE];exact hv
  · intro hz
    refine ⟨E.symm z,?_,E.apply_symm_apply z⟩
    change G (E.symm z)∈Q.large i
    rw[←hE,E.apply_symm_apply];exact hz

def deckIsland(J:Isl Q G):Isl Q G:=⟨J.1,⟨E '' J.2.val,by
  obtain ⟨z,hz,hJ⟩:=J.2.property
  refine ⟨E z,?_,?_⟩
  · exact (actual_deck_region_image Q G E hE J.1) ▸ mem_image_of_mem E hz
  · rw[hJ,E.image_connectedComponentIn hz,actual_deck_region_image Q G E hE]⟩⟩

theorem actual_deck_island_mem (J:Isl Q G)(z:S₀):E z∈(deckIsland Q G E hE J).2.val↔z∈J.2.val:=
  E.injective.mem_set_image

theorem actual_deck_fine_closed (J:Isl Q G)(z:S₀):
    E z∈fineClosed Q G (deckIsland Q G E hE J)↔z∈fineClosed Q G J:=by
  change (E z∈E '' J.2.val∧(G (E z)).val∈closure (M.V J.1))↔
    (z∈J.2.val∧(G z).val∈closure (M.V J.1))
  rw[E.injective.mem_set_image,hE]

theorem actual_deck_fine_open (J:Isl Q G)(z:S₀):
    E z∈fineOpen Q G (deckIsland Q G E hE J)↔z∈fineOpen Q G J:=by
  change (E z∈E '' J.2.val∧(G (E z)).val∈M.V J.1)↔
    (z∈J.2.val∧(G z).val∈M.V J.1)
  rw[E.injective.mem_set_image,hE]

include hE in
theorem inverse_lifts (x:S₀):G (E.symm x)=G x:=by rw[←hE,E.apply_symm_apply]

def deckIslandEquiv:Isl Q G≃Isl Q G where
  toFun:=deckIsland Q G E hE
  invFun:=deckIsland Q G E.symm (inverse_lifts G E hE)
  left_inv:=fun J=>by
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    change E.symm '' (E '' J.2.val)=J.2.val
    rw[image_image];simp
  right_inv:=fun J=>by
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    change E '' (E.symm '' J.2.val)=J.2.val
    rw[image_image];simp

theorem actual_sym (hG:IsCoveringMap G)[Finite (Isl Q G)]:
    Sym (arch Q G hG) E (deckIslandEquiv Q G E hE):=
  ⟨actual_deck_fine_closed Q G E hE,actual_deck_fine_open Q G E hE,fun _=>Iff.rfl⟩

end GeneralMultibrot.ActualALSewnUpperDeckIslands
