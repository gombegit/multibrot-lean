/- Actual finite compact-collapse interface and literal complement
homeomorphism. This independent definition is split from existence of
unrestricted finite collapses since the local relative construction uses
only the physical proper map and its exact fibers. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedRootStage
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveFiniteCollapse
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

structure CollapseData {n:ℕ}(E:Fin n→Set ℂ) where
  map:ℂ→ℂ
  proper:IsProperMap map
  surj:Surjective map
  fiber:∀x y,map x=map y↔x=y∨∃i,x∈E i∧y∈E i

namespace CollapseData
variable {n:ℕ}{E:Fin n→Set ℂ}(D:CollapseData E)
variable (hNon:∀i,(E i).Nonempty)(hDis:Pairwise (Disjoint on E))

def pt(i:Fin n):ℂ:=D.map (hNon i).choose

theorem map_eq_pt(i:Fin n){z:ℂ}(hz:z∈E i):D.map z=D.pt hNon i:=
  (D.fiber z _).2 (Or.inr ⟨i,hz,(hNon i).choose_spec⟩)

include hDis in
theorem preimage_pt(i:Fin n):D.map⁻¹'{D.pt hNon i}=E i:=by
  ext z
  constructor
  · intro hz
    rcases (D.fiber z (hNon i).choose).1 hz with he|⟨j,hz,hj⟩
    · exact he.symm▸(hNon i).choose_spec
    · have he:j=i:=by
        by_contra hn
        exact disjoint_left.1 (hDis hn) hj (hNon i).choose_spec
      exact he▸hz
  · intro hz;exact D.map_eq_pt hNon i hz

include hDis in
theorem pt_injective:Injective (D.pt hNon):=by
  intro i j he
  have hz:D.map (hNon i).choose=D.pt hNon j:=he
  have hj:(hNon i).choose∈E j:=by rw[←D.preimage_pt hNon hDis j];exact hz
  by_contra hn
  exact disjoint_left.1 (hDis hn) (hNon i).choose_spec hj

include hDis in
theorem preimage_range:D.map⁻¹'(range (D.pt hNon))=⋃i,E i:=by
  ext z
  constructor
  · rintro ⟨i,hi⟩
    exact mem_iUnion.2 ⟨i,by rw[←D.preimage_pt hNon hDis i];exact hi.symm⟩
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact ⟨i,(D.map_eq_pt hNon i hi).symm⟩

include hDis in
def exteriorHomeo : ↥((⋃i,E i)ᶜ) ≃ₜ ↥((range (D.pt hNon))ᶜ):=by
  let X:=(⋃i,E i)ᶜ
  let Y:=(range (D.pt hNon))ᶜ
  have hX:X=D.map⁻¹'Y:=by
    change (⋃i,E i)ᶜ=(D.map⁻¹'(range (D.pt hNon)))ᶜ
    rw[D.preimage_range hNon hDis]
  let f:X→Y:=fun z=>⟨D.map z,by rw[←mem_preimage,←hX];exact z.2⟩
  have hF:Continuous f:=(D.proper.continuous.comp continuous_subtype_val).subtype_mk _
  have hI:Injective f:=by
    intro x y he
    have he':D.map x=D.map y:=congrArg Subtype.val he
    rcases (D.fiber x y).1 he' with h|⟨i,hx,hy⟩
    · exact Subtype.ext h
    · exact False.elim (x.2 (mem_iUnion.2 ⟨i,hx⟩))
  have hSur:Surjective f:=by
    intro y
    obtain ⟨x,hx⟩:=D.surj y
    have hxX:x∈X:=by rw[hX,mem_preimage,hx];exact y.2
    exact ⟨⟨x,hxX⟩,Subtype.ext hx⟩
  have hCl:IsClosedMap f:=by
    intro S hS
    obtain ⟨C,hC,hEq⟩:=isClosed_induced_iff.1 hS
    have he:f ''S=Subtype.val⁻¹'(D.map ''C):=by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z,by rw[←mem_preimage,hEq];exact hz,rfl⟩
      · rintro ⟨z,hz,he⟩
        have hzX:z∈X:=by rw[hX,mem_preimage,he];exact y.2
        refine ⟨⟨z,hzX⟩,?_,Subtype.ext he⟩
        rw[←hEq];exact hz
    rw[he]
    exact (D.proper.isClosedMap _ hC).preimage continuous_subtype_val
  exact (Equiv.ofBijective f ⟨hI,hSur⟩).toHomeomorphOfContinuousClosed hF hCl

end CollapseData
end GeneralMultibrot.ActualPrimitiveFiniteCollapse
