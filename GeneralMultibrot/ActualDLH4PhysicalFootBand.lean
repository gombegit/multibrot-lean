/- The EXACT selected actual original/fine real foot interval
transfers through common physical degree-one rings. Normalize
old mark at the actual reference attachment x₀ and the return
at ν(s₀). The two actual leaf marks then lie in precisely the
SAME real interval of width at most one. The selected reference
itself need not lie in the canonical core interval. -/
module
public import GeneralMultibrot.ActualDLH4OrdinaryBand
public import GeneralMultibrot.ActualDLH4LocalGlobalMarks
@[expose] public section
open Set Function Topology
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1000000

theorem actual_H4_physical_common_foot_band {E S ν:ℝ → ℝ}
    (hE:StrictMono E)(hEs:Surjective E)(hEp:∀x,E (x+1)=E x+1)
    (hS:StrictMono S)(hSs:Surjective S)(hSp:∀x,S (x+1)=S x+1)
    {l r u₀ x₀ s₀:ℝ}(hlr:l<r)(hWidth:r-l ≤ 1)
    {j:ℤ}(hRef₀:S x₀=E u₀)(hRef₁:E u₀=S (ν s₀)+j):
    ∃a b:ℝ,a<b ∧ b-a ≤ 1∧
      ((-18 ≤ a ∧ b ≤ 18) ∨ 17<a ∨ b< -17)∧
      ∀x y u v:ℝ,u∈Ioo l r → v∈Ioo l r → S x=E u → E v=S (ν y)+j→
        x-x₀∈Ioo a b ∧ ν y-ν s₀∈Ioo a b:=by
  let g:= (hE.orderIsoOfSurjective E hEs).symm ∘ S
  have hg:StrictMono g:=(hE.orderIsoOfSurjective E hEs).symm.strictMono.comp hS
  have hgs:Surjective g:=(hE.orderIsoOfSurjective E hEs).symm.surjective.comp hSs
  have hEq(z:ℝ):E (g z)=S z:=(hE.orderIsoOfSurjective E hEs).apply_symm_apply _
  have hgp:∀z,g (z+1)=g z+1:=by
    intro z;apply hE.injective;rw [hEq,hEp,hEq,hSp]
  have hSperiod':∀z:ℝ,∀n:ℤ,S (z+n)=S z+n:=by
    intro z n
    simpa using actual_real_return_integer_period (D:=1) (ν:=S) (by simpa using hSp) z n
  have hA:x₀=ν s₀+j:=hS.injective (by rw [hSperiod',hRef₀,hRef₁])
  obtain ⟨a,b,_,_,hab,hw,hI,hCase⟩:=actual_H4_transport_base_interval hg hgs hgp hlr hWidth x₀
  refine ⟨a,b,hab,hw,hCase,fun x y u v hu hv hx hy=>?_⟩
  have hxu:g x=u:=hE.injective (by rw [hEq,hx])
  have hyv:g (ν y+j)=v:=hE.injective (by rw [hEq,hSperiod',hy])
  refine ⟨(hI _).mp (hxu.symm ▸ hu),?_⟩
  have h:= (hI _).mp (hyv.symm ▸ hv)
  have he:ν y+j-x₀=ν y-ν s₀:=by rw [hA];ring
  exact he ▸ h

end GeneralMultibrot.ActualDLRealAttachment
