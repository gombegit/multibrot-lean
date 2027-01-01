/- Reindex the existing actual based fundamental-group generator
bound to exactly n positions, padding only with the identity.
Used for the abelianization rank argument. -/
module
public import GeneralMultibrot.RoutePunctA
@[expose] public section
noncomputable section
open Set Topology
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1000000

theorem actual_rank_bound_indexed_generators {X:Type}[TopologicalSpace X]
    {n:ℕ}(h:Gen n X)(p:X):
    ∃a:Fin n→FundamentalGroup X p,Subgroup.closure (range a)=⊤:=by
  classical
  obtain ⟨s,hs,hClosure⟩:=gen_at h p
  let e:Fin (Fintype.card ↥(s:Set (FundamentalGroup X p)))≃↥(s:Set (FundamentalGroup X p)):=
    (Fintype.equivFin _).symm
  have hCard:Fintype.card ↥(s:Set (FundamentalGroup X p))≤n:=by simpa using hs
  let a:Fin n→FundamentalGroup X p:=fun j=>
    if hj:j.val<Fintype.card ↥(s:Set (FundamentalGroup X p)) then (e ⟨j.val,hj⟩).val else 1
  have hsR:(s:Set (FundamentalGroup X p))⊆range a:=by
    intro x hx
    let j:=e.symm ⟨x,hx⟩
    let k:Fin n:=⟨j.val,j.isLt.trans_le hCard⟩
    refine ⟨k,?_⟩
    change (if hk:k.val<Fintype.card ↥(s:Set (FundamentalGroup X p)) then (e ⟨k.val,hk⟩).val else 1)=x
    rw[dif_pos (show k.val<Fintype.card ↥(s:Set (FundamentalGroup X p)) from j.isLt)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  exact ⟨a,top_unique (hClosure ▸ Subgroup.closure_mono hsR)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
