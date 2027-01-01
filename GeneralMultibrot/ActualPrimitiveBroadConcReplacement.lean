/-
Reconstructed after executor reset (unverified). Replacing a broad
physical connector by a connector through the very same selected
filled disk preserves the literal list and its two endpoints.
-/
module
public import GeneralMultibrot.ActualPrimitiveConcJoinClass
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcJoinClass
namespace GeneralMultibrot.ActualPrimitiveBroadConcReplacement
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval
variable {ι:Type*}[Finite ι]{F:Set ℂ}
variable (B D:ι→Set ℂ)(hBc:∀i,IsClosed (B i))(hBd:Pairwise (Disjoint on B))
variable (hDB:∀i,D i⊆B i)(hPC:∀i,PathConnectedSpace (D i))
variable (hDis:Disjoint (⋃i,B i) F)

theorem conc_pair_ends {J F':Set ℂ}{L:List C(I₀,ℂ)}{a:C(I₀,ℂ)}
    (h:Conc J L a)(hP:∀x∈L,x 0∈F'∧x 1∈F'):
    a 0∈F'∧a 1∈F':=by
  induction h with
  | single a=>exact hP a (by simp)
  | cons a e b L h1 h2 he hb ih=>
    rw [glue_zero,glue_one]
    exact ⟨(hP a (by simp)).1,(ih (fun x hx=>hP x (by simp [hx]))).2⟩

include hBc hBd hDB hPC hDis in
theorem actual_broad_to_disk_conc {L:List C(I₀,ℂ)}{c:C(I₀,ℂ)}
    (hC:Conc (⋃i,B i) L c)
    (hP:∀a∈L,a 0∈F∪⋃i,D i∧a 1∈F∪⋃i,D i):
    ∃w:C(I₀,ℂ),Conc (⋃i,D i) L w∧w 0=c 0∧w 1=c 1:=by
  induction hC with
  | single a=>exact ⟨a,Conc.single _,rfl,rfl⟩
  | cons a e b L h1 h2 he hb ih=>
    have hA:=hP a (by simp)
    have hP':∀x∈L,x 0∈F∪⋃i,D i∧x 1∈F∪⋃i,D i:=fun x hx=>hP x (by simp [hx])
    obtain ⟨w,hw,hw0,hw1⟩:=ih hP'
    have hB':b 0∈F∪⋃i,D i:=(conc_pair_ends hb hP').1
    have haD:a 1∈⋃i,D i:=hA.2.resolve_left (fun hF=>disjoint_left.1 hDis (h1.symm ▸ he 0) hF)
    obtain ⟨i,hi⟩:=mem_iUnion.1 haD
    have hJoin:∀t,e t∈B i:=actual_connected_join_in_disk B hBc hBd e he i (h1 ▸ hDB i hi)
    have hbD:b 0∈⋃i,D i:=hB'.resolve_left (fun hF=>disjoint_left.1 hDis (h2 ▸ he 1) hF)
    obtain ⟨j,hj⟩:=mem_iUnion.1 hbD
    have hij:j=i:=by
      by_contra hn
      exact disjoint_left.1 (hBd hn) (hDB j hj) (h2 ▸ hJoin 1)
    subst j
    letI:PathConnectedSpace (D i):=hPC i
    let u:D i:=⟨a 1,hi⟩
    let v:D i:=⟨b 0,hj⟩
    let q:Path u v:=PathConnectedSpace.somePath u v
    let e':C(I₀,ℂ):=⟨fun t=>q t,continuous_subtype_val.comp q.continuous⟩
    have h0:a 1=e' 0:=by change a 1=(q 0:ℂ);rw [q.source]
    have hR:e' 1=w 0:=by change (q 1:ℂ)=w 0;rw [q.target,hw0]
    let w':=glue a e' w h0 hR
    refine ⟨w',Conc.cons _ _ _ _ h0 hR (fun t=>mem_iUnion.2 ⟨i,(q t).property⟩) hw,?_,?_⟩
    · dsimp [w'];rw [glue_zero,glue_zero]
    · dsimp [w'];rw [glue_one,glue_one,hw1]
end GeneralMultibrot.ActualPrimitiveBroadConcReplacement
#print axioms GeneralMultibrot.ActualPrimitiveBroadConcReplacement.actual_broad_to_disk_conc
