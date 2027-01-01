/- Actual period-p actions on every literal q-petal and its
third-level child flower. Exact images (not only maps-to) use
the true full return of the corresponding little fill. The
entire physical inverse component of each single petal is
retained, independent of the number of relative phases. -/
module
public import GeneralMultibrot.ActualPhaseAChildSuccessor
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualMarkedLittleReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_phase_petal_return_image {d p q:ℕ}(hq:2≤q){c:ℂ}
    (L:LittleReturn d c (p*q))
    (hRet:(criticalIter d c)^[p*q] '' littleFill L=littleFill L)
    (i:Fin p)(j:Fin q):
    let f:=criticalIter d c
    let Q:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill L
    f^[p] '' Q j=Q (childSuccessor hq j):=by
  intro f Q
  change f^[p] '' (f^[j.val*p+i.val+1] '' littleFill L)=
    f^[(childSuccessor hq j).val*p+i.val+1] '' littleFill L
  rw[←image_comp,←iterate_add]
  by_cases hj:j.val+1<q
  · have hs:(childSuccessor hq j).val=j.val+1:=by simp[childSuccessor,hj]
    rw[hs,show p+(j.val*p+i.val+1)=(j.val+1)*p+i.val+1 by rw[Nat.add_mul,one_mul];omega]
  · have hjQ:j.val+1=q:=by have:=j.isLt;omega
    have hs:(childSuccessor hq j).val=0:=by simp[childSuccessor,hj]
    rw[hs,zero_mul,zero_add,show p+(j.val*p+i.val+1)=i.val+1+p*q by
      have H:=congrArg (fun t:ℕ=>t*p) hjQ
      rw[Nat.add_mul,one_mul,Nat.mul_comm q p] at H
      omega,iterate_add,image_comp,hRet]

theorem actual_phase_petal_return_component {d p q:ℕ}(hd:2≤d)(hq:2≤q){c:ℂ}
    (L:LittleReturn d c (p*q))(hKc:IsPreconnected (littleFill L))
    (hRet:(criticalIter d c)^[p*q] '' littleFill L=littleFill L)
    (i:Fin p)(j:Fin q):
    let f:=criticalIter d c
    let Q:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill L
    ∀a∈Q j,Q j=connectedComponentIn (f^[p]⁻¹'Q (childSuccessor hq j)) a:=by
  intro f Q a ha
  have hp:0<p:=i.pos
  have hPQ:0<p*q:=Nat.mul_pos hp (by omega)
  have hImage:f^[p] '' Q j=Q (childSuccessor hq j):=actual_phase_petal_return_image hq L hRet i j
  have hComp:=actual_periodic_little_phase_iterated_component hd hPQ L hKc hRet
    p (j.val*p+i.val+1) a ha
  have he:f^[p] '' Q j=f^[j.val*p+i.val+1+p] '' littleFill L:=by
    change f^[p] '' (f^[j.val*p+i.val+1] '' littleFill L)=_
    rw[←image_comp,←iterate_add,Nat.add_comm p]
  rw[←hImage,he]
  exact hComp

theorem actual_phase_child_return_image {d p q r:ℕ}(hq:2≤q)(hr:0<r){c:ℂ}
    (L:LittleReturn d c ((p*q)*r))
    (hRet:(criticalIter d c)^[(p*q)*r] '' littleFill L=littleFill L)
    (i:Fin p)(j:Fin q):
    ((criticalIter d c)^[p]) '' actualFlower L (childPhase i j)=
      actualFlower L (childPhase i (childSuccessor hq j)):=by
  let f:=criticalIter d c
  let P:=p*q
  apply subset_antisymm (actual_phase_child_successor hq hr L i j).image_subset
  intro z hz
  obtain ⟨l,w,hw,rfl⟩:=mem_iUnion.1 hz
  by_cases hj:j.val+1<q
  · have hs:(childSuccessor hq j).val=j.val+1:=by simp[childSuccessor,hj]
    let u:=f^[l.val*P+(j.val*p+i.val)+1] w
    refine ⟨u,mem_iUnion.2 ⟨l,w,hw,by change f^[l.val*P+(j.val*p+i.val)+1] w=u; rfl⟩,?_⟩
    change f^[p] (f^[l.val*P+(j.val*p+i.val)+1] w)=f^[l.val*P+((childSuccessor hq j).val*p+i.val)+1] w
    rw[←iterate_add_apply,hs,show p+(l.val*P+(j.val*p+i.val)+1)=l.val*P+((j.val+1)*p+i.val)+1 by
      rw[Nat.add_mul,one_mul];omega]
  · have hjQ:j.val+1=q:=by have:=j.isLt;omega
    have hjP:j.val*p+p=P:=by rw[←Nat.succ_mul,show j.val.succ=q from hjQ,Nat.mul_comm]
    have hs:(childSuccessor hq j).val=0:=by simp[childSuccessor,hj]
    by_cases hl:l.val=0
    · obtain ⟨w',hw',hww⟩:w∈f^[(p*q)*r] '' littleFill L:=hRet.symm ▸ hw
      let l':Fin r:=⟨r-1,by omega⟩
      let u:=f^[l'.val*P+(j.val*p+i.val)+1] w'
      refine ⟨u,mem_iUnion.2 ⟨l',w',hw',by change f^[l'.val*P+(j.val*p+i.val)+1] w'=u; rfl⟩,?_⟩
      change f^[p] (f^[l'.val*P+(j.val*p+i.val)+1] w')=f^[l.val*P+((childSuccessor hq j).val*p+i.val)+1] w
      rw[←iterate_add_apply,hl,hs,zero_mul,zero_mul,zero_add,zero_add,←hww]
      rw[←iterate_add_apply]
      congr 1
      have H:(r-1)*P+P=P*r:=by rw[←Nat.succ_mul,show (r-1).succ=r by omega,Nat.mul_comm]
      dsimp[l',P] at H ⊢
      dsimp[P] at hjP
      omega
    · let l':Fin r:=⟨l.val-1,by have:=l.isLt;omega⟩
      let u:=f^[l'.val*P+(j.val*p+i.val)+1] w
      refine ⟨u,mem_iUnion.2 ⟨l',w,hw,by change f^[l'.val*P+(j.val*p+i.val)+1] w=u; rfl⟩,?_⟩
      change f^[p] (f^[l'.val*P+(j.val*p+i.val)+1] w)=f^[l.val*P+((childSuccessor hq j).val*p+i.val)+1] w
      rw[←iterate_add_apply,hs,zero_mul,zero_add]
      congr 1
      have H:(l.val-1)*P+P=l.val*P:=by rw[←Nat.succ_mul,show (l.val-1).succ=l.val by omega]
      dsimp[l'] at H ⊢
      omega

end GeneralMultibrot.ActualNormalizedFilledEnd
