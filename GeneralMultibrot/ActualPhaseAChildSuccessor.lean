/- All q actual child phases have a single exact cyclic successor. -/
module
public import GeneralMultibrot.ActualPhaseAChildCycle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
namespace GeneralMultibrot.ActualCircleEnergySeparation

def childSuccessor {q:ℕ}(hq:2≤q)(j:Fin q):Fin q:=
  if hj:j.val+1<q then ⟨j.val+1,hj⟩ else ⟨0,by omega⟩

theorem childSuccessor_injective {q:ℕ}(hq:2≤q):Injective (childSuccessor hq):=by
  intro j k he
  have H:=congrArg Fin.val he
  unfold childSuccessor at H
  split at H <;> split at H <;> simp_all <;> apply Fin.ext <;> omega

theorem childSuccessor_zero_val {q:ℕ}(hq:2≤q):
    (childSuccessor hq ⟨0,by omega⟩).val=1:=by
  simp [childSuccessor,show 0+1<q by omega]

theorem actual_phase_child_successor {d p q r:ℕ}{c:ℂ}(hq:2≤q)(hr:0<r)
    (L:LittleReturn d c ((p*q)*r))(i:Fin p)(j:Fin q):
    MapsTo ((criticalIter d c)^[p])
      (actualFlower L (childPhase i j)) (actualFlower L (childPhase i (childSuccessor hq j))):=by
  let f:=criticalIter d c
  let P:=p*q
  by_cases hj:j.val+1<q
  · let k:Fin q:=⟨j.val+1,hj⟩
    have hk:childSuccessor hq j=k:=by simp [childSuccessor,hj,k]
    rw [hk]
    intro z hz
    obtain ⟨l,w,hw,rfl⟩:=mem_iUnion.1 hz
    apply mem_iUnion.2
    refine ⟨l,w,hw,?_⟩
    change f^[l.val*P+(k.val*p+i.val)+1] w=f^[p] (f^[l.val*P+(j.val*p+i.val)+1] w)
    rw [←iterate_add_apply,show p+(l.val*P+(j.val*p+i.val)+1)=l.val*P+(k.val*p+i.val)+1 by dsimp[k];rw [Nat.add_mul,one_mul];omega]
  · have hjQ:j.val+1=q:=by have:=j.isLt;omega
    let k:Fin q:=⟨0,by omega⟩
    have hk:childSuccessor hq j=k:=by simp [childSuccessor,hj,k]
    rw [hk]
    intro z hz
    obtain ⟨l,w,hw,rfl⟩:=mem_iUnion.1 hz
    have he:p+(l.val*P+(j.val*p+i.val)+1)=(l.val+1)*P+i.val+1:=by
      have hjP:j.val*p+p=P:=by rw [←Nat.succ_mul,show j.val.succ=q from hjQ];exact Nat.mul_comm q p
      rw [Nat.add_mul,one_mul]
      omega
    change f^[p] (f^[l.val*P+(j.val*p+i.val)+1] w)∈actualFlower L (childPhase i k)
    rw [←iterate_add_apply,he]
    by_cases hl:l.val+1<r
    · let l':Fin r:=⟨l.val+1,hl⟩
      apply mem_iUnion.2
      exact ⟨l',w,hw,by change f^[l'.val*P+(k.val*p+i.val)+1] w=_;simp [l',k]⟩
    · have hlR:l.val+1=r:=by have:=l.isLt;omega
      rw [hlR,Nat.mul_comm r P,show P*r+i.val+1=(i.val+1)+P*r by omega,iterate_add_apply]
      apply mem_iUnion.2
      exact ⟨⟨0,hr⟩,f^[P*r] w,littleFill_return_invariant L hw,by
        change f^[0*P+(k.val*p+i.val)+1] (f^[P*r] w)=_
        simp [k]⟩

end GeneralMultibrot.ActualCircleEnergySeparation
