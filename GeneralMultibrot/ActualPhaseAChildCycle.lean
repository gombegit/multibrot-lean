/- The full actual child flowers over one physical parent are
permuted by the true base return. This is an exact membership
calculation preserving every one of the q child phases. -/
module
public import GeneralMultibrot.ActualFixedAllChildrenExteriorGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
namespace GeneralMultibrot.ActualCircleEnergySeparation

def childPhase {p q:ℕ}(i:Fin p)(j:Fin q):Fin (p*q):=
  ⟨j.val*p+i.val,by
    have H:(j.val+1)*p≤q*p:=Nat.mul_le_mul_right p j.isLt
    have ht:j.val*p+i.val<(j.val+1)*p:=by rw [Nat.add_mul,one_mul];omega
    exact ht.trans_le (by simpa [Nat.mul_comm] using H)⟩

theorem childPhase_injective {p q:ℕ}(i:Fin p):Injective (childPhase (q:=q) i):=by
  intro j k he
  have H:=congrArg Fin.val he
  change j.val*p+i.val=k.val*p+i.val at H
  have hp:0<p:=(Nat.zero_le i.val).trans_lt i.isLt
  have H':j.val*p=k.val*p:=Nat.add_right_cancel H
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp H')

theorem actual_phase_child_cycle {d p q r:ℕ}{c:ℂ}(hq:2≤q)(hr:0<r)
    (L:LittleReturn d c ((p*q)*r))(i:Fin p)(j:Fin q):
    ∃k:Fin q,k≠j∧MapsTo ((criticalIter d c)^[p])
      (actualFlower L (childPhase i j)) (actualFlower L (childPhase i k)):=by
  let f:=criticalIter d c
  let P:=p*q
  by_cases hj:j.val+1<q
  · let k:Fin q:=⟨j.val+1,hj⟩
    refine ⟨k,fun he=>by have e:=congrArg Fin.val he;dsimp[k] at e;omega,?_⟩
    intro z hz
    obtain ⟨l,w,hw,rfl⟩:=mem_iUnion.1 hz
    apply mem_iUnion.2
    refine ⟨l,w,hw,?_⟩
    change f^[l.val*P+(k.val*p+i.val)+1] w=f^[p] (f^[l.val*P+(j.val*p+i.val)+1] w)
    rw [←iterate_add_apply,show p+(l.val*P+(j.val*p+i.val)+1)=l.val*P+(k.val*p+i.val)+1 by dsimp[k];rw [Nat.add_mul,one_mul];omega]
  · have hjQ:j.val+1=q:=by have:=j.isLt;omega
    let k:Fin q:=⟨0,by omega⟩
    refine ⟨k,fun he=>by have e:=congrArg Fin.val he;dsimp[k] at e;omega,?_⟩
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
