/- Backward marked relative phase indices agree with the literal
absolute rotation of the next actual periodic flower. -/
module
public import GeneralMultibrot.ActualReverseMarkedCycleIndex
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualPhaseAChildCycle
@[expose] public section
noncomputable section
open Set Function Fin.NatCast
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_childPhase_rotate_parent {p q:ℕ}(hq:2≤q)(i:Fin p)(j:Fin q):
    ((finRotate (p*q):Fin (p*q)→Fin (p*q))^[p]) (childPhase i j)=
      childPhase i (childSuccessor hq j):=by
  have hp:0<p:=(Nat.zero_le i.val).trans_lt i.isLt
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  haveI:NeZero (p*q):=⟨hpq.ne'⟩
  have he:∀t:ℕ,∀i:Fin (p*q),((finRotate (p*q):Fin (p*q)→Fin (p*q))^[t]) i=i+(t:Fin (p*q)):=by
    intro t;induction t with
    | zero=>simp
    | succ t ih=>
      intro i;rw[iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  rw[he]
  apply Fin.ext
  rw[Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  change (j.val*p+i.val+p)%(p*q)=(childSuccessor hq j).val*p+i.val
  rw[childSuccessor_val_mod]
  by_cases h:j.val+1<q
  · have hh:j.val*p+i.val+p<(p*q):=by
      calc
        j.val*p+i.val+p < (j.val+2)*p := by rw[Nat.add_mul,show (2:ℕ)*p=p+p by omega];omega
        _≤p*q:=by rw[Nat.mul_comm p q];exact Nat.mul_le_mul_right p (by omega)
    rw[Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt hh,Nat.add_mul,one_mul]
    omega
  · have hj:j.val+1=q:=by have:=j.isLt;omega
    have hqp:p*q=j.val*p+p:=by
      calc
        p*q=q*p:=Nat.mul_comm _ _
        _=(j.val+1)*p:=congrArg (fun n:ℕ=>n*p) hj.symm
        _=j.val*p+p:=by rw[Nat.add_mul,one_mul]
    rw[hj,Nat.mod_self,zero_mul,zero_add]
    rw[show j.val*p+i.val+p=p*q+i.val by omega,Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (i.isLt.trans_le (Nat.le_mul_of_pos_right p (by omega)))

theorem actual_reverse_childPhase_rotate {p q:ℕ}(hq:2≤q)(i:Fin p){j:ℕ}(hj:j<q):
    ((finRotate (p*q):Fin (p*q)→Fin (p*q))^[p])
      (childPhase i (reverseChildIndex hq (j+1)))=childPhase i (reverseChildIndex hq j):=by
  rw[actual_childPhase_rotate_parent hq,reverseChildIndex_step hq hj]

end GeneralMultibrot.ActualNormalizedFilledEnd
