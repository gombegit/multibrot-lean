/-
The literal thin target flower is indexed at the middle
periodic central phase (q−1)*p+i, including the positive-tail
q*r−1 shift of the chosen normalized old residue chart.
No independently chosen refined island may replace it.
-/
module
public import GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLThinTargetFlowerIndex
set_option maxHeartbeats 1600000

/-- The central middle-petal phase in one selected actual old
residue. This label is an absolute value-phase label. -/
def middlePhase {p q:ℕ}(hp:0<p)(hq:0<q)(i:Fin p):Fin (p*q):=
  ⟨(q-1)*p+i.val,by
    calc
      (q-1)*p+i.val<(q-1)*p+p:=Nat.add_lt_add_left i.isLt _
      _=p*q:=by rw[←Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm]⟩

/-- Match the full actual q-residue third-level bouquet with the
exact indexed actualFlower in the complete global refined family.
The q*r−1 shift simply permutes all r target petals after the
true full return, and no other phase is introduced. -/
theorem actual_relative_thin_target_flower_eq {d p q r:ℕ}{c:ℂ}(hp:0<p)(hq:0<q)(hr:0<r)
    (L:LittleReturn d c (p*(q*r)))(L':LittleReturn d c ((p*q)*r))
    (hFill:littleFill L'=littleFill L)
    (hRet:(criticalIter d c)^[p*(q*r)] ''littleFill L=littleFill L)
    (i:Fin p):
    (⋃j:Fin r,(criticalIter d c)^[(q*r-1+q*j.val)*p+i.val+1] ''littleFill L)
      =actualFlower L' (middlePhase hp hq i):=by
  let f:=criticalIter d c
  let K:=littleFill L
  let R:Fin r→Set ℂ:=fun j=>f^[(q*r-1+q*j.val)*p+i.val+1] ''K
  let Q:Fin r→Set ℂ:=fun j=>f^[j.val*(p*q)+(q-1)*p+i.val+1] ''K
  have hshift(j:Fin r):R j=Q ⟨(r-1+j.val)%r,Nat.mod_lt _ hr⟩:=by
    have he:q*r-1+q*j.val=q*(r-1+j.val)+(q-1):=by
      have hR:r-1+1=r:=by omega
      have hqR:q*(r-1)+q=q*r:=by rw[←Nat.mul_succ,show (r-1).succ=r by omega]
      rw[Nat.mul_add]
      omega
    have hAr:(q*r-1+q*j.val)*p+i.val+1=
      ((r-1+j.val)%r)*(p*q)+(q-1)*p+i.val+1+(p*(q*r))*((r-1+j.val)/r):=by
      rw[he]
      have hMod:(r-1+j.val)%r+r*((r-1+j.val)/r)=r-1+j.val:=Nat.mod_add_div _ _
      conv_lhs=>rw[←hMod]
      ring
    dsimp only [R,Q]
    rw[hAr,iterate_add,image_comp,actual_return_cycle_image L hRet]
  have hSurj:∀k:Fin r,∃j:Fin r,(r-1+j.val)%r=k.val:=by
    intro k
    by_cases h:k.val+1=r
    · refine ⟨⟨0,hr⟩,?_⟩
      rw[Nat.add_zero,Nat.mod_eq_of_lt (by omega:r-1<r)];omega
    · have hk:k.val+1<r:=by have:=k.isLt;omega
      refine ⟨⟨k.val+1,hk⟩,?_⟩
      rw[show r-1+(k.val+1)=r+k.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt k.isLt]
  have hEq:(⋃j:Fin r,R j)=⋃j:Fin r,Q j:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨_,hshift j ▸ hj⟩
    · intro hz
      obtain ⟨k,hk⟩:=mem_iUnion.1 hz
      obtain ⟨j,hj⟩:=hSurj k
      have hI:(⟨(r-1+j.val)%r,Nat.mod_lt _ hr⟩:Fin r)=k:=Fin.ext hj
      exact mem_iUnion.2 ⟨j,((hshift j).trans (congrArg Q hI)).symm ▸ hk⟩
  change (⋃j,R j)=⋃j:Fin r,f^[j.val*(p*q)+(middlePhase hp hq i).val+1] ''littleFill L'
  simpa only[hFill,Q,K,middlePhase,Nat.add_assoc] using hEq

end GeneralMultibrot.ActualDLThinTargetFlowerIndex
