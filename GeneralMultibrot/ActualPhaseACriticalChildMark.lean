/- The actual critical point of each period-p return belongs to
a true child of the previous flower. Its critical time is exactly
p-(i+1), and its full value is on the successor child. -/
module
public import GeneralMultibrot.ActualPhaseAPetalReturnImages
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualPhaseARelativeAttachment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_phase_critical_child_mark {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c:ℂ}(N:LittleReturn d c ((p*q)*r))(G:ReturnGeom N)(i:Fin p):
    let f:=criticalIter d c
    let T:=fun j:Fin q=>actualFlower N (childPhase i j)
    ∃(j:Fin q)(b:ℂ),b∈T j∧f^[p-(i.val+1)] b=0∧f^[p] b∈T (childSuccessor hq j):=by
  intro f T
  have hRet:=actual_return_image_little_fill hd N G.Ueq G.Vconn G.Vbounded G.zero
  obtain ⟨w,hw,h0⟩:(0:ℂ)∈f^[(p*q)*r] '' littleFill N:=hRet.symm ▸ G.zero
  let j:Fin q:=⟨q-1,by omega⟩
  let l:Fin r:=⟨r-1,by omega⟩
  let m:=l.val*(p*q)+(j.val*p+i.val)+1
  let b:=f^[m] w
  have hb:b∈T j:=mem_iUnion.2 ⟨l,w,hw,rfl⟩
  have hSum:p-(i.val+1)+m=(p*q)*r:=by
    have hI:i.val+1≤p:=by have:=i.isLt;omega
    have hQ:(q-1)*p+p=p*q:=by
      rw[←Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm]
    have hR:(r-1)*(p*q)+(p*q)=(p*q)*r:=by
      rw[←Nat.succ_mul,show (r-1).succ=r by omega,Nat.mul_comm]
    dsimp[m,j,l];omega
  refine ⟨j,b,hb,?_,actual_phase_child_successor hq (by omega) N i j hb⟩
  change f^[p-(i.val+1)] (f^[m] w)=0
  rw[←iterate_add_apply,hSum];exact h0

end GeneralMultibrot.ActualNormalizedFilledEnd
