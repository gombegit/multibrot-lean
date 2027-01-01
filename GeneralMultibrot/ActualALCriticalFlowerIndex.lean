/- The actual Phase A critical residue uses the +1 value-phase
convention, whereas the critical fan and periodic vertical descent
use physical zero-based petal exponents. This is their exact
identification by the true full return on the little fill. -/
module
public import GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
@[expose] public section
open Set Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualALBushTopology
open GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualPhaseAFinePeriodicDegree
noncomputable section
namespace GeneralMultibrot.ActualALCriticalFlowerIndex
set_option maxHeartbeats 1300000

theorem actual_critical_flower_zero_based {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q){c:ℂ}
    (L:LittleReturn d c (p*q))(R:ReturnGeom L):
    actualFlower L (⟨p-1,by omega⟩:Fin p)=
      bush (fun j:Fin q=>(criticalIter d c)^[j.val*p] '' littleFill L):=by
  let f:=criticalIter d c
  have hReturn:f^[p*q] '' littleFill L=littleFill L:=actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero
  let A:Fin q→Set ℂ:=fun j=>f^[j.val*p] '' littleFill L
  let B:Fin q→Set ℂ:=fun j=>f^[(j.val+1)*p] '' littleFill L
  have hB:actualFlower L (⟨p-1,by omega⟩:Fin p)=⋃j,B j:=by
    unfold actualFlower
    apply iUnion_congr
    intro j
    change f^[j.val*p+(p-1)+1] '' littleFill L=f^[(j.val+1)*p] '' littleFill L
    rw[Nat.add_mul,one_mul,show j.val*p+(p-1)+1=j.val*p+p by omega]
  rw[hB]
  change (⋃j,B j)=⋃j,A j
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    by_cases h:j.val+1<q
    · exact mem_iUnion.2 ⟨⟨j.val+1,h⟩,hj⟩
    · have he:j.val+1=q:=by have:=j.isLt;omega
      refine mem_iUnion.2 ⟨⟨0,hq⟩,?_⟩
      change z∈f^[0*p] '' littleFill L
      simp only[zero_mul,iterate_zero,image_id]
      change z∈f^[(j.val+1)*p] '' littleFill L at hj
      rwa[he,Nat.mul_comm q p,hReturn] at hj
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    by_cases h:j.val=0
    · refine mem_iUnion.2 ⟨⟨q-1,by omega⟩,?_⟩
      change z∈f^[(q-1+1)*p] '' littleFill L
      change z∈f^[j.val*p] '' littleFill L at hj
      rw[show q-1+1=q by omega,Nat.mul_comm q p,hReturn]
      simpa only[h,zero_mul,iterate_zero,image_id] using hj
    · refine mem_iUnion.2 ⟨⟨j.val-1,by have:=j.isLt;omega⟩,?_⟩
      change z∈f^[(j.val-1+1)*p] '' littleFill L
      rw[show j.val-1+1=j.val by omega]
      exact hj

theorem actual_critical_flower_successor_zero {p:ℕ}(hp:0<p):
    finRotate p (⟨p-1,by omega⟩:Fin p)=⟨0,hp⟩:=by
  cases p with
  | zero=>omega
  | succ n=>
    have he:(⟨n+1-1,by omega⟩:Fin (n+1))=Fin.last n:=Fin.ext (by simp)
    rw[he,finRotate_last]
    rfl

end GeneralMultibrot.ActualALCriticalFlowerIndex
