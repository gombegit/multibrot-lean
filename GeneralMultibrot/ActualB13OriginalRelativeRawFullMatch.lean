/- Specialize the complete original raw-fiber model ray match
to the literal N(i+1)-1 residue of one genuine satellite
step. The full-return image lands in the actual old relative
mark orbit, by the true periodic wrap. Its source phase lies
inside the original prefix little fill by the exact N-return
iteration. All regularity and periodic-envelope data come
from the actual divider and its common characteristic ray. -/
module
public import GeneralMultibrot.ActualB13OriginalRawFiberFullMatch
public import GeneralMultibrot.ActualB13OriginalRelativeResidueWrap
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_local_marked_strip_filled_cast_range {d m:ℕ}{hd:2≤d}{a y:ℂ}{A B H:ℝ}
    {K K' W:Set ℂ}(he:K=K')(R:MarkedStrip hd a m y A B H K W):
    range ((he ▸ R:MarkedStrip hd a m y A B H K' W).x)=range R.x:=by subst K';rfl

theorem actual_local_little_return_period_cast {d n n':ℕ}{a:ℂ}(he:n=n')(L:LittleReturn d a n):
    littleFill (he ▸ L:LittleReturn d a n')=littleFill L:=by subst n';rfl

theorem actual_original_relative_raw_full_match {d N p q:ℕ}(hd:2≤d)(hN:0<N)(hp:0<p)(hq:0<q)
    {a y:ℂ}(ha:a∈RepellingInfinite d)
    (T:TrackedReturn d hd a N)(Ca:ModelChart T)
    (P:MarkedReturnData d (N*(p*q)) a)
    (hSub:littleFill P.L⊆littleFill T.L)
    (hy:ExactPeriodicPoint d a y (N*p))(hyK:y∈criticalIter d a '' littleFill P.L)
    {A B H:ℝ}(hA:A∈landingAngles d hd a y)(hFix:(phaseAngle A)^(d^(N*(p*q)))=phaseAngle A)
    (i:Fin (p*q)){W:Set ℂ}
    (R:MarkedStrip hd a (N*(p*q)-(N*(i.val+1)-1)) y A B H
      ((criticalIter d a)^[N*(i.val+1)] '' littleFill P.L) W)
    (hMatch:let V:=range (fun j:Fin p=>(criticalIter d a)^[N*(j.val+1)]
      ((criticalIter d a)^[N*p-1] y))
      TrueGlobalMarkMatch hd a Ca.a Ca.J V (Ca.J '' V)):
    range R.x⊆littleFill T.L∧
      TrueGlobalMarkMatch hd a Ca.a Ca.J (range R.x) (Ca.J '' range R.x):=by
  let f:=criticalIter d a
  let t:=N*(i.val+1)-1
  let z₀:=f^[N*p-1] y
  let V:=range (fun j:Fin p=>f^[N*(j.val+1)] z₀)
  have hPos:0<N*(i.val+1):=Nat.mul_pos hN (by omega)
  have hT:t+1=N*(i.val+1):=by dsimp[t];omega
  have ht:t<N*(p*q):=by
    have hi:N*(i.val+1)≤N*(p*q):=Nat.mul_le_mul_left N (by have:=i.isLt;omega)
    dsimp[t];omega
  have hYP:f^[N*(p*q)] y=y:=by
    rw[←Nat.mul_assoc]
    exact (show IsPeriodicPt f (N*p) y from hy.periodic.2).mul_const q
  have hKsub:f^[t+1] '' littleFill P.L⊆littleFill T.L:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[hT,Function.iterate_mul]
    exact (show MapsTo (f^[N]) (littleFill T.L) (littleFill T.L) from
      fun _ hw=>littleFill_return_invariant T.L hw).iterate _ (hSub hz)
  have hz0:z₀∈littleFill P.L:=by
    let P':LittleReturn d a ((N*p)*q):=(Nat.mul_assoc N p q).symm ▸ P.L
    have hCast:littleFill P'=littleFill P.L:=actual_local_little_return_period_cast (Nat.mul_assoc N p q).symm P.L
    have hyK':y∈f '' littleFill P':=by rwa[hCast]
    have hZ:=actual_original_stage_zero_anchor_in_child (Nat.mul_pos hN hp) hq P' hy.periodic.2 hyK'
    rwa[hCast] at hZ
  have hVsub:V⊆littleFill T.L:=by
    rintro _ ⟨j,rfl⟩
    change f^[N*(j.val+1)] z₀∈littleFill T.L
    rw[Function.iterate_mul]
    exact (show MapsTo (f^[N]) (littleFill T.L) (littleFill T.L) from
      fun _ hw=>littleFill_return_invariant T.L hw).iterate _ (hSub hz0)
  have hwV:f^[t] y∈V:=actual_original_relative_residue_mem_old_orbit hN hp hy.periodic.2 i.val
  have hEq:f^[N*(i.val+1)] '' littleFill P.L=f^[t+1] '' littleFill P.L:=by rw[hT]
  let hR':MarkedStrip hd a (N*(p*q)-t) y A B H (f^[t+1] '' littleFill P.L) W:=hEq ▸ R
  have hX:range R.x⊆littleFill T.L:=by
    intro z hz
    have hK:z∈f^[N*(i.val+1)] '' littleFill P.L:=(R.filled_fiber ▸ hz).1
    rw[hT] at hKsub
    exact hKsub hK
  have hG:=actual_original_raw_fiber_full_match hd hN (Nat.mul_pos hp hq) ht ha T Ca P hy hYP hyK
    hR' hA hFix hKsub hVsub hMatch hwV (mem_image_of_mem Ca.J hwV)
  exact ⟨hX,by
    have he:range hR'.x=range R.x:=actual_local_marked_strip_filled_cast_range hEq R
    rwa[he] at hG⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
