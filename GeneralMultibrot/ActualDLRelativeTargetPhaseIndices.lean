/- Exact positive-phase target indexing under the true old
relative p-return. The child level uses actual absolute
period p*q and its value-phase index j (the filled image
uses exponent j+1). The same arithmetic identifies every
third-level central petal residue in the thin pruning. -/
module
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualDLTreeHybridCorrespondence
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualDLTreeHybridCorrespondence
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
set_option maxHeartbeats 1300000

def targetPhase {p q:ℕ}(hp:0<p)(hq:0<q)(i:Fin p)(u:ℕ):Fin (p*q):=
  absPhase hp i.isLt ⟨u%q,Nat.mod_lt _ hq⟩

theorem actual_relative_target_phase_image {d p q:ℕ}(hp:0<p)(hq:0<q){c:ℂ}
    (L:LittleReturn d c (p*q))(hRet:(criticalIter d c)^[p*q] ''littleFill L=littleFill L)
    (i:Fin p)(u:ℕ):
    (criticalIter d c)^[u*p+i.val+1] ''littleFill L=
      (criticalIter d c)^[(targetPhase hp hq i u).val+1] ''littleFill L:=by
  let f:=criticalIter d c
  have hu:u%q+q*(u/q)=u:=Nat.mod_add_div u q
  have he:u*p+i.val+1=(targetPhase hp hq i u).val+1+(p*q)*(u/q):=by
    change u*p+i.val+1=(u%q)*p+i.val+1+(p*q)*(u/q)
    conv_lhs=>rw[←hu]
    ring
  rw[he,iterate_add,image_comp,actual_return_cycle_image L hRet]

theorem actual_relative_target_phase_old_residue {p q:ℕ}(hp:0<p)(hq:0<q)(i:Fin p)(u:ℕ):
    (targetPhase hp hq i u).val%p=i.val:=by
  change ((u%q)*p+i.val)%p=i.val
  simp[Nat.mod_eq_of_lt i.isLt]

theorem actual_relative_target_phase_outer_residue {p q m:ℕ}(hp:0<p)(hq:0<q)(hm:m∣p)(i:Fin p)(u:ℕ):
    (targetPhase hp hq i u).val%m=i.val%m:=by
  have he:=actual_relative_target_phase_old_residue hp hq i u
  rw[←he,Nat.mod_mod_of_dvd _ hm]

/-- Every central level-three petal has exactly the selected
level-two residue, not merely the same symbolic label. -/
theorem actual_relative_thin_target_residue {p q r:ℕ}(hp:0<p)(hq:0<q)(hr:0<r)(i:Fin p)(j:ℕ):
    (targetPhase hp (Nat.mul_pos hq hr) i (q*r-1+q*j)).val%(p*q)=(q-1)*p+i.val:=by
  have hqDiv:q∣q*r:=dvd_mul_right _ _
  have hu:(q*r-1+q*j)%q=q-1:=by
    have he:q*r-1+q*j=q*(r-1+j)+(q-1):=by
      rw[Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_one]
      have hqr:q≤q*r:=by simpa using Nat.mul_le_mul_left q hr
      omega
    rw[he,Nat.add_mod,Nat.mul_mod_right,zero_add]
    simp only [Nat.mod_mod, Nat.mod_eq_of_lt (show q-1<q by omega)]
  let u:=q*r-1+q*j
  have hDiv:p*q∣p*(q*r):=⟨r,by ring⟩
  have hMain:(targetPhase hp (Nat.mul_pos hq hr) i u).val%(p*q)=((u%q)*p+i.val):=by
    change ((u%(q*r))*p+i.val)%(p*q)=_
    have he:u%(q*r)=(u%(q*r))%q+q*((u%(q*r))/q):=(Nat.mod_add_div (u%(q*r)) q).symm
    have hM:(u%(q*r))%q=u%q:=Nat.mod_mod_of_dvd _ hqDiv
    conv_lhs=>rw[he,hM]
    have hAr:(u%q+q*(u%(q*r)/q))*p+i.val=((u%(q*r)/q)*(p*q))+(u%q)*p+i.val:=by ring
    rw[hAr]
    have hLt:(u%q)*p+i.val<p*q:=by
      calc
        (u%q)*p+i.val<(u%q)*p+p:=Nat.add_lt_add_left i.isLt _
        _=(u%q+1)*p:=by ring
        _≤p*q:=by rw[Nat.mul_comm p q];exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hq)
    rw[show (u%(q*r)/q)*(p*q)+(u%q)*p+i.val=(u%(q*r)/q)*(p*q)+((u%q)*p+i.val) by ring]
    rw[Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hLt]
  rw[show q*r-1+q*j=u from rfl,hMain]
  dsimp[u]
  rw[hu]

end GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
