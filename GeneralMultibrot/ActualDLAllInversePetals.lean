/-
Exact full inverse component identities for all periodic residues
and arbitrary additional backward times. The fat chain is thereby
an actual component of every applicable finite return preimage,
not merely a subset of that preimage.
-/
module
public import GeneralMultibrot.ActualDLTrueChainComponents
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLTrueChainComponents GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLAllInversePetals
set_option maxHeartbeats 1200000

/-- Complete component composition for a literal forward sequence
of compact connected polynomial inverse components. -/
theorem actual_sequence_component_for_every_iterate {d:ℕ}{c:ℂ}
    (C:ℕ→Set ℂ)
    (hMap:∀i,MapsTo (criticalIter d c) (C i) (C (i+1)))
    (hComp:∀i,∀x∈C i,C i=connectedComponentIn ((criticalIter d c)⁻¹' C (i+1)) x):
    ∀t i,∀x∈C i,C i=connectedComponentIn (((criticalIter d c)^[t])⁻¹' C (i+t)) x:=by
  let f:=criticalIter d c
  intro t
  induction t with
  | zero=>intro i x hx;have h:=hComp i x hx;have hp:IsPreconnected (C i):=h.symm ▸ isPreconnected_connectedComponentIn
          simpa only[Nat.add_zero,iterate_zero,preimage_id] using (hp.connectedComponentIn hx).symm
  | succ t ih=>
    intro i x hx
    have hfx:f x∈C (i+1):=hMap i hx
    have he:=ih (i+1) (f x) hfx
    have hFx:f^[t] (f x)∈C (i+1+t):=
      (show f x∈(f^[t])⁻¹'C (i+1+t) from connectedComponentIn_subset _ _ (he ▸ hfx))
    have h:=actual_inverse_component_compose (F:=f) (G:=f^[t]) (by simpa only[iterate_one] using return_continuous d c 1) hFx
    rw[show i+t.succ=i+1+t by omega,iterate_succ,h,←he]
    exact hComp i x hx

/-- Every arbitrarily iterated periodic residue is the complete
component of the appropriate later-phase full preimage. -/
theorem actual_periodic_little_phase_iterated_component {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}
    (L:LittleReturn d c n)(hKc:IsPreconnected (littleFill L))
    (hRet:(criticalIter d c)^[n] ''littleFill L=littleFill L):
    ∀t i,∀x∈((criticalIter d c)^[i] ''littleFill L),
      (criticalIter d c)^[i] ''littleFill L=
        connectedComponentIn (((criticalIter d c)^[t])⁻¹'((criticalIter d c)^[i+t] ''littleFill L)) x:=by
  let f:=criticalIter d c
  let K:=littleFill L
  let C:ℕ→Set ℂ:=fun i=>f^[i] ''K
  have hMod(i:ℕ):C i=C (i%n):=by
    change f^[i] ''K=f^[i%n] ''K
    have hAll(j:ℕ):(f^[n])^[j] ''K=K:=by
      induction j with
      | zero=>simp
      | succ j ih=>rw[iterate_succ',image_comp,ih,hRet]
    conv_lhs=>rw[show i=i%n+n*(i/n) from (Nat.mod_add_div i n).symm]
    rw[iterate_add,image_comp,iterate_mul,hAll]
  have hNext(i:ℕ):C (i+1)=C (i%n+1):=by
    change f^[i+1] ''K=f^[i%n+1] ''K
    rw[iterate_succ',iterate_succ',image_comp,image_comp,show f^[i] ''K=C i from rfl,hMod,show C (i%n)=f^[i%n] ''K from rfl]
  have hMap:∀i,MapsTo f (C i) (C (i+1)):=by
    intro i;change MapsTo f (f^[i] ''K) (f^[i+1] ''K)
    rw[iterate_succ',image_comp]
    exact fun z hz=>mem_image_of_mem _ hz
  have hComp:∀i,∀x∈C i,C i=connectedComponentIn (f⁻¹' C (i+1)) x:=by
    intro i x hx
    rw[hMod i,hNext]
    exact actual_periodic_little_phase_one_step_component hd hn L hKc hRet (i%n) (Nat.mod_lt _ hn) x (show x∈C (i%n) from hMod i ▸ hx)
  exact actual_sequence_component_for_every_iterate C hMap hComp

/-- Once the literal inverse chain P_t maps onto the genuine
periodic phase C_0, all its petals remain complete inverse
components under any longer prescribed pullback time. -/
theorem actual_backward_petal_at_larger_time {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}
    (L:LittleReturn d c n)(hKc:IsPreconnected (littleFill L))
    (hRet:(criticalIter d c)^[n] ''littleFill L=littleFill L)
    (P:ℕ→Set ℂ)(h0:P 0=littleFill L)
    (hMap:∀t,∀x∈P t,(criticalIter d c)^[t] x∈P 0)
    (hComp:∀t,∀x∈P t,P t=connectedComponentIn (((criticalIter d c)^[t])⁻¹'P 0) x):
    ∀t m,t≤m→∀x∈P t,P t=connectedComponentIn (((criticalIter d c)^[m])⁻¹'((criticalIter d c)^[m-t] ''littleFill L)) x:=by
  let f:=criticalIter d c
  let K:=littleFill L
  intro t m htm x hx
  have hxK:f^[t] x∈K:=by change f^[t] x∈littleFill L;rw[←h0];exact hMap t x hx
  have hKcomp:=actual_periodic_little_phase_iterated_component hd hn L hKc hRet (m-t) 0
    (f^[t] x) (by simpa using hxK)
  have hKcomp':K=connectedComponentIn ((f^[m-t])⁻¹'(f^[m-t] ''K)) (f^[t] x):=by simpa only[iterate_zero,image_id,zero_add] using hKcomp
  have hmem:f^[m-t] (f^[t] x)∈f^[m-t] ''K:=mem_image_of_mem _ hxK
  have he:=actual_inverse_component_compose (F:=f^[t]) (G:=f^[m-t]) (return_continuous d c t) hmem
  have hm:m=(m-t)+t:=(Nat.sub_add_cancel htm).symm
  nth_rw 1 [hm]
  rw[iterate_add,he,←hKcomp']
  change P t=connectedComponentIn ((f^[t])⁻¹'littleFill L) x
  rw[←h0]
  exact hComp t x hx

end GeneralMultibrot.ActualDLAllInversePetals
