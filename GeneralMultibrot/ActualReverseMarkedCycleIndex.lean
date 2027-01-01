/- The literal backward enumeration of a finite true child cycle.
One first calibrated deck change is retained, then the SAME
holomorphic inverse is iterated. The critical relative step cannot
be missed by this enumeration. -/
module
public import GeneralMultibrot.ActualMarkedCycleContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

def reverseChildIndex {q:ℕ}(hq:2≤q)(i:ℕ):Fin q:=⟨(q-i)%q,Nat.mod_lt _ (by omega)⟩

theorem reverseChildIndex_zero {q:ℕ}(hq:2≤q):reverseChildIndex hq 0=⟨0,by omega⟩:=by
  apply Fin.ext;simp[reverseChildIndex]

theorem reverseChildIndex_last {q:ℕ}(hq:2≤q):reverseChildIndex hq q=reverseChildIndex hq 0:=by
  apply Fin.ext;simp[reverseChildIndex]

theorem reverseChildIndex_step {q:ℕ}(hq:2≤q){i:ℕ}(hi:i<q):
    childSuccessor hq (reverseChildIndex hq (i+1))=reverseChildIndex hq i:=by
  apply Fin.ext
  rw[childSuccessor_val_mod]
  change ((q-(i+1))%q+1)%q=(q-i)%q
  rw[Nat.mod_add_mod,show q-(i+1)+1=q-i by omega]

theorem reverseChildIndex_all {q:ℕ}(hq:2≤q)(j:Fin q):
    ∃i<q,reverseChildIndex hq (i+1)=j:=by
  let i:=q-(j.val+1)
  refine ⟨i,by dsimp[i];have:=j.isLt;omega,Fin.ext ?_⟩
  change (q-(i+1))%q=j.val
  rw[show q-(i+1)=j.val by dsimp[i];have:=j.isLt;omega,Nat.mod_eq_of_lt j.isLt]

theorem actual_first_deck_then_literal_inverse_path {X:Set ℂ}{I D:ℂ→ℂ}
    (hIm:MapsTo I (ball 0 1) (ball 0 1))(hDm:MapsTo D (ball 0 1) (ball 0 1))
    {u v:ℂ}(hu:u∈ball (0:ℂ) 1)(hv:v=D u):
    let path:ℕ→ℂ:=fun j=>if j=0 then u else (I^[j]) v
    let G:ℕ→ℂ→ℂ:=fun j=>if j=0 then I∘D else I
    (∀j,path j∈ball (0:ℂ) 1)∧∀j,path (j+1)=G j (path j):=by
  intro path G
  have hvM:v∈ball (0:ℂ) 1:=hv.symm ▸ hDm hu
  constructor
  · intro j
    by_cases hj:j=0
    · simpa[path,hj] using hu
    · simpa[path,hj] using (hIm.iterate j) hvM
  · intro j
    by_cases hj:j=0
    · subst j
      simp[path,G,hv]
    · simp only[path,G,hj,if_false,show j+1≠0 by omega]
      exact iterate_succ_apply' I j v

end GeneralMultibrot.ActualNormalizedFilledEnd
