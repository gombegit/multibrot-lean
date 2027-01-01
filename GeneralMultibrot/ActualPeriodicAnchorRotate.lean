/- A genuine periodic dividing anchor at every physical phase
follows the exact same finite rotation as its physical flower. -/
module
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_periodic_anchor_rotate {p:ℕ}{F:ℂ→ℂ}{a:ℂ}
    (hp:0<p)(hPer:F^[p] a=a):
    ∀t:ℕ,∀i:Fin p,F^[t] (F^[i.val] a)=F^[(((finRotate p:Fin p→Fin p)^[t]) i).val] a:=by
  haveI:NeZero p:=⟨hp.ne'⟩
  have hOne:∀i:Fin p,F (F^[i.val] a)=F^[(finRotate p i).val] a:=by
    intro i
    rw[←iterate_succ_apply' F]
    change F^[i.val+1] a=F^[(finRotate p i).val] a
    by_cases h:i.val+1<p
    · have eq:(finRotate p i).val=i.val+1:=by rw[finRotate_apply,Fin.val_add_one_of_lt' h]
      rw[eq]
    · have hi:i.val+1=p:=by have:=i.isLt;omega
      have he:(finRotate p i).val=0:=by
        cases p with
        | zero=>omega
        | succ n=>
          have ht:i=Fin.last n:=Fin.ext (by simp;omega)
          rw[ht,finRotate_last];rfl
      rw[hi,he,hPer,iterate_zero_apply]
  intro t
  induction t with
  | zero=>intro i;rfl
  | succ t ih=>
    intro i
    rw[iterate_succ_apply',ih,iterate_succ_apply',hOne]

end GeneralMultibrot.ActualNormalizedFilledEnd
