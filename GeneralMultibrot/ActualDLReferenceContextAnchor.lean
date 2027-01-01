/- The common H1 divider for the actual two neighboring old
physical phases is carried to the SAME model normalized beta by
their genuine global positive-phase charts. Replacing the
polynomial-like domain by a smaller actual chart changes no
closed phase and no reference anchor. -/
module
public import GeneralMultibrot.ActualDLPhysicalMarkContext
public import GeneralMultibrot.ActualDLStateHostMaterial
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLStateHostMaterial
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

theorem actual_H4_context_state_anchor {d p q:ℕ}{hd:2 ≤ d}{c a:ℂ}
    {H:ℝ}{X:Set ℂ}{L:LittleReturn d c p}(S:CellSystem hd c H L X)
    (C:Context d p q hd c a)(hFill:littleFill C.P.L=littleFill L)
    {i:Fin p}(hI:C.i=i){J:ℂ≃ₜℂ}(hJ:C.J=J)
    (hc:c∈RepellingInfinite d)(hH:0<H):
    let α:=(criticalIter d c)^[i.val] S.y
    let β:=J ((criticalIter d c)^[p-1] S.y)
    C.K=(criticalIter d c)^[i.val+1] ''littleFill L ∧
      α∈C.K ∧ C.H α=β ∧ C.H.symm β=α ∧
      C.K\{α}⊆cell d hd c X H (S.sample i):=by
  let α:=(criticalIter d c)^[i.val] S.y
  let β:=J ((criticalIter d c)^[p-1] S.y)
  have hK:C.K=(criticalIter d c)^[i.val+1] ''littleFill L:=by rw [Context.K,hI,hFill]
  have hα:α∈C.K:=by
    rw [hK]
    have he:α∈X∩((criticalIter d c)^[i.val+1] ''littleFill L):=(S.contact i).symm ▸ mem_singleton _
    exact he.2
  have he:C.H α=β:=by
    rw [C.eq (C.Ksub hα),Function.comp_apply,hJ,hI]
    change J ((criticalIter d c)^[p-i.val-1] ((criticalIter d c)^[i.val] S.y))=β
    rw [←iterate_add_apply,show p-i.val-1+i.val=p-1 by have:=i.isLt;omega]
  refine ⟨hK,hα,he,by change C.H.symm β=α;rw [←he,C.H.symm_apply_apply],?_⟩
  rw [hK]
  exact actual_state_punctured_phase_in_host hd hc hH L S i

end GeneralMultibrot.ActualDLRealAttachment
