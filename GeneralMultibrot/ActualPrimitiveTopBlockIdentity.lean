/- Source-only: when all true original vertices are present at
the prepared top generation, old blocks are exactly the original
certified retained raw edges, with identical first/last indices. -/
module
public import GeneralMultibrot.ActualPrimitiveOlderBlockIndices
@[expose] public section
noncomputable section
open Set Function Finset
open GeneralMultibrot.ActualPrimitiveOlderBlockIndices
namespace GeneralMultibrot.ActualPrimitiveTopBlockIdentity
variable {n:ℕ}(hn:0<n)(V:Set (Fin (n+1)))(hV:V=univ)
variable (h0:0∈V)(h1:Fin.last n∈V)
include hV in
theorem actual_count_univ:count V=n:=by
  have he:positions V=(Finset.univ:Finset (Fin (n+1))):=by ext j;rw[positions_mem,hV];simp
  rw[count,he,Finset.card_univ,Fintype.card_fin];omega
include hV in
theorem actual_pos_univ(i:Fin (count V+1)):(pos V hn h0 h1 i).val=i.val:=by
  let e:Fin (count V+1)→Fin (n+1):=fun j=>⟨j.val,by
    simpa only[actual_count_univ V hV] using j.isLt⟩
  have hMono:StrictMono e:=fun i j hij=>hij
  have hp:∀i,e i∈positions V:=fun j=>(positions_mem V _).2 (hV.symm ▸ mem_univ _)
  have he:e=pos V hn h0 h1:=by
    exact Finset.orderEmbOfFin_unique _ hp hMono
  exact (congrArg Fin.val (congrFun he i)).symm
include hV in
theorem actual_first_univ(i:Fin (count V)):(first V hn h0 h1 i).val=i.val:=
  actual_pos_univ hn V hV h0 h1 i.castSucc
include hV in
theorem actual_last_univ(i:Fin (count V)):(last V hn h0 h1 i).val=i.val:=by
  change (pos V hn h0 h1 i.succ).val-1=i.val
  rw[actual_pos_univ hn V hV h0 h1 i.succ];simp
end GeneralMultibrot.ActualPrimitiveTopBlockIdentity
