/- Source-only: same original ordered vertices give identical old
position words after transport by the exact equal edge count. This
retains repeated labels as distinct positions. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
public import GeneralMultibrot.ActualPrimitiveTopBlockIdentity
@[expose] public section
noncomputable section
open Set Function Finset
open GeneralMultibrot.ActualPrimitiveOlderBlockIndices
open GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
open GeneralMultibrot.ActualPrimitiveTopBlockIdentity
namespace GeneralMultibrot.ActualPrimitiveEqualOldPositions
variable {n n':ℕ}(hn:0<n)(hn':0<n')(hN:n=n')
variable (V:Set (Fin (n+1)))(V':Set (Fin (n'+1)))
variable (h0:0∈V)(h1:Fin.last n∈V)(h0':0∈V')(h1':Fin.last n'∈V')
variable (hSame:∀j:Fin (n+1), j∈V↔Fin.cast (congrArg (·+1) hN) j∈V')
include hN hSame in
theorem actual_old_positions_count:count V=count V':=by
  subst n'
  have he:V=V':=by
    ext j
    simpa only[Fin.cast_refl,id_eq] using hSame j
  rw[he]
variable (j:Fin (count V))(j':Fin (count V'))(hj:j.val=j'.val)
include hN hSame hj in
theorem actual_old_positions_edges:
    (first V hn h0 h1 j).val=(first V' hn' h0' h1' j').val∧
    (last V hn h0 h1 j).val=(last V' hn' h0' h1' j').val:=by
  subst n'
  have he:V=V':=by
    ext i
    simpa only[Fin.cast_refl,id_eq] using hSame i
  subst V'
  have he':j=j':=Fin.ext hj
  subst j'
  exact ⟨rfl,rfl⟩

/- Subdividing a lower block into *all* top vertices fixes exactly
the consecutive original edge interval. Even if some coarser
compact becomes trivial, this interval is unchanged. -/
variable (W:Set (Fin (n+1)))(hW:W=univ)(hVW:V⊆W)
variable (SV:Subdivision hn V W hVW h0 h1 j)
include hW in
theorem actual_subdivision_top_left:
    SV.l.val=(first V hn h0 h1 j).val:=by
  have h:=SV.left
  have h':(pos W hn (hVW h0) (hVW h1) SV.l).val=SV.l.val:=
    actual_pos_univ hn W hW (hVW h0) (hVW h1) SV.l
  exact h'.symm.trans (congrArg Fin.val h)
include hW in
theorem actual_subdivision_top_right:
    SV.r.val=(last V hn h0 h1 j).val+1:=by
  have h:=SV.right
  have h':(pos W hn (hVW h0) (hVW h1) SV.r).val=SV.r.val:=
    actual_pos_univ hn W hW (hVW h0) (hVW h1) SV.r
  have hR:=last_succ_eq V hn h0 h1 j
  have he:SV.r.val=((last V hn h0 h1 j).succ:Fin (n+1)).val:=
    h'.symm.trans ((congrArg Fin.val h).trans (congrArg Fin.val hR).symm)
  exact he
end GeneralMultibrot.ActualPrimitiveEqualOldPositions
