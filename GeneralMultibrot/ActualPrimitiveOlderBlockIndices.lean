/- Deterministic physical coarsening of a finite retained walk by its
literal old component labels. Every cut is a recorded old contact,
and consecutive cuts delimit exactly the original fine indices. -/
module
public import GeneralMultibrot.ActualPrimitiveBlockRealization
@[expose] public section
noncomputable section
open Set Finset Function
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveOlderBlockIndices
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n:ℕ}(V:Set (Fin (n+1)))

/-- The literal ordered set of true old retained vertex labels. -/
def positions :Finset (Fin (n+1)):=Finset.univ.filter (fun i=>i∈V)

theorem positions_mem (i:Fin (n+1)):i∈positions V↔i∈V:=by simp [positions]

theorem positions_card (hn:0<n)(h0:0∈V)(hN:Fin.last n∈V):2≤(positions V).card:=by
  have hne:(0:Fin (n+1))≠Fin.last n:=by intro he;have he':0=n:=congrArg Fin.val he;omega
  have hS:({0,Fin.last n}:Finset (Fin (n+1)))⊆positions V:=by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact (positions_mem V _).2 h0
    · exact (positions_mem V _).2 hN
  simpa [Finset.card_pair hne] using Finset.card_le_card hS

def count:ℕ:=(positions V).card-1

def pos (hn:0<n)(h0:0∈V)(hN:Fin.last n∈V):Fin (count V+1)↪o Fin (n+1):=
  (positions V).orderEmbOfFin (Nat.sub_add_cancel (by have:=positions_card V hn h0 hN;omega)).symm

variable (hn:0<n)(h0:0∈V)(hN:Fin.last n∈V)

include hn h0 hN in
theorem count_pos:0<count V:=by unfold count;have:=positions_card V hn h0 hN;omega

theorem pos_range:Set.range (pos V hn h0 hN)=V:=by
  calc
    Set.range (pos V hn h0 hN)=(positions V:Set (Fin (n+1))) := by unfold pos;exact Finset.range_orderEmbOfFin _ _
    _=V:=Set.ext (positions_mem V)

theorem pos_zero:pos V hn h0 hN 0=0:=by
  obtain ⟨j,hj⟩:∃j,pos V hn h0 hN j=0:=by
    have hh:0∈Set.range (pos V hn h0 hN):=(pos_range V hn h0 hN).symm ▸ h0
    exact hh
  exact le_antisymm (((pos V hn h0 hN).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)

theorem pos_last:pos V hn h0 hN (Fin.last (count V))=Fin.last n:=by
  obtain ⟨j,hj⟩:∃j,pos V hn h0 hN j=Fin.last n:=by
    have hh:Fin.last n∈Set.range (pos V hn h0 hN):=(pos_range V hn h0 hN).symm ▸ hN
    exact hh
  exact le_antisymm (Fin.le_last _) (hj.symm.le.trans ((pos V hn h0 hN).monotone (Fin.le_last j)))

/-- Adjacent enumerated old contacts contain NO further true old
contact between them. This also proves nesting of all coarser blocks
under inclusion of their old contact sets. -/
theorem no_old_between (j:Fin (count V)){v:Fin (n+1)}
    (h1:pos V hn h0 hN j.castSucc < v)(h2:v < pos V hn h0 hN j.succ):v∉V:=by
  intro hv
  obtain ⟨k,hk⟩:∃k,pos V hn h0 hN k=v:=by
    have hh:v∈Set.range (pos V hn h0 hN):=(pos_range V hn h0 hN).symm ▸ hv
    exact hh
  have h1':j.castSucc<k:=(pos V hn h0 hN).strictMono.lt_iff_lt.1 (hk.symm ▸ h1)
  have h2':k<j.succ:=(pos V hn h0 hN).strictMono.lt_iff_lt.1 (hk.symm ▸ h2)
  change j.val<k.val at h1'
  change k.val<j.val+1 at h2'
  omega

/-- Each old contact block retains exactly its first and last actual
fine edge; the neighboring old blocks meet at one true vertex. -/
def first (j:Fin (count V)):Fin n:=
  ⟨(pos V hn h0 hN j.castSucc).val,by
    have hlt:pos V hn h0 hN j.castSucc < pos V hn h0 hN j.succ:=
      (pos V hn h0 hN).strictMono (by change j.val<j.val+1;omega)
    have hUp: (pos V hn h0 hN j.succ).val<n+1:=(pos V hn h0 hN j.succ).isLt
    change (pos V hn h0 hN j.castSucc).val<(pos V hn h0 hN j.succ).val at hlt
    omega⟩

def last (j:Fin (count V)):Fin n:=
  ⟨(pos V hn h0 hN j.succ).val-1,by
    have hlt:pos V hn h0 hN j.castSucc < pos V hn h0 hN j.succ:=
      (pos V hn h0 hN).strictMono (by change j.val<j.val+1;omega)
    have hUp: (pos V hn h0 hN j.succ).val<n+1:=(pos V hn h0 hN j.succ).isLt
    change (pos V hn h0 hN j.castSucc).val<(pos V hn h0 hN j.succ).val at hlt
    omega⟩

theorem first_last (j:Fin (count V)):first V hn h0 hN j≤last V hn h0 hN j:=by
  have hlt:pos V hn h0 hN j.castSucc < pos V hn h0 hN j.succ:=
    (pos V hn h0 hN).strictMono (by change j.val<j.val+1;omega)
  change (pos V hn h0 hN j.castSucc).val<(pos V hn h0 hN j.succ).val at hlt
  change (pos V hn h0 hN j.castSucc).val≤(pos V hn h0 hN j.succ).val-1
  omega

theorem first_eq (j:Fin (count V)):(first V hn h0 hN j).castSucc=pos V hn h0 hN j.castSucc:=rfl

theorem last_succ_eq (j:Fin (count V)):(last V hn h0 hN j).succ=pos V hn h0 hN j.succ:=by
  apply Fin.ext
  have he:pos V hn h0 hN j.castSucc < pos V hn h0 hN j.succ:=
    (pos V hn h0 hN).strictMono (by change j.val<j.val+1;omega)
  change (pos V hn h0 hN j.castSucc).val<(pos V hn h0 hN j.succ).val at he
  change (pos V hn h0 hN j.succ).val-1+1=(pos V hn h0 hN j.succ).val
  omega

theorem first_old (j:Fin (count V)):(first V hn h0 hN j).castSucc∈V:=by
  rw [first_eq]
  have hh:pos V hn h0 hN j.castSucc∈Set.range (pos V hn h0 hN):=⟨_,rfl⟩
  rwa [pos_range] at hh

theorem last_old (j:Fin (count V)):(last V hn h0 hN j).succ∈V:=by
  rw [last_succ_eq]
  have hh:pos V hn h0 hN j.succ∈Set.range (pos V hn h0 hN):=⟨_,rfl⟩
  rwa [pos_range] at hh

theorem internal_young (j:Fin (count V))(i:Fin n)(h1:first V hn h0 hN j < i)
    (h2:i ≤ last V hn h0 hN j):i.castSucc∉V:=by
  apply no_old_between V hn h0 hN j
  · change (pos V hn h0 hN j.castSucc).val < i.val
    exact h1
  · rw [←last_succ_eq]
    change i.val<(last V hn h0 hN j).val+1
    exact Nat.lt_succ_of_le h2

end GeneralMultibrot.ActualPrimitiveOlderBlockIndices

#print axioms GeneralMultibrot.ActualPrimitiveOlderBlockIndices.internal_young
