/- Literal finite partition refinement: every coarse block is exactly
a consecutive interval of the finer old-contact blocks. No new choice
of a path or its endpoints occurs. This is the combinatorial input
to actual_partitioned_block_conc_fixed, for t→t+1 or t→N. -/
module
public import GeneralMultibrot.ActualPrimitiveOlderBlockIndices
@[expose] public section
noncomputable section
open Set Finset Function
open GeneralMultibrot.ActualPrimitiveOlderBlockIndices
namespace GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
variable {n:ℕ}(hn:0<n)(V W:Set (Fin (n+1)))
variable (hVW:V⊆W)(hV0:0∈V)(hVN:Fin.last n∈V)
local notation "hW0"=>hVW hV0
local notation "hWN"=>hVW hVN
local notation "pV"=>pos V hn hV0 hVN
local notation "pW"=>pos W hn hW0 hWN
variable (j:Fin (count V))
structure Subdivision where
  l:Fin (count W+1)
  r:Fin (count W+1)
  order:l<r
  left:pW l=pV j.castSucc
  right:pW r=pV j.succ
theorem actual_subdivision : Nonempty (Subdivision hn V W hVW hV0 hVN j):=by
  have hL : pV j.castSucc ∈ V := by
    have h : pV j.castSucc ∈ Set.range pV := ⟨j.castSucc,rfl⟩
    rwa [pos_range V hn hV0 hVN] at h
  have hR : pV j.succ ∈ V := by
    have h : pV j.succ ∈ Set.range pV := ⟨j.succ,rfl⟩
    rwa [pos_range V hn hV0 hVN] at h
  obtain ⟨l,hl⟩ : pV j.castSucc ∈ Set.range pW := by
    rw [pos_range W hn hW0 hWN]
    exact hVW hL
  obtain ⟨r,hr⟩ : pV j.succ ∈ Set.range pW := by
    rw [pos_range W hn hW0 hWN]
    exact hVW hR
  have h:pW l<pW r:=by rw[hl,hr];exact (pos V hn hV0 hVN).strictMono (by change j.val<j.val+1;omega)
  exact ⟨⟨l,r,(pos W hn hW0 hWN).strictMono.lt_iff_lt.1 h,hl,hr⟩⟩
variable (S:Subdivision hn V W hVW hV0 hVN j)
namespace Subdivision
-- All literal subdivision inputs are determined by the typed S argument.
variable {hn V W hVW hV0 hVN j}
def size:ℕ:=S.r.val-S.l.val
theorem size_pos : 0 < S.size:=Nat.sub_pos_of_lt S.order
def ix(i:Fin S.size):Fin (count W):=⟨S.l.val+i.val,by
  have hi:=i.isLt
  have hr:=S.r.isLt
  have hlt:=S.order
  change S.l.val<S.r.val at hlt
  change i.val<S.r.val-S.l.val at hi
  omega⟩
def first(i:Fin S.size):Fin n:=ActualPrimitiveOlderBlockIndices.first W hn hW0 hWN (S.ix i)
def last(i:Fin S.size):Fin n:=ActualPrimitiveOlderBlockIndices.last W hn hW0 hWN (S.ix i)
theorem range_indices(i:Fin S.size):
    (ActualPrimitiveOlderBlockIndices.first V hn hV0 hVN j ≤ S.first i) ∧ (S.first i ≤ S.last i) ∧
    (S.last i ≤ ActualPrimitiveOlderBlockIndices.last V hn hV0 hVN j):=by
  have hL:S.l≤(S.ix i).castSucc:=by change S.l.val≤S.l.val+i.val;omega
  have hR:(S.ix i).succ≤S.r:=by
    have hi:=i.isLt
    change i.val<S.r.val-S.l.val at hi
    have hlt:=S.order
    change S.l.val<S.r.val at hlt
    change S.l.val+i.val+1≤S.r.val
    omega
  have pL:=(pos W hn hW0 hWN).monotone hL
  have pR:=(pos W hn hW0 hWN).monotone hR
  rw[S.left] at pL
  rw[S.right] at pR
  have a:=first_eq V hn hV0 hVN j
  have b:=first_eq W hn hW0 hWN (S.ix i)
  have c:=last_succ_eq V hn hV0 hVN j
  have d:=last_succ_eq W hn hW0 hWN (S.ix i)
  rw[←a,←b] at pL
  rw[←c,←d] at pR
  exact ⟨pL,first_last W hn hW0 hWN _,by
    change (S.last i).val+1≤(ActualPrimitiveOlderBlockIndices.last V hn hV0 hVN j).val+1 at pR
    omega⟩
theorem first_zero:S.first ⟨0,S.size_pos⟩=ActualPrimitiveOlderBlockIndices.first V hn hV0 hVN j:=by
  have h : (S.ix ⟨0,S.size_pos⟩).castSucc = S.l := by
    apply Fin.ext
    change S.l.val + 0 = S.l.val
    exact Nat.add_zero _
  have e:=first_eq W hn hW0 hWN (S.ix ⟨0,S.size_pos⟩)
  have f:=first_eq V hn hV0 hVN j
  rw[h,S.left,←f] at e
  exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) e)
theorem last_final:S.last ⟨S.size-1,by have:=S.size_pos;omega⟩=ActualPrimitiveOlderBlockIndices.last V hn hV0 hVN j:=by
  have h:(S.ix ⟨S.size-1,by have:=S.size_pos;omega⟩).succ=S.r:=by
    apply Fin.ext
    have hlt:=S.order
    change S.l.val<S.r.val at hlt
    change S.l.val+((S.r.val-S.l.val)-1)+1=S.r.val
    omega
  have e:=last_succ_eq W hn hW0 hWN (S.ix ⟨S.size-1,by have:=S.size_pos;omega⟩)
  have f:=last_succ_eq V hn hV0 hVN j
  rw[h,S.right,←f] at e
  apply Fin.ext
  have he := congrArg (fun z : Fin (n+1) => z.val) e
  change (ActualPrimitiveOlderBlockIndices.last W hn hW0 hWN (S.ix ⟨S.size-1,by have:=S.size_pos;omega⟩)).val + 1 =
    (ActualPrimitiveOlderBlockIndices.last V hn hV0 hVN j).val + 1 at he
  exact Nat.add_right_cancel he
theorem adjacent(i k:Fin S.size)(hik:i.val+1=k.val):(S.last i).val+1=(S.first k).val:=by
  have e:(S.ix i).succ=(S.ix k).castSucc:=Fin.ext (by change S.l.val+i.val+1=S.l.val+k.val;omega)
  have he:=last_succ_eq W hn hW0 hWN (S.ix i)
  rw[e,←first_eq W hn hW0 hWN (S.ix k)] at he
  exact congrArg (fun z : Fin (n+1) => z.val) he
theorem interior_new (i : Fin S.size) (hi : (0 : ℕ) < i.val) :
    (S.first i).castSucc∈W\V:=by
  refine ⟨first_old W hn hW0 hWN _,?_⟩
  intro hm
  have hL:S.l<(S.ix i).castSucc:=by change S.l.val<S.l.val+i.val;omega
  have hR:(S.ix i).castSucc<S.r:=by
    have hi':=i.isLt
    have hlt:=S.order
    change S.l.val<S.r.val at hlt
    change i.val<S.r.val-S.l.val at hi'
    change S.l.val+i.val<S.r.val
    omega
  have hu:=(pos W hn hW0 hWN).strictMono hL
  have hv:=(pos W hn hW0 hWN).strictMono hR
  rw[S.left,←first_eq W hn hW0 hWN (S.ix i)] at hu
  rw[S.right,←first_eq W hn hW0 hWN (S.ix i)] at hv
  exact no_old_between V hn hV0 hVN j hu hv hm
end Subdivision
end GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
