/-
Exact physical behind-window petal positioning: real calibrated
window W_t is a nested closed filled inverse slice, earlier petals
cannot meet it beyond its one shared mark, and all later complete
petals are behind its boundary pair.
-/
module
public import GeneralMultibrot.ActualDLBetaNestedWindows
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLBetaNestedWindows
namespace GeneralMultibrot.ActualDLBehindWindowPetals
set_option maxHeartbeats 650000

theorem actual_chain_behind_window {H:ℂ→ℂ}{a x:ℂ}{K T:Set ℂ}
    (hH:MapsTo H T T)(hHi:InjOn H T)(hKT:K⊆T)(hHx:H a=x)
    (ha:a∈K)(hx:x∈K)
    {W:ℕ→Set ℂ}(hW:∀t,H^[t] ''T=W t)(hNested:∀t,W (t+1)⊆W t)
    (hSep:∀t,H^[t] a∉W (t+1))
    (hContact:K∩W 1={x}):
    let P:ℕ→Set ℂ:=fun t=>H^[t] ''K
    (∀ s t,t≤s→P s⊆W t)∧
    (∀t,P t∩W (t+1)={H^[t] x})∧
    (∀s t,s+2≤t→Disjoint (P s) (W t)):=by
  let P:ℕ→Set ℂ:=fun t=>H^[t] ''K
  have hSub:∀t u,t≤u→W u⊆W t:=by
    intro t u h
    induction h with
    | refl=>exact subset_rfl
    | step h ih=>exact (hNested _).trans ih
  have hPT(t:ℕ):P t⊆W t:=hW t ▸ image_mono hKT
  have hWstep(t:ℕ):W (t+1)=H^[t] ''W 1:=by
    calc
      W (t+1)=H^[t+1] ''T:=(hW (t+1)).symm
      _=H^[t] ''(H ''T):=by rw[iterate_succ,image_comp]
      _=H^[t] ''W 1:=by rw[←hW 1,iterate_one]
  have hCont(t:ℕ):P t∩W (t+1)={H^[t] x}:=by
    rw[hWstep]
    have hW1T:W 1⊆T:=by
      rw[←hW 1,iterate_one];exact image_subset_iff.2 hH
    refine subset_antisymm ?_ ?_
    · rintro v ⟨⟨w,hw,rfl⟩,⟨u,hu,he⟩⟩
      have hEq:u=w:=(hHi.iterate hH t) (hW1T hu) (hKT hw) he
      have hwX:w=x:=mem_singleton_iff.1 (hContact ▸ (show w∈K∩W 1 from ⟨hw,hEq ▸ hu⟩))
      exact mem_singleton_iff.2 (congrArg (H^[t]) hwX)
    · intro v hv
      have he:v=H^[t] x:=mem_singleton_iff.1 hv
      subst v
      have hxW:x∈W 1:=(hContact.symm ▸ mem_singleton x).2
      exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hxW⟩
  refine ⟨fun s t ht=>(hPT s).trans (hSub t s ht),hCont,?_⟩
  intro s t ht
  refine disjoint_left.2 ?_
  intro z hzP hzW
  have hzW':z∈W (s+1):=hSub _ _ (by omega) hzW
  have hzX:z=H^[s] x:=mem_singleton_iff.1 (hCont s ▸ (show z∈P s∩W (s+1) from ⟨hzP,hzW'⟩))
  have hzW'':H^[s+1] a∈W (s+2):=by
    rw[iterate_succ_apply,hHx,←hzX]
    exact hSub _ _ ht hzW
  exact hSep (s+1) hzW''

end GeneralMultibrot.ActualDLBehindWindowPetals
