/- A genuine connected little filled set whose return remains inside Q
cannot cross a robust W frontier. Exact frame survivor equality on W
then identifies two recovered cores of the same actual return. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
set_option autoImplicit false

theorem actual_frame_fill_forward {d:ℕ}{G:ℂ→ℂ}(L:Frame d G):
    MapsTo G (fill L) (fill L):=by
  intro z hz n
  rw[←Function.iterate_succ_apply]
  exact hz (n+1)

theorem actual_connected_fill_inside_robust_trap
    {d:ℕ}{G:ℂ→ℂ}(L:Frame d G){W Q:Set ℂ}
    (hW:IsOpen W)(h0:(0:ℂ)∈W)(hK0:(0:ℂ)∈fill L)
    (hK:IsPreconnected (fill L))(hQ:fill L⊆Q)
    (hFront:∀z∈frontier W,G z∉Q):
    fill L⊆W:=by
  have hAvoid:Disjoint (fill L) (frontier W):=disjoint_left.2 fun z hz hzF=>
    hFront z hzF (hQ (actual_frame_fill_forward L hz))
  have hSub:fill L⊆W∪(closure W)ᶜ:=by
    intro z hz
    by_cases hw:z∈W
    · exact Or.inl hw
    · exact Or.inr (fun hzw=>(disjoint_left.1 hAvoid) hz (by rw[hW.frontier_eq];exact ⟨hzw,hw⟩))
  exact hK.subset_left_of_subset_union hW isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun z hz hn=>hn (subset_closure hz)) hSub
    ⟨0,hK0,h0⟩

theorem actual_two_frames_same_survivor
    {d:ℕ}{F G:ℂ→ℂ}(L:Frame d F)(M:Frame d G){W:Set ℂ}
    (hLF:fill L⊆W)(hMG:fill M⊆W)(hWL:W⊆L.U)(hWM:W⊆M.U)
    (hEq:EqOn F G W):
    fill L=fill M:=by
  ext z
  constructor
  · intro hz n
    have hIter:∀k,F^[k] z=G^[k] z:=by
      intro k
      induction k with
      | zero=>rfl
      | succ k ih=>
        rw[Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]
        apply hEq
        exact hLF (fun j=>by rw[←Function.iterate_add_apply];exact hz (j+k))
    rw[←hIter n]
    exact hWM (hLF (fun j=>by rw[←Function.iterate_add_apply];exact hz (j+n)))
  · intro hz n
    have hIter:∀k,G^[k] z=F^[k] z:=by
      intro k
      induction k with
      | zero=>rfl
      | succ k ih=>
        rw[Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]
        apply hEq.symm
        exact hMG (fun j=>by rw[←Function.iterate_add_apply];exact hz (j+k))
    rw[←hIter n]
    exact hWL (hMG (fun j=>by rw[←Function.iterate_add_apply];exact hz (j+n)))
end GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
