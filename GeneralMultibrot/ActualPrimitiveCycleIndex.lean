/- Exact finite phase arithmetic factored from checkpoint verified
cycle geometry; independent of all width/diagram prerequisites. -/
module
public import Mathlib.Data.ZMod.Basic
public import GeneralMultibrot.Base
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.ActualPrimitiveCycleIndex
section
variable {p : ℕ} [NeZero p]

def phase (i : ZMod p) : Fin p := (ZMod.finEquiv p).symm i
def next (i : Fin p) : Fin p := phase ((ZMod.finEquiv p) i+1)

@[simp] lemma next_phase (i : ZMod p) : next (phase i)=phase (i+1) := by
  simp [next,phase]
lemma next_inj : Injective (next (p:=p)) := by
  intro i j he
  unfold next phase at he
  exact (ZMod.finEquiv p).injective (add_right_cancel ((ZMod.finEquiv p).symm.injective he))

/-- Exact scale comparison around the marked cycle. No period bound
is imposed and no factor is accumulated along the noncritical steps. -/
theorem actual_cyclic_width_scale {d : ℕ} (hd : 0<d)
    (w : Fin p→ℝ)
    (hEdge : ∀ i,w i≤(if i=phase 0 then (d:ℝ) else 1)*w (next i)) :
    ∀ i,w (phase 0)/(d:ℝ)≤w i∧w i≤w (phase 0) := by
  let W : ℕ→ℝ := fun j=>w (phase (j:ZMod p))
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hW0 : W p=W 0 := by simp [W]
  have hWzero : W 0=w (phase 0) := by simp [W]
  have hCrit : W 0≤(d:ℝ)*W 1 := by simpa [W] using hEdge (phase 0)
  have hMon (j : ℕ) (hj : 1≤j) (hjp : j<p) : W j≤W (j+1) := by
    have hj0 : (j:ZMod p)≠0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hjp,ZMod.val_zero] at hv
      omega
    have hh := hEdge (phase (j:ZMod p))
    have hj0' : phase (j:ZMod p)≠phase 0 := fun e=>
      hj0 ((ZMod.finEquiv p).symm.injective e)
    rw [if_neg hj0',one_mul,next_phase] at hh
    simpa [W,Nat.cast_add] using hh
  have hOrder (a b : ℕ) (ha : 1≤a) (hab : a≤b) (hb : b≤p) : W a≤W b := by
    induction b,hab using Nat.le_induction with
    | base=>exact le_rfl
    | succ j hj ih=>exact (ih (by omega)).trans (hMon j (ha.trans hj) (by omega))
  intro i
  let j := (ZMod.finEquiv p) i
  have hj : phase j=i := (ZMod.finEquiv p).symm_apply_apply i
  have hjcast : (j.val:ZMod p)=j := ZMod.natCast_zmod_val j
  have hjp : j.val<p := ZMod.val_lt _
  let k := if j.val=0 then p else j.val
  have hk : 1≤k ∧ k≤p := by
    dsimp [k]
    split_ifs <;> omega
  have hWi : W k=w i := by
    dsimp [k]
    split_ifs with h0
    · rw [hW0]
      have he : j=0 := by rw [←hjcast,h0,Nat.cast_zero]
      rw [←hj,he]
      exact hWzero
    · change w (phase (j.val:ZMod p))=w i
      rw [hjcast,hj]
  have hLower : W 1≤W k := hOrder 1 k le_rfl hk.1 hk.2
  have hUpper : W k≤W p := hOrder k p hk.1 hk.2 le_rfl
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  refine ⟨?_,?_⟩
  · rw [←hWzero]
    rw [←hWi,div_le_iff₀ hd']
    linarith [mul_le_mul_of_nonneg_left hLower hd'.le]
  · rw [←hWzero]
    rwa [←hWi,←hW0]

end
lemma phase_val {p:ℕ}[NeZero p](i:ZMod p):(phase i).val=i.val:=by
  cases p with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ p => rfl

lemma finEquiv_val {p:ℕ}[NeZero p](i:Fin p):((ZMod.finEquiv p) i).val=i.val:=by
  cases p with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ p => rfl

lemma next_val {p:ℕ}[NeZero p](hp:2≤p)(i:Fin p):(next i).val=(i.val+1)%p:=by
  unfold next
  rw [phase_val,ZMod.val_add,finEquiv_val,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<p by omega)]


end GeneralMultibrot.ActualPrimitiveCycleIndex
