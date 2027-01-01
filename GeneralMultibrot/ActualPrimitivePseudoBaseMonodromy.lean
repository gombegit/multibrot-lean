/-
SPDX-License-Identifier: Apache-2.0
Actual source Base discrete monodromy/disk fields, with the full
genuine global monodromy subgroup. These are all derived from the
physical marked phases and the actual polynomial iterate, not from
a stipulated disk permutation model.
The source Ct cone itself need not change to check these facts.
-/
module
public import GeneralMultibrot.ActualPrimitivePseudoMonodromyDiskModel

@[expose] public section
open Set Function
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoMonodromyDiskModel GeneralMultibrot.ActualPrimitivePseudoDiskFibers
open GeneralMultibrot.PrimitiveLocalGeneratorIndex
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
open scoped Classical Finset
namespace GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
noncomputable section
set_option maxHeartbeats 3000000

variable {d p τ : ℕ} [NeZero p] {c : ℂ}{φ:ℂ≃ₜℂ} {M : PseudoMarked d p c φ} (O : Outer M)
local notation "F" => (criticalIter d c∘φ)
local notation "n" => τ*p

def ov (Y : M.level n) : ZMod p := Y.property.choose

theorem over_iff (hd : 2≤d) (Y : M.level n) (i : ZMod p) :
    ov Y=i ↔ F^[n] '' Y.val=M.B i := by
  obtain ⟨x,hx,hY⟩ := Y.property.choose_spec
  have hImage : F^[n] '' Y.val=M.B (ov Y) := by
    rw [hY]
    exact actual_marked_iterate_component_onto M hd n _ _ hx
  constructor
  · intro h; rw [←h]; exact hImage
  · intro h
    by_contra hi
    have hB : M.B (ov Y)=M.B i := hImage.symm.trans h
    have hz := M.Ksub (ov Y) (M.point_mem (ov Y))
    exact Set.disjoint_left.1 (M.Bdisj hi) hz (hB ▸ hz)

theorem over_dk (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) :
    ov (dk O hd i a)=i :=
  (over_iff hd _ _).2 (actual_marked_iterate_component_onto M hd n i _ (pos_mem O hd i a))

theorem dk_surj (hd : 2≤d) (Y : M.level n) : ∃ a : Sheet (τ:=τ) O,dk O hd (ov Y) a=Y := by
  obtain ⟨x,hx,hY⟩ := Y.property.choose_spec
  obtain ⟨a,ha⟩ := dk_surj_of_phase O hd (ov Y) x hx
  exact ⟨a,Subtype.ext (ha.trans hY.symm)⟩

theorem over_prim (hd : 2≤d) (i : ZMod p) :
    ov ((M.actualTower hd).prim n i)=i := by
  have hz : ((n:ℕ):ZMod p)=0 := by push_cast; simp
  apply (over_iff hd _ _).2
  change F^[n] '' M.primary n i=M.B i
  unfold PseudoMarked.primary
  have hi := actual_marked_iterate_component_onto M hd n (i+((n:ℕ):ZMod p)) _ (M.core_pre n i (M.point_mem i))
  exact hi.trans (by rw [hz,add_zero])

theorem deg_le (hd : 2≤d) (Y : M.level n) :
    (M.actualTower hd).deg d n Y≤d^τ :=
  (M.actualTower hd).deg_le (by omega) (Nat.pos_of_ne_zero (NeZero.ne p)) le_rfl Y

theorem actual_orbit_degree (hd : 2≤d) (i : ZMod p) (a : Sheet (τ:=τ) O) :
    (MulAction.orbit (localGroup (τ:=τ) O hd i) a).ncard=
      (M.actualTower hd).deg d n (dk O hd i a) := by
  rw [←Nat.card_coe_set_eq]
  apply (Nat.card_congr (orbitEquivFiber O hd i a)).trans
  exact actual_marked_regular_component_fiber M hd n i _ (pos_mem O hd i a)
    (localPoint (τ:=τ) O i).2 (localPoint (τ:=τ) O i).val.2.2

/-- Every discrete source Base monodromy field holds on the actual
marked domain. Global transitivity is the true full regular
monodromy action, and every local generator is an element of it.
Degree is the actual recursively proved polynomial fiber degree. -/
theorem actual_source_monodromy_fields (hd : 2≤d) :
    ∃ (L : ZMod p → Finset (Equiv.Perm ↥(Sheet (τ:=τ) O))),
      (∀ i,(L i).card≤τ) ∧
      (∀ i,(Subgroup.closure (↑(L i) : Set (Equiv.Perm ↥(Sheet (τ:=τ) O))))=localGroup (τ:=τ) O hd i) ∧
      (∀ k<nc L,loop L k∈globalGroup (τ:=τ) O hd) ∧
      (∀ i,#{k∈Finset.range (nc L) | idx L k=i}≤τ) ∧
      (∀ (i : ZMod p) (a b : Sheet (τ:=τ) O),dk O hd i a=dk O hd i b ↔
        b∈MulAction.orbit (Subgroup.closure (loop L '' {k | k<nc L∧idx L k=i})) a) ∧
      (∀ (i : ZMod p) (a : Sheet (τ:=τ) O),(MulAction.orbit (Subgroup.closure (loop L '' {k | k<nc L∧idx L k=i})) a).ncard
        =(M.actualTower hd).deg d n (dk O hd i a)) := by
  let L := loops (τ:=τ) O hd
  refine ⟨L,loops_rank (τ:=τ) O hd,loops_group (τ:=τ) O hd,?_ ,?_,?_ ,?_⟩
  · intro k hk
    exact loop_mem_global L (globalGroup (τ:=τ) O hd) (loops_mem (τ:=τ) O hd) hk
  · exact card_idx_actual L (loops_rank (τ:=τ) O hd)
  · intro i a b
    rw [local_image,loops_group (τ:=τ) O hd]
    exact dk_eq O hd i a b
  · intro i a
    rw [local_image,loops_group (τ:=τ) O hd]
    exact actual_orbit_degree O hd i a

end
end GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
