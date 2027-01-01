/-
SPDX-License-Identifier: Apache-2.0
True disk fibers and local components in punctured marked domains.
The physical complete inverse disk (before branch point removal) is
recovered from its genuine regular-path orbit.
-/
module
public import GeneralMultibrot.ActualPrimitivePseudoMarkedTower
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.ActualPrimitiveFinitePunctureRank
public import GeneralMultibrot.PrimitiveActualLocalMonodromy

@[expose] public section
open Set Topology Filter Metric Function
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveFinitePunctureRank
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoPhysicalTower GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveActualLocalMonodromy
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoDiskFibers
noncomputable section
set_option maxHeartbeats 3000000

variable {d p : ℕ} [NeZero p] {c : ℂ}{φ:ℂ≃ₜℂ} (M : PseudoMarked d p c φ)
local notation "F" => (criticalIter d c∘φ)

/-- True bottom phase of a marked iterate component, with no
ambiguity from the choice of its representative point. -/
theorem actual_bottom_eq (hd : 2≤d) (n : ℕ) (i : ZMod p) (x : ℂ)
    (hx : x∈M.pre n i) :
    ((M.actualPhysicalTower hd).bottom n ⟨connectedComponentIn (M.pre n i) x,⟨i,x,hx,rfl⟩⟩).val=M.B i := by
  induction n generalizing x with
  | zero =>
    change connectedComponentIn (M.B i) x=M.B i
    exact (connectedComponentIn_subset _ _).antisymm ((M.Bconn i).subset_connectedComponentIn hx Subset.rfl)
  | succ n ih =>
    have hFx : F x∈M.pre n i := by
      change F^[n] (F x)∈M.B i
      simpa only [PseudoMarked.pre,mem_preimage,iterate_succ_apply] using hx
    let Y : M.level (n+1) := ⟨connectedComponentIn (M.pre (n+1) i) x,⟨i,x,hx,rfl⟩⟩
    let Z : M.level n := ⟨connectedComponentIn (M.pre n i) (F x),⟨i,F x,hFx,rfl⟩⟩
    have he : (M.actualTower hd).f n Y=Z := Subtype.ext (M.actual_parent_image hd n i x hx)
    change ((M.actualPhysicalTower hd).bottom n ((M.actualTower hd).f n Y)).val=M.B i
    rw [he]
    exact ih _ hFx

/-- Physical iterate fiber degree on every true component, now with
the identified actual bottom phase. -/
theorem actual_marked_regular_component_fiber (hd : 2≤d) (n : ℕ) (i : ZMod p) (x : ℂ)
    (hx : x∈M.pre n i) {y : ℂ} (hy : y∈M.B i)
    (hreg : y∉actualPseudoValues F n) :
    Nat.card {z : ℂ // z∈connectedComponentIn (M.pre n i) x ∧ F^[n] z=y}
      = (M.actualTower hd).deg d n ⟨_,⟨i,x,hx,rfl⟩⟩ := by
  let T := M.actualPhysicalTower hd
  let Y : M.level n := ⟨connectedComponentIn (M.pre n i) x,⟨i,x,hx,rfl⟩⟩
  have hb : y∈T.cell 0 (T.bottom n Y) := by
    change y∈(T.bottom n Y).val
    rwa [actual_bottom_eq M hd n i x hx]
  exact T.actual_fiber_count hd n Y y hb fun k hk hkn he=>hreg ⟨k,⟨hk,hkn⟩,he⟩

/-- Every genuine local full inverse disk remains path connected
after removing actual branch fibers. -/
theorem actual_regular_disk_connected (hd : 2≤d) (n : ℕ) (i : ZMod p) (x : ℂ)
    (hx : x∈M.pre n i) :
    IsPathConnected (connectedComponentIn (M.pre n i) x \ (F^[n] ⁻¹' actualPseudoValues F n)) := by
  let Y : M.level n := ⟨connectedComponentIn (M.pre n i) x,⟨i,x,hx,rfl⟩⟩
  obtain ⟨ho,hb,hf,hc⟩ := M.level_geometry hd n Y
  have hcc : IsConnected Y.val := ⟨⟨x,mem_connectedComponentIn hx⟩,hc⟩
  exact actual_full_remove_finite_pathconnected ho hcc hb hf (actual_pseudo_finite_for_parts (by omega:0<d) n ((finite_Icc 1 n).image _))

/-- The actual image of a full inverse disk is the complete physical
marked target phase, including the finitely many branch values. -/
theorem actual_marked_iterate_component_onto (hd : 2≤d) (n : ℕ) (i : ZMod p)
    (x : ℂ) (hx : x∈M.pre n i) :
    F^[n] '' connectedComponentIn (M.pre n i) x=M.B i := by
  induction n generalizing x with
  | zero =>
    change id '' connectedComponentIn (M.B i) x=M.B i
    rw [image_id]
    exact (connectedComponentIn_subset (M.B i) x).antisymm
      ((M.Bconn i).subset_connectedComponentIn hx Subset.rfl)
  | succ n ih =>
    have hFx : F x∈M.pre n i := by
      change F^[n] (F x)∈M.B i
      simpa only [PseudoMarked.pre,mem_preimage,iterate_succ_apply] using hx
    rw [iterate_succ,image_comp,M.actual_parent_image hd n i x hx]
    exact ih _ hFx

end
end GeneralMultibrot.ActualPrimitivePseudoDiskFibers
