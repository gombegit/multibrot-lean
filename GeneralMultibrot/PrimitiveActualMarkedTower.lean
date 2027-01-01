/-
SPDX-License-Identifier: Apache-2.0
Actual PL inverse-component tower at an arbitrary parameter with
disjoint physical marked phase domains and connected periodic cores.
Every level is the true polynomial preimage component, and its
sheet count is derived from the actual one-step theorem. No abstract
recursive degree assumption or center-only hypothesis remains.
-/
module
public import GeneralMultibrot.PrimitiveActualOneStepSheets

@[expose] public section
open Set Topology Filter Metric Function
open GeneralMultibrot.PrimitiveActualOneStepSheets GeneralMultibrot.PrimitivePhysicalTowerDegree
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualPreimageFullness
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualMarkedTower
noncomputable section
set_option maxHeartbeats 5000000

/-- Physical marked full phase neighborhoods and the actual connected
cores which the unicritical polynomial carries cyclically. In the PL
application, K are the genuinely marked small filled Julia sets, and
B the disjoint bounded full smoothing neighborhoods. -/
structure Marked (d p : ℕ) (c : ℂ) where
  B : ZMod p→Set ℂ
  K : ZMod p→Set ℂ
  Bopen : ∀ i,IsOpen (B i)
  Bbounded : ∀ i,Bornology.IsBounded (B i)
  Bfull : ∀ i,IsPreconnected (B i)ᶜ
  Bconn : ∀ i,IsPreconnected (B i)
  Bdisj : Pairwise (Disjoint on B)
  Kconn : ∀ i,IsConnected (K i)
  Ksub : ∀ i,K i⊆B i
  Kmap : ∀ i,MapsTo (criticalIter d c) (K i) (K (i+1))
  zero : (0:ℂ)∈K 0

namespace Marked
variable {d p : ℕ} [NeZero p] {c : ℂ} (M : Marked d p c)
local notation "F" => criticalIter d c
def pre (n : ℕ) (i : ZMod p) : Set ℂ := F^[n] ⁻¹' M.B i

/-- The actual cyclic dynamics of the cores, at every iterate. -/
theorem core_iter (n : ℕ) (j : ZMod p) : MapsTo (F^[n]) (M.K j) (M.K (j+(n:ZMod p))) := by
  induction n generalizing j with
  | zero => intro x hx;simpa using hx
  | succ n ih =>
    intro x hx
    rw [iterate_succ_apply]
    have h := ih (j+1) (M.Kmap j hx)
    simpa [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using h

lemma core_pre (n : ℕ) (j : ZMod p) :
    M.K j⊆M.pre n (j+(n:ZMod p)) := fun _ hz=>M.Ksub _ (M.core_iter n j hz)

def point (j : ZMod p) : ℂ := (M.Kconn j).nonempty.choose
lemma point_mem (j : ZMod p) : M.point j∈M.K j := (M.Kconn j).nonempty.choose_spec

/-- Every label is an actual component of a genuine iterate preimage,
not a synthetic combinatorial vertex. -/
def level (n : ℕ) : Set (Set ℂ) :=
  {U | ∃ i : ZMod p, ∃ x∈M.pre n i,U=connectedComponentIn (M.pre n i) x}

def primary (n : ℕ) (j : ZMod p) : Set ℂ :=
  connectedComponentIn (M.pre n (j+(n:ZMod p))) (M.point j)

lemma primary_mem (n : ℕ) (j : ZMod p) : M.primary n j∈M.level n :=
  ⟨_,_,M.core_pre n j (M.point_mem j),rfl⟩

lemma core_primary (n : ℕ) (j : ZMod p) : M.K j⊆M.primary n j :=
  (M.Kconn j).isPreconnected.subset_connectedComponentIn (M.point_mem j) (M.core_pre n j)

lemma primary_pre (n : ℕ) (j : ZMod p) : M.primary n j⊆M.pre n (j+(n:ZMod p)) :=
  connectedComponentIn_subset _ _

lemma primary_inj (n : ℕ) : Injective (M.primary n) := by
  intro i j h
  have hXi := M.primary_pre n i (M.core_primary n i (M.point_mem i))
  have hXj := M.primary_pre n j (h ▸ M.core_primary n i (M.point_mem i))
  by_contra hne
  have hp : i+(n:ZMod p)≠j+(n:ZMod p) := fun he=>hne (add_right_cancel he)
  exact Set.disjoint_left.1 (M.Bdisj hp) hXi hXj

variable (hd : 2≤d)
include hd in
lemma iterate_proper (n : ℕ) : IsProperMap (F^[n]) := by
  induction n with
  | zero=>exact isProperMap_id
  | succ n ih=>
    rw [iterate_succ]
    exact ih.comp (actual_criticalIter_proper hd c)

include hd in
lemma iterate_open (n : ℕ) : IsOpenMap (F^[n]) := by
  induction n with
  | zero=>intro U hU;simpa using hU
  | succ n ih=>rw [iterate_succ];exact ih.comp (criticalIter_isOpenMap hd c)

include hd in
lemma pre_open (n : ℕ) (i : ZMod p) : IsOpen (M.pre n i) :=
  (M.Bopen i).preimage (iterate_proper (c:=c) hd n).continuous

/-- Exact true parent component of an actual inverse component. Filling
the actual open parent component and taking its one-step preimage gives
precisely the original iterate component. -/
theorem parent_component (n : ℕ) (i : ZMod p) (x : ℂ) (hx : x∈M.pre (n+1) i) :
    connectedComponentIn (M.pre (n+1) i) x =
      connectedComponentIn (F ⁻¹' connectedComponentIn (M.pre n i) (F x)) x := by
  let U := connectedComponentIn (M.pre (n+1) i) x
  let V := connectedComponentIn (M.pre n i) (F x)
  have hpre : F ⁻¹' M.pre n i=M.pre (n+1) i := by simp only [pre,←preimage_comp,iterate_succ]
  have hxU : x∈U := mem_connectedComponentIn hx
  have hFx : F x∈M.pre n i := by rw [←hpre] at hx;exact hx
  have hIm : F '' U⊆V :=
    (isPreconnected_connectedComponentIn.image _ (by unfold criticalIter;fun_prop)).subset_connectedComponentIn
      (mem_image_of_mem _ hxU) (by
        rintro _ ⟨z,hz,rfl⟩
        have h := connectedComponentIn_subset (M.pre (n+1) i) x hz
        change z∈M.pre (n+1) i at h
        rw [←hpre] at h
        exact h)
  have h₁ : U⊆connectedComponentIn (F ⁻¹' V) x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hxU
      (fun z hz=>hIm (mem_image_of_mem _ hz))
  have h₂ : connectedComponentIn (F ⁻¹' V) x⊆U := by
    change connectedComponentIn (F ⁻¹' V) x⊆connectedComponentIn (M.pre (n+1) i) x
    rw [←hpre]
    exact connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _))
  exact h₁.antisymm h₂

include hd in
theorem actual_parent_image (n : ℕ) (i : ZMod p) (x : ℂ) (hx : x∈M.pre (n+1) i) :
    F '' connectedComponentIn (M.pre (n+1) i) x = connectedComponentIn (M.pre n i) (F x) := by
  rw [M.parent_component n i x hx]
  have hpre : F ⁻¹' M.pre n i=M.pre (n+1) i := by simp only [pre,←preimage_comp,iterate_succ]
  have hFx : F x∈M.pre n i := by rw [←hpre] at hx;exact hx
  exact actual_preimage_component_onto hd c ((M.pre_open hd n i).connectedComponentIn)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hFx)

include hd in
lemma parent_level (n : ℕ) (U : M.level (n+1)) : F '' U.val∈M.level n := by
  obtain ⟨i,x,hx,hU⟩ := U.property
  have hFx : F x∈M.pre n i := by
    change F^[n] (F x)∈M.B i
    simpa only [pre,mem_preimage,iterate_succ_apply] using hx
  refine ⟨i,F x,hFx,?_⟩
  rw [hU,M.actual_parent_image hd n i x hx]

include hd in
theorem primary_parent (n : ℕ) (j : ZMod p) : F '' M.primary (n+1) j=M.primary n (j+1) := by
  unfold primary
  rw [M.actual_parent_image hd n _ _ (M.core_pre (n+1) j (M.point_mem j))]
  have hidx : j+((n+1:ℕ):ZMod p)=(j+1)+(n:ZMod p) := by simp [Nat.cast_succ,add_assoc,add_comm,add_left_comm]
  rw [hidx]
  have hmem : F (M.point j)∈M.primary n (j+1) :=
    M.core_primary n (j+1) (M.Kmap j (M.point_mem j))
  exact (connectedComponentIn_eq hmem).symm

/-- True membership of zero characterizes the unique marked primary
critical component among all inverse components, at every level. -/
theorem zero_iff_primary {n : ℕ} (U : M.level n) : (0:ℂ)∈U.val↔U.val=M.primary n 0 := by
  constructor
  · intro h0
    obtain ⟨i,x,hx,hU⟩ := U.property
    have ha : F^[n] 0∈M.B i := (connectedComponentIn_subset (M.pre n i) x) (hU ▸ h0)
    have hb : F^[n] 0∈M.B (0+(n:ZMod p)) := M.core_pre n 0 M.zero
    have hi : i=0+(n:ZMod p) := by by_contra hne;exact Set.disjoint_left.1 (M.Bdisj hne) ha hb
    have h1 : U.val=connectedComponentIn (M.pre n i) 0 :=
      hU.trans (connectedComponentIn_eq (hU ▸ h0))
    have h2 : M.primary n 0=connectedComponentIn (M.pre n (0+(n:ZMod p))) 0 :=
      connectedComponentIn_eq (M.core_primary n 0 M.zero)
    rw [h1,hi,←h2]
  · intro h
    rw [h]
    exact M.core_primary n 0 M.zero

include hd in
lemma level_geometry (n : ℕ) (U : M.level n) :
    IsOpen U.val∧Bornology.IsBounded U.val∧IsPreconnected U.valᶜ∧IsPreconnected U.val := by
  obtain ⟨i,x,hx,hU⟩ := U.property
  have hb : Bornology.IsBounded (connectedComponentIn (M.pre n i) x) := by
    have hC := (iterate_proper (c:=c) hd n).isCompact_preimage (M.Bbounded i).isCompact_closure
    exact hC.isBounded.subset ((connectedComponentIn_subset _ _).trans (preimage_mono subset_closure))
  have hf := open_preimage_component_full (iterate_proper (c:=c) hd n).continuous
    (iterate_open (c:=c) hd n) (M.Bopen i) (M.Bbounded i) (M.Bfull i) hb
  rw [hU]
  exact ⟨(M.pre_open hd n i).connectedComponentIn,hb,hf,isPreconnected_connectedComponentIn⟩

/-- The actual physical inverse component label model is the cyclic
source tower, in arbitrary marked primitive PL geometry. -/
abbrev actualTower : Tower p where
  C n := M.level n
  f n U := ⟨F '' U.val,M.parent_level hd n U⟩
  prim n j := ⟨M.primary n j,M.primary_mem n j⟩
  prim_inj n := fun i j h=>M.primary_inj n (congrArg Subtype.val h)
  f_prim n j := Subtype.ext (M.primary_parent hd n j)

include hd in
/-- The actual polynomial fiber counts on one-step components give
the exact source physical tower automatically, with no abstract local
sheet or iterate degree assumption. -/
def actualPhysicalTower : PhysicalTower d p c where
  tower := M.actualTower hd
  cell _ U := U.val
  f_maps _ _ := fun z hz=>mem_image_of_mem _ hz
  local_card n U y hy hne := by
    let V : M.level n := (M.actualTower hd).f n U
    obtain ⟨i,x,hx,hU⟩ := U.property
    have hV : V.val = connectedComponentIn (M.pre n i) (F x) := by
      change F '' U.val=_
      rw [hU,M.actual_parent_image hd n i x hx]
    have hComp : U.val=connectedComponentIn (F ⁻¹' V.val) x := by
      rw [hU,hV,M.parent_component n i x hx]
    have hX : F x∈V.val := by rw [hV];exact mem_connectedComponentIn (by
      change F^[n] (F x)∈M.B i
      simpa only [pre,mem_preimage,iterate_succ_apply] using hx)
    have hY : y∈V.val := hy
    have ⟨hVo,hVb,hVf,hVc⟩ := M.level_geometry hd n V
    have hh := actual_preimage_component_local_card hd c hVo hVc hVb hVf hX hY hne
    have hEq0 : (0:ℂ)∈U.val↔U=(M.actualTower hd).prim (n+1) 0 := by
      rw [M.zero_iff_primary U]
      constructor
      · intro h;exact Subtype.ext h
      · intro h;exact congrArg Subtype.val h
    have heq : Nat.card {z:ℂ // z∈U.val∧F z=y}=
        Nat.card {z:ℂ // z∈connectedComponentIn (F ⁻¹' V.val) x∧F z=y} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _=>by rw [hComp])
    rw [heq,hh]
    by_cases h0 : U=(M.actualTower hd).prim (n+1) 0
    · have hm : (0:ℂ)∈connectedComponentIn (F ⁻¹' V.val) x := hComp ▸ hEq0.2 h0
      simp [h0,hm]
    · have hm : (0:ℂ)∉connectedComponentIn (F ⁻¹' V.val) x := fun h=>h0 (hEq0.1 (hComp.symm ▸ h))
      simp [h0,hm]

end Marked
end
end GeneralMultibrot.PrimitiveActualMarkedTower
