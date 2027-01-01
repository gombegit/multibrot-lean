/-
SPDX-License-Identifier: Apache-2.0.
Topological identification of access sectors in an actual marked annular
collar after installing its radial-crosscut coordinate. The collar is
the genuine circle AddCircle(1:ℝ) times the closed unit interval.
Physical collars are treated by homeomorphic transport; constructing
such a coordinate for arbitrary regulated crosscuts and its attachment
to the global exterior is a separate geometric step.
-/
module

public import GeneralMultibrot.PrimitiveSectorCounts
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set Function Filter Topology
open GeneralMultibrot.PrimitiveSectorCounts
open scoped Classical

namespace GeneralMultibrot.PrimitiveAccessGeometry

noncomputable section

/-! ## Connected components of open disjoint sector regions -/

/-- A genuine partition of a set by pairwise disjoint connected open
pieces computes its relative connected components exactly. -/
theorem connectedComponentIn_eq_partition_piece {X : Type*} [TopologicalSpace X]
    {ι : Type*} (S : Set X) (U : ι → Set X)
    (hcover : S = ⋃ j, U j) (hopen : ∀ j, IsOpen (U j))
    (hconn : ∀ j, IsConnected (U j))
    (hdisj : Pairwise (fun j k => Disjoint (U j) (U k)))
    {j : ι} {x : X} (hx : x ∈ U j) :
    connectedComponentIn S x = U j := by
  have hUs : U j ⊆ S := hcover.symm ▸ subset_iUnion U j
  have hpart : U j ⊆ connectedComponentIn S x :=
    (hconn j).isPreconnected.subset_connectedComponentIn hx hUs
  let V := ⋃ k ∈ {k : ι | k ≠ j}, U k
  have hVopen : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen k
  have hUV : Disjoint (U j) V := by
    rw [Set.disjoint_left]
    intro y hy hyV
    obtain ⟨k,hk,hyk⟩ := mem_iUnion₂.mp hyV
    exact (Set.disjoint_left.mp (hdisj (Ne.symm hk))) hy hyk
  have hS : S ⊆ U j ∪ V := by
    intro y hy
    rw [hcover] at hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    by_cases he : k = j
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,he,hk⟩)
  have hc := isPreconnected_iff_subset_of_disjoint.mp
    (isPreconnected_connectedComponentIn (F:=S) (x:=x))
    _ _ (hopen j) hVopen ((connectedComponentIn_subset S x).trans hS) (by
      rw [Set.disjoint_iff_inter_eq_empty.mp hUV, Set.inter_empty])
  refine Subset.antisymm ?_ hpart
  rcases hc with hc | hc
  · exact hc
  · exact False.elim ((Set.disjoint_left.mp hUV) hx (hc (mem_connectedComponentIn (hUs hx))))

/-! ## Genuine angular circle and collar coordinates -/

abbrev Angle := AddCircle (1:ℝ)
abbrev Collar := Angle × unitInterval

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Actual quotient-angle map, continuous on all ℝ. -/
def angle (x : ℝ) : Angle := (x : Angle)

@[fun_prop] theorem continuous_angle : Continuous angle :=
  AddCircle.continuous_mk' 1

/-- Unique real representative in [0,1). Continuity fails only at
the seam 0, which is one of the marked crosscuts. -/
def angleRep (x : Angle) : ℝ := ((AddCircle.equivIco (1:ℝ) 0) x : ℝ)

theorem angleRep_mem (x : Angle) : angleRep x ∈ Ico 0 1 := by
  simpa [angleRep] using ((AddCircle.equivIco (1:ℝ) 0) x).property

@[simp] theorem angle_angleRep (x : Angle) : angle (angleRep x) = x :=
  AddCircle.coe_equivIco

theorem angleRep_angle {x : ℝ} (hx : x ∈ Ico 0 1) : angleRep (angle x) = x := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0) (p:=1) (by simpa using angleRep_mem (angle x))
    (by simpa using hx)).mp
  exact angle_angleRep (angle x)

theorem continuousOn_angleRep_off_zero : ContinuousOn angleRep ({0} : Set Angle)ᶜ := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  exact continuousAt_subtype_val.comp
    (AddCircle.continuousAt_equivIco (1:ℝ) 0 (by simpa [AddCircle.coe_zero] using hx))

/-- Target cut angles in a chosen fundamental interval; the seam is a
marked cut. Distinct geometric marks need not be equally spaced. -/
structure Marking (b : ℕ) where
  b_pos : 0 < b
  t : Fin b → ℝ
  t_mem : ∀ j, t j ∈ Ico 0 1
  t_strict : StrictMono t
  t_zero : t ⟨0,b_pos⟩ = 0

namespace Marking
variable {b : ℕ} (M : Marking b)

/-- Actual marked points of the circular boundary. -/
def marks : Set Angle := range fun j : Fin b => angle (M.t j)

/-- Actual radial crosscuts, not merely a collection of labels. -/
def crosscuts : Set Collar := M.marks ×ˢ (univ : Set unitInterval)

def angularSector (j : Fin b) : Set Angle := angle '' openSector M.t j

def sector (j : Fin b) : Set Collar := M.angularSector j ×ˢ (univ : Set unitInterval)

theorem zero_mem_marks : (0:Angle) ∈ M.marks := by
  exact ⟨⟨0,M.b_pos⟩,by simp [angle,M.t_zero]⟩

theorem openSector_subset_Ioo (j : Fin b) : openSector M.t j ⊆ Ioo 0 1 := by
  intro x hx
  have hlow := (M.t_mem j).1.trans_lt hx.1
  have hupp : cutUpper M.t j ≤ 1 := by
    unfold cutUpper
    split
    · exact (M.t_mem _).2.le
    · exact le_rfl
  exact ⟨hlow,hx.2.trans_le hupp⟩

/-- Actual real-angle sectors partition the open fundamental interval
after removing the marked cut coordinates. -/
theorem real_openSector_avoids_cut {j : Fin b} {x : ℝ}
    (hx : x ∈ openSector M.t j) (k : Fin b) :
    x ≠ M.t k := by
  intro he
  by_cases hl : k ≤ j
  · exact (not_lt_of_ge (M.t_strict.monotone hl)) (he ▸ hx.1)
  · have hjk : j.val < k.val := lt_of_not_ge hl
    have hjNext : j.val+1 < b := lt_of_le_of_lt hjk k.isLt
    have hu := hx.2
    unfold cutUpper at hu
    rw [dite_eq_left hjNext] at hu
    have hle : (⟨j.val+1,hjNext⟩ : Fin b) ≤ k := by change j.val+1 ≤ k.val; omega
    exact (not_lt_of_ge (M.t_strict.monotone hle)) (he ▸ hu)

theorem real_openSector_cover {x : ℝ} (hx : x ∈ Ico 0 1)
    (hoff : ∀ k : Fin b, x ≠ M.t k) :
    ∃ j, x ∈ openSector M.t j := by
  classical
  let C : Finset (Fin b) := Finset.univ.filter fun j => M.t j ≤ x
  have hC : C.Nonempty := ⟨⟨0,M.b_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [M.t_zero]; exact hx.1⟩⟩
  let j := C.max' hC
  have hj := (Finset.mem_filter.mp (Finset.max'_mem C hC)).2
  refine ⟨j,lt_of_le_of_ne hj (Ne.symm (hoff j)),?_⟩
  unfold cutUpper
  split
  · rename_i h
    by_contra hn
    have hj' : (⟨j.val+1,h⟩ : Fin b) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hn⟩
    have hh := Finset.le_max' C _ hj'
    change (⟨j.val+1,h⟩ : Fin b) ≤ j at hh
    change j.val+1 ≤ j.val at hh
    omega
  · exact hx.2

theorem real_openSector_unique {j k : Fin b} {x : ℝ}
    (hj : x ∈ openSector M.t j) (hk : x ∈ openSector M.t k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exfalso
    have hn : j.val+1 < b := lt_of_le_of_lt h k.isLt
    have hupper := hj.2
    unfold cutUpper at hupper
    rw [dite_eq_left hn] at hupper
    have hle : (⟨j.val+1,hn⟩ : Fin b) ≤ k := by change j.val+1 ≤ k.val; omega
    exact (not_lt_of_ge (M.t_strict.monotone hle)) (hk.1.trans hupper)
  · exact h
  · exfalso
    have hn : k.val+1 < b := lt_of_le_of_lt h j.isLt
    have hupper := hk.2
    unfold cutUpper at hupper
    rw [dite_eq_left hn] at hupper
    have hle : (⟨k.val+1,hn⟩ : Fin b) ≤ j := by change k.val+1 ≤ j.val; omega
    exact (not_lt_of_ge (M.t_strict.monotone hle)) (hj.1.trans hupper)

theorem mem_angularSector_iff {j : Fin b} {x : Angle} :
    x ∈ M.angularSector j ↔ angleRep x ∈ openSector M.t j := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [angleRep_angle (Ioo_subset_Ico_self (M.openSector_subset_Ioo j hy))]
  · intro hx
    exact ⟨angleRep x,hx,angle_angleRep x⟩

theorem angularSector_avoids_marks {j : Fin b} {x : Angle}
    (hx : x ∈ M.angularSector j) : x ∉ M.marks := by
  rintro ⟨k,hk⟩
  change angle (M.t k) = x at hk
  have hrep := M.mem_angularSector_iff.mp hx
  have h := angleRep_angle (M.t_mem k)
  rw [hk] at h
  exact M.real_openSector_avoids_cut hrep k h

theorem angularSector_cover {x : Angle} (hx : x ∉ M.marks) :
    ∃ j, x ∈ M.angularSector j := by
  have hoff : ∀ k : Fin b, angleRep x ≠ M.t k := by
    intro k he
    exact hx ⟨k,by change angle (M.t k) = x; rw [← he,angle_angleRep]⟩
  obtain ⟨j,hj⟩ := M.real_openSector_cover (angleRep_mem x) hoff
  exact ⟨j,M.mem_angularSector_iff.mpr hj⟩

theorem angularSector_unique {j k : Fin b} {x : Angle}
    (hj : x ∈ M.angularSector j) (hk : x ∈ M.angularSector k) : j = k :=
  M.real_openSector_unique (M.mem_angularSector_iff.mp hj) (M.mem_angularSector_iff.mp hk)

theorem angularSector_open (j : Fin b) : IsOpen (M.angularSector j) := by
  change IsOpen (((↑) : ℝ → AddCircle (1:ℝ)) '' openSector M.t j)
  exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem angularSector_connected (j : Fin b) : IsConnected (M.angularSector j) := by
  have hne := openSector_nonempty M.t M.t_mem M.t_strict j
  have hlt := nonempty_Ioo.mp hne
  exact (isConnected_Ioo hlt).image _ continuous_angle.continuousOn

theorem sector_open (j : Fin b) : IsOpen (M.sector j) :=
  (M.angularSector_open j).prod isOpen_univ

theorem sector_connected (j : Fin b) : IsConnected (M.sector j) :=
  (M.angularSector_connected j).prod isConnected_univ

theorem sector_disjoint : Pairwise (fun j k => Disjoint (M.sector j) (M.sector k)) := by
  intro j k hne
  rw [Set.disjoint_left]
  intro x hj hk
  exact hne (M.angularSector_unique hj.1 hk.1)

theorem complement_crosscuts_partition : M.crosscutsᶜ = ⋃ j, M.sector j := by
  ext x
  constructor
  · intro hx
    have hoff : x.1 ∉ M.marks := fun h => hx ⟨h,mem_univ _⟩
    obtain ⟨j,hj⟩ := M.angularSector_cover hoff
    exact mem_iUnion.mpr ⟨j,hj,mem_univ _⟩
  · intro hx hcut
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact M.angularSector_avoids_marks hj.1 hcut.1

/-- The actual connected components of the collar minus its radial
crosscuts are exactly its sector regions. -/
theorem collar_component_eq_sector {j : Fin b} {x : Collar}
    (hx : x ∈ M.sector j) :
    connectedComponentIn M.crosscutsᶜ x = M.sector j :=
  connectedComponentIn_eq_partition_piece _ M.sector M.complement_crosscuts_partition
    M.sector_open M.sector_connected M.sector_disjoint hx

/-- The number of genuine complementary connected components is b. -/
theorem collar_component_count :
    (range (fun x : ↥(M.crosscutsᶜ : Set Collar) => connectedComponentIn M.crosscutsᶜ x.val)).ncard = b := by
  have heq : range (fun x : ↥(M.crosscutsᶜ : Set Collar) => connectedComponentIn M.crosscutsᶜ x.val) =
      range M.sector := by
    ext S
    constructor
    · rintro ⟨x,rfl⟩
      have hx : x.val ∈ ⋃ j, M.sector j :=
        Eq.mp (congrArg (fun S : Set Collar => x.val ∈ S) M.complement_crosscuts_partition) x.property
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨j,(M.collar_component_eq_sector hj).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨x,hx⟩ := (M.sector_connected j).nonempty
      have hx' : x ∈ M.crosscutsᶜ := by
        rw [M.complement_crosscuts_partition]
        exact mem_iUnion.mpr ⟨j,hx⟩
      exact ⟨⟨x,hx'⟩,M.collar_component_eq_sector hx⟩
  have hinj : Injective M.sector := by
    intro j k he
    by_contra hne
    obtain ⟨x,hx⟩ := (M.sector_connected j).nonempty
    exact (Set.disjoint_left.mp (M.sector_disjoint hne)) hx (he ▸ hx)
  rw [heq,Set.ncard_range_of_injective hinj,Nat.card_eq_fintype_card,Fintype.card_fin]

/-- A continuous map from any connected parameter space into the cut
collar stays in the genuine connected component that it first meets. -/
theorem connected_map_stays_in_sector {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (F : X → Collar) (hF : Continuous F) (havoid : ∀ x, F x ∉ M.crosscuts)
    {j : Fin b} {x₀ : X} (h₀ : F x₀ ∈ M.sector j) :
    ∀ x, F x ∈ M.sector j := by
  have hsub : range F ⊆ M.crosscutsᶜ := by
    rintro _ ⟨x,rfl⟩
    exact havoid x
  have hconn := (isConnected_range hF).isPreconnected
  have hreach := hconn.subset_connectedComponentIn (mem_range_self x₀) hsub
  rw [M.collar_component_eq_sector h₀] at hreach
  exact fun x => hreach (mem_range_self x)

/-- Transport the exact collar component theorem to a physical collar via
a homeomorphism. The coordinate homeomorphism and marked radial
identification must come from the actual geometric construction. -/
theorem physical_collar_component_eq {X : Type*} [TopologicalSpace X]
    (H : Collar ≃ₜ X) {j : Fin b} {x : Collar} (hx : x ∈ M.sector j) :
    connectedComponentIn ((H '' M.crosscuts)ᶜ) (H x) = H '' M.sector j := by
  have hc : (H '' M.crosscuts)ᶜ = ⋃ k, H '' M.sector k := by
    rw [← Set.image_compl_eq H.bijective,M.complement_crosscuts_partition,Set.image_iUnion]
  exact connectedComponentIn_eq_partition_piece _ (fun k => H '' M.sector k) hc
    (fun k => H.isOpenMap _ (M.sector_open k))
    (fun k => (M.sector_connected k).image H H.continuous.continuousOn)
    (fun k l hkl => Set.disjoint_image_of_injective H.injective (M.sector_disjoint hkl))
    (mem_image_of_mem _ hx)

end Marking


/-! ## Proper-homotopy classes of local annular crossings -/

/-- A crossing has both boundary ends, its open parameter interval is
inside the collar, and every point avoids the marked crosscuts.
The endpoints are permitted to move along their boundary access arcs. -/
structure ProperCrossing {b : ℕ} (M : Marking b) (γ : unitInterval → Collar) : Prop where
  start : (γ 0).2 = 0
  finish : (γ 1).2 = 1
  interior : ∀ t : unitInterval, 0 < (t:ℝ) → (t:ℝ) < 1 → ((γ t).2:ℝ) ∈ Ioo 0 1
  avoid : ∀ t, γ t ∉ M.crosscuts

structure Crossing {b : ℕ} (M : Marking b) where
  path : C(unitInterval, Collar)
  proper : ProperCrossing M path

namespace Crossing
variable {b : ℕ} {M : Marking b}

/-- Exactly one collar sector contains every point of a proper crossing. -/
theorem exists_unique_sector (γ : Crossing M) :
    ∃! j : Fin b, ∀ t, γ.path t ∈ M.sector j := by
  have hx : γ.path 0 ∈ M.crosscutsᶜ := γ.proper.avoid 0
  rw [M.complement_crosscuts_partition] at hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  refine ⟨j,M.connected_map_stays_in_sector γ.path γ.path.continuous γ.proper.avoid hj,?_⟩
  intro k hk
  exact M.angularSector_unique (hk 0).1 hj.1

/-- The real angle representative is continuous along a proper crossing
because its seam is among the marked and avoided crosscuts. -/
theorem continuous_angleRep_path (γ : Crossing M) :
    Continuous (fun t => angleRep (γ.path t).1) := by
  apply continuousOn_angleRep_off_zero.comp_continuous
    (continuous_fst.comp γ.path.continuous)
  intro t ht
  have hzero : (γ.path t).1 = (0:Angle) := by simpa using ht
  exact γ.proper.avoid t ⟨hzero.symm ▸ M.zero_mem_marks,mem_univ _⟩

/-- The crossed-sector relation, expressed by actual paths through the
model collar. -/
def SameSector (γ δ : Crossing M) : Prop :=
  ∃ j : Fin b, (∀ t, γ.path t ∈ M.sector j) ∧ (∀ t, δ.path t ∈ M.sector j)

/-- A proper homotopy consists of continuous interior-avoiding
crossings, preserving the two boundary ends but not fixing the precise
endpoint positions. -/
def ProperHomotopic (γ δ : Crossing M) : Prop :=
  ∃ H : C(unitInterval × unitInterval, Collar),
    (∀ t, H (0,t) = γ.path t) ∧
    (∀ t, H (1,t) = δ.path t) ∧
    (∀ s : unitInterval, ProperCrossing M (fun t => H (s,t)))

/-- Real convex interpolation with unit-interval parameter. -/
def mix (s : unitInterval) (a b : ℝ) : ℝ := (1-(s:ℝ))*a+(s:ℝ)*b

theorem mix_mem_convex {S : Set ℝ} (hS : Convex ℝ S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (s : unitInterval) :
    mix s a b ∈ S := by
  simpa [mix,smul_eq_mul] using hS ha hb
    (sub_nonneg.mpr (unitInterval.le_one s)) (unitInterval.nonneg s) (by ring : 1-(s:ℝ)+(s:ℝ)=1)

/-- Proper homotopy in a common sector is explicit convex interpolation
of the real angular representatives and the radial coordinates.
No global local-connectedness or path-class bijection is assumed. -/
theorem sameSector_properHomotopic {γ δ : Crossing M} (h : γ.SameSector δ) :
    γ.ProperHomotopic δ := by
  obtain ⟨j,hγ,hδ⟩ := h
  let ar : unitInterval × unitInterval → ℝ := fun u =>
    mix u.1 (angleRep (γ.path u.2).1) (angleRep (δ.path u.2).1)
  let rr : unitInterval × unitInterval → ℝ := fun u =>
    mix u.1 ((γ.path u.2).2:ℝ) ((δ.path u.2).2:ℝ)
  have hAr : ∀ u, ar u ∈ openSector M.t j := by
    intro u
    exact mix_mem_convex (convex_Ioo _ _)
      (M.mem_angularSector_iff.mp (hγ u.2).1) (M.mem_angularSector_iff.mp (hδ u.2).1) u.1
  have hRr : ∀ u, rr u ∈ unitInterval := by
    intro u
    exact mix_mem_convex (convex_Icc _ _) (γ.path u.2).2.property (δ.path u.2).2.property u.1
  let H : unitInterval × unitInterval → Collar := fun u => (angle (ar u),⟨rr u,hRr u⟩)
  have hcγ := γ.continuous_angleRep_path
  have hcδ := δ.continuous_angleRep_path
  have har : Continuous ar := by
    have hs : Continuous (fun u : unitInterval × unitInterval => (u.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).mul (hcγ.comp continuous_snd)).add
      (hs.mul (hcδ.comp continuous_snd))
  have hrr : Continuous rr := by
    dsimp [rr,mix]
    fun_prop
  have hH : Continuous H := (continuous_angle.comp har).prodMk (hrr.subtype_mk _)
  refine ⟨⟨H,hH⟩,?_,?_,?_⟩
  · intro t
    apply Prod.ext
    · simp [H,ar,mix]
    · apply Subtype.ext
      simp [H,rr,mix]
  · intro t
    apply Prod.ext
    · simp [H,ar,mix]
    · apply Subtype.ext
      simp [H,rr,mix]
  · intro s
    constructor
    · apply Subtype.ext
      change rr (s,0) = (0:ℝ)
      unfold rr
      rw [γ.proper.start,δ.proper.start]
      simp [mix]
    · apply Subtype.ext
      change rr (s,1) = (1:ℝ)
      unfold rr
      rw [γ.proper.finish,δ.proper.finish]
      simp [mix]
    · intro t ht ht'
      change rr (s,t) ∈ Ioo 0 1
      exact mix_mem_convex (convex_Ioo _ _) (γ.proper.interior t ht ht')
        (δ.proper.interior t ht ht') s
    · intro t hc
      have hAng : angle (ar (s,t)) ∈ M.angularSector j :=
        mem_image_of_mem _ (hAr (s,t))
      exact M.angularSector_avoids_marks hAng hc.1

/-- Proper homotopy cannot switch sectors: the start-point path during
the homotopy is a continuous path in the genuine complement. -/
theorem properHomotopic_sameSector {γ δ : Crossing M} (h : γ.ProperHomotopic δ) :
    γ.SameSector δ := by
  obtain ⟨H,hγ,hδ,hproper⟩ := h
  obtain ⟨j,hj,_⟩ := γ.exists_unique_sector
  let F : unitInterval → Collar := fun s => H (s,0)
  have hcF : Continuous F := H.continuous.comp (continuous_id.prodMk continuous_const)
  have hFj : F 0 ∈ M.sector j := by simpa [F,hγ] using hj 0
  have hF := M.connected_map_stays_in_sector F hcF
    (fun s => (hproper s).avoid 0) hFj
  have hδ0 : δ.path 0 ∈ M.sector j := by simpa [F,hδ] using hF 1
  exact ⟨j,hj,M.connected_map_stays_in_sector δ.path δ.path.continuous δ.proper.avoid hδ0⟩

/-- Exact identification of local proper-homotopy access sectors,
including freedom of the endpoint positions along their boundary arcs. -/
theorem properHomotopic_iff_sameSector (γ δ : Crossing M) :
    γ.ProperHomotopic δ ↔ γ.SameSector δ :=
  ⟨properHomotopic_sameSector,sameSector_properHomotopic⟩

/-- Each sector has an actual radial crossing representative. -/
def radialRepresentative (j : Fin b) : Crossing M := by
  let mid := (M.t j+cutUpper M.t j)/2
  have hc : mid ∈ openSector M.t j := by
    have hlt := nonempty_Ioo.mp (openSector_nonempty M.t M.t_mem M.t_strict j)
    change mid ∈ Ioo (M.t j) (cutUpper M.t j)
    exact ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩
  let y := angle mid
  let path : C(unitInterval,Collar) := ⟨fun t => (y,t),continuous_const.prodMk continuous_id⟩
  refine ⟨path,?_⟩
  exact ⟨rfl,rfl,fun t ht ht' => ⟨ht,ht'⟩,fun t h =>
    M.angularSector_avoids_marks (j:=j) (mem_image_of_mem _ hc) h.1⟩

end Crossing


/-! ## True degree-e collar cover and exact lifted sector incidence -/

/-- Equality of circular angles is precisely equality modulo integers. -/
theorem angle_eq_iff_int_diff (x y : ℝ) :
    angle x = angle y ↔ ∃ m : ℤ, x = y + m := by
  constructor
  · intro h
    have hzero : ((x-y : ℝ):Angle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr h
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hzero
    rw [zsmul_eq_mul,mul_one] at hm
    exact ⟨m,by linarith⟩
  · rintro ⟨m,rfl⟩
    have hz : (((m:ℤ):ℝ):Angle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m,by rw [zsmul_eq_mul,mul_one]⟩
    change ((y+(m:ℝ):ℝ):Angle) = (y:Angle)
    rw [AddCircle.coe_add,hz,add_zero]

/-- Actual covering multiplication on the circle and product collar. -/
def circleCover (e : ℕ) (x : Angle) : Angle := e • x

def collarCover (e : ℕ) (x : Collar) : Collar := (circleCover e x.1,x.2)

@[fun_prop] theorem continuous_circleCover (e : ℕ) : Continuous (circleCover e) :=
  continuous_nsmul e

@[fun_prop] theorem continuous_collarCover (e : ℕ) : Continuous (collarCover e) :=
  ((continuous_circleCover e).comp continuous_fst).prodMk continuous_snd

theorem circleCover_angle (e : ℕ) (x : ℝ) :
    circleCover e (angle x) = angle ((e:ℝ)*x) := by
  change e • (x:Angle) = (((e:ℝ)*x : ℝ):Angle)
  rw [← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem circleCover_affine_branch (e : ℕ) (m : ℤ) (x : ℝ) :
    circleCover e (angle x) = angle ((e:ℝ)*x-m) := by
  rw [circleCover_angle]
  exact (angle_eq_iff_int_diff _ _).mpr ⟨m,by ring⟩

namespace Marking
variable {b : ℕ} (M : Marking b)

/-- The exact real cuts of the degree-e preimage are a new actual
marked circle, with its seam still at zero. -/
def pullback (e : ℕ) (he : 0 < e) : Marking (e*b) where
  b_pos := Nat.mul_pos he M.b_pos
  t := preimageAngle M.b_pos M.t
  t_mem := preimageAngle_mem_unit he M.b_pos M.t M.t_mem
  t_strict := preimageAngle_strictMono he M.b_pos M.t M.t_mem M.t_strict
  t_zero := by
    have heq : (⟨0,Nat.mul_pos he M.b_pos⟩ : Fin (e*b)) =
        liftIndex (⟨0,M.b_pos⟩ : Fin b) (⟨0,he⟩ : Fin e) := by
      apply Fin.ext
      simp [liftIndex]
    rw [heq,preimageAngle_liftIndex M.b_pos,M.t_zero]
    simp

/-- Actual preimage of the marked points on the circular boundary is
exactly the real-angle fine-cut model. -/
theorem marks_pullback_eq_preimage (e : ℕ) (he : 0 < e) :
    (M.pullback e he).marks = circleCover e ⁻¹' M.marks := by
  ext x
  constructor
  · rintro ⟨k,hk⟩
    change angle (preimageAngle M.b_pos M.t k) = x at hk
    refine ⟨targetSector M.b_pos k,?_⟩
    change angle (M.t (targetSector M.b_pos k)) = circleCover e x
    rw [← hk,circleCover_angle,preimageAngle_exact he M.b_pos]
    exact (angle_eq_iff_int_diff _ _).mpr
      ⟨-((sheetIndex M.b_pos k).val:ℤ),by push_cast; ring⟩
  · rintro ⟨j,hj⟩
    change angle (M.t j) = circleCover e x at hj
    have hangle : angle ((e:ℝ)*angleRep x) = angle (M.t j) := by
      rw [← circleCover_angle,angle_angleRep]
      exact hj.symm
    obtain ⟨m,hm⟩ := (angle_eq_iff_int_diff _ _).mp hangle
    obtain ⟨k,hk⟩ := (actual_preimage_cut_iff he M.b_pos M.t M.t_mem (angleRep_mem x)).mp
      ⟨j,m,hm⟩
    exact ⟨k,by change angle (preimageAngle M.b_pos M.t k) = x; rw [← hk,angle_angleRep]⟩

/-- Actual geometric radial crosscuts pull back to exactly the new
fine crosscuts. -/
theorem crosscuts_pullback_eq_preimage (e : ℕ) (he : 0 < e) :
    (M.pullback e he).crosscuts = collarCover e ⁻¹' M.crosscuts := by
  ext x
  change x ∈ (M.pullback e he).marks ×ˢ (univ : Set unitInterval) ↔
    collarCover e x ∈ M.marks ×ˢ (univ : Set unitInterval)
  rw [M.marks_pullback_eq_preimage e he]
  rfl

/-- Each actual angular fine sector maps onto the designated whole
target angular sector, not merely to its label or a subset. -/
theorem angular_fineSector_image (e : ℕ) (he : 0 < e) (j : Fin b) (k : Fin e) :
    circleCover e '' (M.pullback e he).angularSector (liftIndex j k) = M.angularSector j := by
  ext x
  constructor
  · rintro ⟨_,⟨θ,hθ,rfl⟩,rfl⟩
    have hy : (e:ℝ)*θ-(k.val:ℝ) ∈ openSector M.t j := by
      rw [← fine_sector_image_eq he M.b_pos M.t M.t_zero j k]
      exact ⟨θ,hθ,rfl⟩
    exact ⟨_,hy,(circleCover_affine_branch e k.val θ).symm⟩
  · rintro ⟨θ,hθ,rfl⟩
    rw [← fine_sector_image_eq he M.b_pos M.t M.t_zero j k] at hθ
    obtain ⟨u,hu,heq⟩ := hθ
    exact ⟨angle u,⟨u,hu,rfl⟩,by
      rw [circleCover_affine_branch e (k.val:ℤ)]
      exact congrArg angle (by simpa using heq)⟩

theorem collar_fineSector_image (e : ℕ) (he : 0 < e) (j : Fin b) (k : Fin e) :
    collarCover e '' (M.pullback e he).sector (liftIndex j k) = M.sector j := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,mem_univ _⟩
    rw [← M.angular_fineSector_image e he j k]
    exact mem_image_of_mem _ hy.1
  · rintro ⟨hx,_⟩
    rw [← M.angular_fineSector_image e he j k] at hx
    obtain ⟨y,hy,hEq⟩ := hx
    exact ⟨(y,x.2),⟨hy,mem_univ _⟩,Prod.ext hEq rfl⟩

/-- A genuine target sector has precisely e full fine sector preimages.
No additional preimages are omitted, as all complement components were
classified first. -/
theorem collar_sector_preimage_partition (e : ℕ) (he : 0 < e) (j : Fin b) :
    collarCover e ⁻¹' M.sector j =
      ⋃ k : Fin e, (M.pullback e he).sector (liftIndex j k) := by
  ext x
  constructor
  · intro hx
    have hnot : x ∉ (M.pullback e he).crosscuts := by
      rw [M.crosscuts_pullback_eq_preimage e he]
      intro h
      exact M.angularSector_avoids_marks hx.1 h.1
    have hh : x ∈ (M.pullback e he).crosscutsᶜ := hnot
    rw [(M.pullback e he).complement_crosscuts_partition] at hh
    obtain ⟨l,hl⟩ := mem_iUnion.mp hh
    let j' := targetSector M.b_pos l
    let k := sheetIndex M.b_pos l
    have heq : liftIndex j' k = l := liftIndex_target_sheet M.b_pos l
    have hx' : collarCover e x ∈ M.sector j' := by
      rw [← M.collar_fineSector_image e he j' k,heq]
      exact mem_image_of_mem _ hl
    have hj : j' = j := M.angularSector_unique hx'.1 hx.1
    exact mem_iUnion.mpr ⟨k,by rw [← hj,heq]; exact hl⟩
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    change collarCover e x ∈ M.sector j
    rw [← M.collar_fineSector_image e he j k]
    exact mem_image_of_mem _ hk

/-- Genuine connected components of a target sector's preimage are
exactly the e indexed fine sector regions. -/
theorem preimage_sector_component_eq (e : ℕ) (he : 0 < e) (j : Fin b) {k : Fin e}
    {x : Collar} (hx : x ∈ (M.pullback e he).sector (liftIndex j k)) :
    connectedComponentIn (collarCover e ⁻¹' M.sector j) x =
      (M.pullback e he).sector (liftIndex j k) := by
  apply connectedComponentIn_eq_partition_piece _ (fun k : Fin e => (M.pullback e he).sector (liftIndex j k))
    (M.collar_sector_preimage_partition e he j)
    (fun _ => (M.pullback e he).sector_open _)
    (fun _ => (M.pullback e he).sector_connected _)
    ?_ hx
  intro k l hne
  apply (M.pullback e he).sector_disjoint
  intro h
  exact hne (by simpa using congrArg (sheetIndex M.b_pos) h)

/-- Exact number of actual connected components of a target sector's
preimage equals the local covering degree. -/
theorem preimage_sector_component_count (e : ℕ) (he : 0 < e) (j : Fin b) :
    (range (fun x : ↥(collarCover e ⁻¹' M.sector j : Set Collar) =>
      connectedComponentIn (collarCover e ⁻¹' M.sector j) x.val)).ncard = e := by
  let U : Fin e → Set Collar := fun k => (M.pullback e he).sector (liftIndex j k)
  have hcover := M.collar_sector_preimage_partition e he j
  have hEq : range (fun x : ↥(collarCover e ⁻¹' M.sector j : Set Collar) =>
      connectedComponentIn (collarCover e ⁻¹' M.sector j) x.val) = range U := by
    ext S
    constructor
    · rintro ⟨x,rfl⟩
      have hxu : x.val ∈ ⋃ k, U k :=
        Eq.mp (congrArg (fun S : Set Collar => x.val ∈ S) hcover) x.property
      obtain ⟨k,hk⟩ := mem_iUnion.mp hxu
      exact ⟨k,(M.preimage_sector_component_eq e he j hk).symm⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨x,hx⟩ := ((M.pullback e he).sector_connected (liftIndex j k)).nonempty
      have hx' : x ∈ collarCover e ⁻¹' M.sector j := by
        rw [hcover]
        exact mem_iUnion.mpr ⟨k,hx⟩
      exact ⟨⟨x,hx'⟩,M.preimage_sector_component_eq e he j hx⟩
  have hInj : Injective U := by
    intro k l heq
    by_contra hne
    have hne' : liftIndex j k ≠ liftIndex j l := by
      intro h
      exact hne (by simpa using congrArg (sheetIndex M.b_pos) h)
    obtain ⟨x,hx⟩ := ((M.pullback e he).sector_connected (liftIndex j k)).nonempty
    change (M.pullback e he).sector (liftIndex j k) = (M.pullback e he).sector (liftIndex j l) at heq
    exact (Set.disjoint_left.mp ((M.pullback e he).sector_disjoint hne')) hx (heq ▸ hx)
  rw [hEq,Set.ncard_range_of_injective hInj,Nat.card_eq_fintype_card,Fintype.card_fin]

/-- Old-sector collapse from a literal angular point in its fine sector.
This is the bridge from actual collar points to the proved preceding-cut
backward generation model. -/
theorem collar_old_cut_collapse (e : ℕ) (he : 0 < e)
    (C : Finset (Fin (e*b))) (hC : C.Nonempty) {l : Fin (e*b)}
    {x : Collar} (hx : x ∈ (M.pullback e he).sector l) :
    precedingAngleCut C hC (preimageAngle M.b_pos M.t) (angleRep x.1) =
      precedingCut C hC l :=
  precedingAngleCut_eq C hC _ (M.pullback e he).t_strict l
    ((M.pullback e he).mem_angularSector_iff.mp hx.1)


/-- In a chosen fine sector the actual target angle representative is
the literal affine projection e·θ−k, not an arbitrary lift label. -/
theorem angleRep_cover_fine (e : ℕ) (he : 0 < e) (j : Fin b) (k : Fin e)
    {x : Angle} (hx : x ∈ (M.pullback e he).angularSector (liftIndex j k)) :
    angleRep (circleCover e x) = (e:ℝ)*angleRep x-k.val := by
  let a := angleRep x
  have ha : a ∈ openSector (preimageAngle M.b_pos M.t) (liftIndex j k) :=
    (M.pullback e he).mem_angularSector_iff.mp hx
  have hproj : (e:ℝ)*a-k.val ∈ openSector M.t j := by
    rw [← fine_sector_image_eq he M.b_pos M.t M.t_zero j k]
    exact mem_image_of_mem _ ha
  have hrep : (e:ℝ)*a-k.val ∈ Ico 0 1 :=
    Ioo_subset_Ico_self (M.openSector_subset_Ioo j hproj)
  have hangle : circleCover e x = angle ((e:ℝ)*a-k.val) := by
    have hx' : angle a = x := angle_angleRep x
    rw [← hx']
    simpa using circleCover_affine_branch e (k.val:ℤ) a
  rw [hangle,angleRep_angle hrep]

/-- Actual collar covering map is injective on each of the e fine sector
regions. This is needed for prescribed-lift uniqueness. -/
theorem collarCover_injOn_fineSector (e : ℕ) (he : 0 < e) (j : Fin b) (k : Fin e) :
    InjOn (collarCover e) ((M.pullback e he).sector (liftIndex j k)) := by
  intro x hx y hy hxy
  have hrad := congrArg (fun z : Collar => z.2) hxy
  change x.2 = y.2 at hrad
  have hangle : circleCover e x.1 = circleCover e y.1 := congrArg Prod.fst hxy
  have hrep := congrArg angleRep hangle
  rw [M.angleRep_cover_fine e he j k hx.1,M.angleRep_cover_fine e he j k hy.1] at hrep
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hrepEq : angleRep x.1 = angleRep y.1 := by
    nlinarith
  refine Prod.ext ?_ hrad
  simpa using congrArg angle hrepEq

end Marking

namespace Crossing
variable {b : ℕ} {M : Marking b}

/-- Actual continuous backward lift of a target crossing into any
specified fine sector. The inverse branch angle is
(θ+k)/e, with radial coordinate unchanged. Its path maps onto the
given entire crossing and has the appropriate boundary ends. -/
theorem exists_crossing_lift (γ : Crossing M) (e : ℕ) (he : 0 < e)
    (j : Fin b) (hγ : ∀ t, γ.path t ∈ M.sector j) (k : Fin e) :
    ∃ δ : Crossing (M.pullback e he),
      (∀ t, δ.path t ∈ (M.pullback e he).sector (liftIndex j k)) ∧
      ∀ t, collarCover e (δ.path t) = γ.path t := by
  let a : unitInterval → ℝ := fun t => (angleRep (γ.path t).1+(k.val:ℝ))/e
  let g : unitInterval → Collar := fun t => (angle (a t),(γ.path t).2)
  have ha : Continuous a :=
    (γ.continuous_angleRep_path.add continuous_const).div_const _
  have hg : Continuous g :=
    (continuous_angle.comp ha).prodMk (continuous_snd.comp γ.path.continuous)
  have hsector : ∀ t, g t ∈ (M.pullback e he).sector (liftIndex j k) := by
    intro t
    have hθ := M.mem_angularSector_iff.mp (hγ t).1
    have he' : 0 < (e:ℝ) := by exact_mod_cast he
    have hA : a t ∈ openSector (preimageAngle M.b_pos M.t) (liftIndex j k) := by
      unfold openSector
      rw [preimageAngle_liftIndex M.b_pos,cutUpper_preimageAngle he M.b_pos M.t M.t_zero]
      exact ⟨(div_lt_div_iff_of_pos_right he').mpr (by linarith [hθ.1]),
        (div_lt_div_iff_of_pos_right he').mpr (by linarith [hθ.2])⟩
    exact ⟨mem_image_of_mem angle hA,mem_univ _⟩
  have he' : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have heq : ∀ t, collarCover e (g t) = γ.path t := by
    intro t
    apply Prod.ext
    · change circleCover e (angle (a t)) = (γ.path t).1
      rw [circleCover_affine_branch e (k.val:ℤ)]
      have har : (e:ℝ)*a t-((k.val:ℤ):ℝ) = angleRep (γ.path t).1 := by
        unfold a
        push_cast
        rw [← mul_div_assoc,mul_comm (e:ℝ),mul_div_cancel_right₀ _ he',add_sub_cancel_right]
      rw [har,angle_angleRep]
    · rfl
  have hproper : ProperCrossing (M.pullback e he) g := by
    refine ⟨γ.proper.start,γ.proper.finish,γ.proper.interior,?_⟩
    intro t hcut
    exact (M.pullback e he).angularSector_avoids_marks (hsector t).1 hcut.1
  exact ⟨⟨⟨g,hg⟩,hproper⟩,hsector,heq⟩

/-- Prescribed lifts in the same fine sector are identical as actual
continuous paths, by injectivity on that sector. -/
theorem crossing_lift_unique_in_fineSector (γ : Crossing M) (e : ℕ) (he : 0 < e)
    (j : Fin b) (k : Fin e) (δ₁ δ₂ : Crossing (M.pullback e he))
    (h₁ : ∀ t, δ₁.path t ∈ (M.pullback e he).sector (liftIndex j k))
    (h₂ : ∀ t, δ₂.path t ∈ (M.pullback e he).sector (liftIndex j k))
    (p₁ : ∀ t, collarCover e (δ₁.path t) = γ.path t)
    (p₂ : ∀ t, collarCover e (δ₂.path t) = γ.path t) :
    δ₁ = δ₂ := by
  have heq : δ₁.path = δ₂.path := by
    apply ContinuousMap.ext
    intro t
    exact M.collarCover_injOn_fineSector e he j k (h₁ t) (h₂ t) ((p₁ t).trans (p₂ t).symm)
  cases δ₁
  cases δ₂
  cases heq
  rfl

/-- Every actual lift of the given crossing lies in some one of the e
fine sectors over its target. -/
theorem crossing_lift_sector_exhaustive (γ : Crossing M) (e : ℕ) (he : 0 < e)
    (j : Fin b) (hγ : ∀ t, γ.path t ∈ M.sector j)
    (δ : Crossing (M.pullback e he))
    (hδ : ∀ t, collarCover e (δ.path t) = γ.path t) :
    ∃ k : Fin e, ∀ t, δ.path t ∈ (M.pullback e he).sector (liftIndex j k) := by
  have hx : δ.path 0 ∈ collarCover e ⁻¹' M.sector j := by
    change collarCover e (δ.path 0) ∈ M.sector j
    rw [hδ]; exact hγ 0
  rw [M.collar_sector_preimage_partition e he j] at hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  exact ⟨k,(M.pullback e he).connected_map_stays_in_sector δ.path δ.path.continuous
    δ.proper.avoid hk⟩

/-- The e actual path lifts of a fixed crossing form exactly Fin e.
This counts actual proper paths, not a guessed graph lift number. -/
theorem crossing_exact_lift_count (γ : Crossing M) (e : ℕ) (he : 0 < e)
    (j : Fin b) (hγ : ∀ t, γ.path t ∈ M.sector j) :
    Nat.card {δ : Crossing (M.pullback e he) // ∀ t, collarCover e (δ.path t) = γ.path t} = e := by
  classical
  choose δ hSector hEq using fun k : Fin e => γ.exists_crossing_lift e he j hγ k
  let f : Fin e → {δ : Crossing (M.pullback e he) // ∀ t, collarCover e (δ.path t) = γ.path t} :=
    fun k => ⟨δ k,hEq k⟩
  have hinj : Injective f := by
    intro k l h
    have heq : δ k = δ l := congrArg Subtype.val h
    have hlabels := (M.pullback e he).angularSector_unique (hSector k 0).1
      (heq.symm ▸ (hSector l 0).1)
    exact (by change (k:Fin e) = l; simpa using congrArg (sheetIndex M.b_pos) hlabels)
  have hsurj : Surjective f := by
    rintro ⟨g,hg⟩
    obtain ⟨k,hk⟩ := γ.crossing_lift_sector_exhaustive e he j hγ g hg
    exact ⟨k,Subtype.ext (γ.crossing_lift_unique_in_fineSector e he j k
      (δ k) g (hSector k) hk (hEq k) hg)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩),Nat.card_eq_fintype_card,Fintype.card_fin]


/-! ## Proper-homotopy quotient: exact sector and lift class counts -/

/-- A crossing's actual sector label, unique by component geometry. -/
def sectorLabel (γ : Crossing M) : Fin b := γ.exists_unique_sector.exists.choose

theorem sectorLabel_spec (γ : Crossing M) :
    ∀ t, γ.path t ∈ M.sector γ.sectorLabel :=
  γ.exists_unique_sector.exists.choose_spec

theorem sectorLabel_eq_of_sector (γ : Crossing M) {j : Fin b}
    (h : ∀ t, γ.path t ∈ M.sector j) :
    γ.sectorLabel = j :=
  M.angularSector_unique (γ.sectorLabel_spec 0).1 (h 0).1

theorem sameSector_iff_sectorLabel_eq (γ δ : Crossing M) :
    γ.SameSector δ ↔ γ.sectorLabel = δ.sectorLabel := by
  constructor
  · rintro ⟨j,hγ,hδ⟩
    exact (γ.sectorLabel_eq_of_sector hγ).trans (δ.sectorLabel_eq_of_sector hδ).symm
  · intro h
    refine ⟨γ.sectorLabel, γ.sectorLabel_spec,?_⟩
    rw [h]
    exact δ.sectorLabel_spec

theorem properHomotopic_iff_sectorLabel_eq (γ δ : Crossing M) :
    γ.ProperHomotopic δ ↔ γ.sectorLabel = δ.sectorLabel :=
  (γ.properHomotopic_iff_sameSector δ).trans (γ.sameSector_iff_sectorLabel_eq δ)

/-- This setoid is exactly actual local proper homotopy, by the theorem
above. It is defined using the kernel of the derived sector label. -/
def classSetoid (M : Marking b) : Setoid (Crossing M) := Setoid.ker sectorLabel

abbrev Classes (M : Marking b) := Quotient (classSetoid M)

def classOf (γ : Crossing M) : Classes M := Quotient.mk _ γ

theorem classOf_eq_iff_properHomotopic (γ δ : Crossing M) :
    γ.classOf = δ.classOf ↔ γ.ProperHomotopic δ := by
  rw [γ.properHomotopic_iff_sectorLabel_eq δ]
  exact ⟨fun h => @Quotient.exact _ (classSetoid M) γ δ h,
    fun h => @Quotient.sound _ (classSetoid M) γ δ h⟩

theorem radialRepresentative_sector (j : Fin b) :
    ∀ t, (radialRepresentative (M:=M) j).path t ∈ M.sector j := by
  intro t
  have hlt := nonempty_Ioo.mp (openSector_nonempty M.t M.t_mem M.t_strict j)
  change (angle ((M.t j+cutUpper M.t j)/2),t) ∈ M.angularSector j ×ˢ (univ : Set unitInterval)
  exact ⟨mem_image_of_mem angle ⟨by linarith,by linarith⟩,mem_univ _⟩

/-- The actual local proper-homotopy classes have cardinal exactly b,
not merely at most the number of cuts. -/
theorem proper_homotopy_class_count : Nat.card (Classes M) = b := by
  let F : Classes M → Fin b := Quotient.lift sectorLabel (fun _ _ h => h)
  have hinj : Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro γ δ h
    exact Quotient.sound h
  have hsurj : Surjective F := by
    intro j
    exact ⟨classOf (radialRepresentative (M:=M) j),
      (radialRepresentative (M:=M) j).sectorLabel_eq_of_sector (radialRepresentative_sector j)⟩
  rw [Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩),Nat.card_eq_fintype_card,Fintype.card_fin]

/-- Distinct actual lifts of a fixed path cannot become properly
homotopic in the fine collar: if their sectors agree, uniqueness of
the actual lift proves the paths coincide. -/
theorem crossing_lift_properHomotopic_injective
    (γ : Crossing M) (e : ℕ) (he : 0 < e) (j : Fin b) (hγ : ∀ t, γ.path t ∈ M.sector j)
    (δ₁ δ₂ : Crossing (M.pullback e he))
    (h₁ : ∀ t, collarCover e (δ₁.path t) = γ.path t)
    (h₂ : ∀ t, collarCover e (δ₂.path t) = γ.path t)
    (hhom : δ₁.ProperHomotopic δ₂) :
    δ₁ = δ₂ := by
  obtain ⟨k,hk⟩ := γ.crossing_lift_sector_exhaustive e he j hγ δ₁ h₁
  obtain ⟨l,hδ₁,hδ₂⟩ := properHomotopic_sameSector hhom
  have hl : l = liftIndex j k :=
    (M.pullback e he).angularSector_unique (hδ₁ 0).1 (hk 0).1
  rw [hl] at hδ₂
  exact γ.crossing_lift_unique_in_fineSector e he j k δ₁ δ₂ hk hδ₂ h₁ h₂

/-- All proper-homotopy classes of actual lifts of a fixed target path.
Their cardinal is exactly the degree e, because the proved actual lift
count and the class map's injectivity both hold. -/
theorem crossing_exact_lift_class_count
    (γ : Crossing M) (e : ℕ) (he : 0 < e) (j : Fin b) (hγ : ∀ t, γ.path t ∈ M.sector j) :
    (range (fun δ : {δ : Crossing (M.pullback e he) //
        ∀ t, collarCover e (δ.path t) = γ.path t} => δ.val.classOf)).ncard = e := by
  have hinj : Injective (fun δ : {δ : Crossing (M.pullback e he) //
        ∀ t, collarCover e (δ.path t) = γ.path t} => δ.val.classOf) := by
    intro δ₁ δ₂ h
    exact Subtype.ext (γ.crossing_lift_properHomotopic_injective e he j hγ
      δ₁.val δ₂.val δ₁.property δ₂.property
      ((δ₁.val.classOf_eq_iff_properHomotopic δ₂.val).mp h))
  rw [Set.ncard_range_of_injective hinj,γ.crossing_exact_lift_count e he j hγ]

end Crossing

/-! ## Transport to physical marked annular collars -/

/-- Actual continuous path in a physical collar supplied with a
homeomorphic radial-crosscut coordinate. Properness is interpreted
through this coordinate and includes real boundary-end conditions. -/
structure PhysicalCrossing {b : ℕ} (M : Marking b) {X : Type*} [TopologicalSpace X]
    (H : Collar ≃ₜ X) where
  path : C(unitInterval,X)
  proper : ProperCrossing M (fun t => H.symm (path t))

namespace PhysicalCrossing
variable {b : ℕ} {M : Marking b} {X : Type*} [TopologicalSpace X] {H : Collar ≃ₜ X}

def toModel (γ : PhysicalCrossing M H) : Crossing M :=
  ⟨⟨fun t => H.symm (γ.path t),H.symm.continuous.comp γ.path.continuous⟩,γ.proper⟩

def fromModel (γ : Crossing M) : PhysicalCrossing M H :=
  ⟨⟨fun t => H (γ.path t),H.continuous.comp γ.path.continuous⟩,by simpa using γ.proper⟩

/-- Path determines a crossing because the additional fields are proofs. -/
theorem ext_path {γ δ : PhysicalCrossing M H} (h : γ.path = δ.path) : γ = δ := by
  cases γ
  cases δ
  cases h
  rfl

/-- Equivalence transports the actual continuous paths and all boundary
properness conditions, rather than only sector names. -/
def equivModel : PhysicalCrossing M H ≃ Crossing M where
  toFun := toModel
  invFun := fromModel
  left_inv γ := by
    apply ext_path
    apply ContinuousMap.ext
    intro t
    exact H.apply_symm_apply _
  right_inv γ := by
    have hp : (toModel (fromModel (H:=H) γ)).path = γ.path := by
      apply ContinuousMap.ext
      intro t
      exact H.symm_apply_apply _
    have ext' : ∀ a b : Crossing M, a.path = b.path → a = b := by
      intro a b h
      cases a
      cases b
      cases h
      rfl
    exact ext' _ _ hp

/-- Actual physical proper homotopy, through physical continuous maps
whose pullbacks obey the marked collar avoidance and end conditions. -/
def ProperHomotopic (γ δ : PhysicalCrossing M H) : Prop :=
  ∃ K : C(unitInterval × unitInterval,X),
    (∀ t, K (0,t) = γ.path t) ∧ (∀ t, K (1,t) = δ.path t) ∧
    (∀ s : unitInterval, ProperCrossing M (fun t => H.symm (K (s,t))))

/-- Proper homotopy is preserved and reflected by the coordinate. -/
theorem properHomotopic_iff_model (γ δ : PhysicalCrossing M H) :
    γ.ProperHomotopic δ ↔ γ.toModel.ProperHomotopic δ.toModel := by
  constructor
  · rintro ⟨K,hγ,hδ,hprop⟩
    refine ⟨⟨fun u => H.symm (K u),H.symm.continuous.comp K.continuous⟩,?_,?_,hprop⟩
    · intro t
      simpa [toModel] using congrArg H.symm (hγ t)
    · intro t
      simpa [toModel] using congrArg H.symm (hδ t)
  · rintro ⟨K,hγ,hδ,hprop⟩
    refine ⟨⟨fun u => H (K u),H.continuous.comp K.continuous⟩,?_,?_,?_⟩
    · intro t
      have h := congrArg H (hγ t)
      simpa [toModel] using h
    · intro t
      have h := congrArg H (hδ t)
      simpa [toModel] using h
    · intro s
      simpa using hprop s

/-- Physical local access sectors agree exactly with actual model
homotopy classes. This is the topology needed for the finite circle
labels, conditional only on the physical collar coordinate. -/
theorem properHomotopic_iff_sectorLabel (γ δ : PhysicalCrossing M H) :
    γ.ProperHomotopic δ ↔ γ.toModel.sectorLabel = δ.toModel.sectorLabel :=
  (γ.properHomotopic_iff_model δ).trans (γ.toModel.properHomotopic_iff_sectorLabel_eq δ.toModel)

/-- Exact path-lift count for actual physical collars when the given
physical map is represented by the degree-e collar map under the two
homeomorphisms. Neither the existence of the physical collar
coordinates nor the conjugacy identity is asserted as a proved
dynamical theorem. -/
theorem exact_physical_lift_count {Y : Type*} [TopologicalSpace Y]
    (e : ℕ) (he : 0 < e) (Hs : Collar ≃ₜ X) (Ht : Collar ≃ₜ Y)
    (f : X → Y) (hCover : ∀ x, f (Hs x) = Ht (collarCover e x))
    (γ : PhysicalCrossing M Ht) (j : Fin b)
    (hγ : ∀ t, γ.toModel.path t ∈ M.sector j) :
    Nat.card {δ : PhysicalCrossing (M.pullback e he) Hs //
        ∀ t, f (δ.path t) = γ.path t} = e := by
  let E : PhysicalCrossing (M.pullback e he) Hs ≃ Crossing (M.pullback e he) :=
    equivModel
  have hIntertwine (δ : PhysicalCrossing (M.pullback e he) Hs) (t : unitInterval) :
      f (δ.path t) = Ht (collarCover e (δ.toModel.path t)) := by
    simpa [toModel] using hCover (Hs.symm (δ.path t))
  have hequiv :
      ∀ δ : PhysicalCrossing (M.pullback e he) Hs,
        (∀ t, f (δ.path t) = γ.path t) ↔
        ∀ t, collarCover e ((E δ).path t) = γ.toModel.path t := by
    intro δ
    constructor
    · intro h t
      change collarCover e (δ.toModel.path t) = γ.toModel.path t
      apply Ht.injective
      rw [← hIntertwine δ t,h t]
      exact (Ht.apply_symm_apply _).symm
    · intro h t
      rw [hIntertwine δ t]
      change Ht (collarCover e ((E δ).path t)) = γ.path t
      rw [h t]
      exact Ht.apply_symm_apply _
  have EL : {δ : PhysicalCrossing (M.pullback e he) Hs //
        ∀ t, f (δ.path t) = γ.path t} ≃
      {δ : Crossing (M.pullback e he) //
        ∀ t, collarCover e (δ.path t) = γ.toModel.path t} :=
    Equiv.subtypeEquiv E (p:=fun δ => ∀ t, f (δ.path t) = γ.path t)
      (q:=fun δ => ∀ t, collarCover e (δ.path t) = γ.toModel.path t) hequiv
  rw [Nat.card_congr EL]
  exact γ.toModel.crossing_exact_lift_count e he j hγ

end PhysicalCrossing
end
end GeneralMultibrot.PrimitiveAccessGeometry
