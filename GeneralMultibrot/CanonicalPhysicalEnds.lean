/-
Private general-degree Multibrot.
Actual compact exhaustions and physical disjointness of the annular end
filters for a plane domain with finitely many pairwise disjoint compact holes.
The annular charts must be the actual marked universal end covers, with
onto-neighborhood property at every positive collar height. The proofs
here derive all filter and compactness hypotheses needed by curvature
integration; no compactness of a convex core assumed.
-/
module
public import GeneralMultibrot.CanonicalCoreCutoff

@[expose] public section
open Set Filter Topology Complex Metric Function
noncomputable section
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore

/-- Neighborhoods of the outer ideal boundary, defined by complements
of genuine compact subsets of the open outer domain. -/
def outerF (U : Set ℂ) : Filter ℂ where
  sets := {O | ∃ C ⊆ U, IsCompact C ∧ Cᶜ ⊆ O}
  univ_sets := ⟨∅, empty_subset _, isCompact_empty, subset_univ _⟩
  sets_of_superset := fun ⟨C, h1, h2, h3⟩ h => ⟨C, h1, h2, h3.trans h⟩
  inter_sets := fun ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩ =>
    ⟨C ∪ C', union_subset h1 h1', h2.union h2', by
      rw [compl_union]; exact inter_subset_inter h3 h3'⟩

def physicalF {p : ℕ} (U : Set ℂ) (K : Fin p → Set ℂ) (e : Option (Fin p)) : Filter ℂ :=
  e.elim (outerF U) (fun i => 𝓝ˢ (K i))

def physicalDomain {p : ℕ} (U : Set ℂ) (K : Fin p → Set ℂ) : Set ℂ :=
  U \ ⋃ i, K i

structure PhysicalHoles {p : ℕ} (U : Set ℂ) (K : Fin p → Set ℂ) : Prop where
  two : 2 ≤ p
  openU : IsOpen U
  compact : ∀ i, IsCompact (K i)
  sub : ∀ i, K i ⊆ U
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)

variable {p : ℕ} {U : Set ℂ} {K : Fin p → Set ℂ}
variable (L : PhysicalHoles U K)
include L

lemma PhysicalHoles.openDomain : IsOpen (physicalDomain U K) :=
  L.openU.sdiff (isClosed_iUnion_of_finite fun i => (L.compact i).isClosed)

lemma PhysicalHoles.out_disjoint (i : Fin p) :
    Disjoint (𝓝ˢ (K i)) (outerF U) := by
  obtain ⟨C,h1,h2,h3⟩ := exists_compact_between (L.compact i) L.openU (L.sub i)
  exact Filter.disjoint_iff.mpr ⟨interior C, isOpen_interior.mem_nhdsSet.mpr h2,
    Cᶜ, ⟨C,h3,h1,subset_rfl⟩, disjoint_compl_right.mono_left interior_subset⟩

lemma PhysicalHoles.end_disjoint : ∀ e f : Option (Fin p), e ≠ f →
    Disjoint (physicalF U K e) (physicalF U K f) := by
  rintro (_ | i) (_ | j) h
  · exact absurd rfl h
  · exact (L.out_disjoint j).symm
  · exact L.out_disjoint i
  · exact (SeparatedNhds.of_isCompact_isCompact (L.compact i) (L.compact j)
      (L.disj i j (fun e => h (congrArg some e)))).disjoint_nhdsSet

lemma PhysicalHoles.end_point_disjoint (e : Option (Fin p)) :
    ∀ w ∈ physicalDomain U K, Disjoint (physicalF U K e) (𝓝 w) := by
  intro w hw
  rcases e with _ | i
  · obtain ⟨C,c1,c2,c3⟩ := exists_compact_subset L.openU hw.1
    exact Filter.disjoint_iff.mpr ⟨Cᶜ, ⟨C,c3,c1,subset_rfl⟩, C,
      mem_of_superset (isOpen_interior.mem_nhds c2) interior_subset,disjoint_compl_left⟩
  · have h1 : w ∉ K i := fun h => hw.2 (mem_iUnion.mpr ⟨i,h⟩)
    have h2 := (SeparatedNhds.of_isCompact_isCompact (L.compact i)
      (isCompact_singleton (x:=w)) (disjoint_singleton_right.mpr h1)).disjoint_nhdsSet
    rwa [nhdsSet_singleton] at h2

/-- The actual end system: the three distinct end condition comes from p≥2, and
all filter separation comes from genuine physical compact holes. -/
theorem PhysicalHoles.sys {P : Option (Fin p) → ℂ → ℂ} {h : Option (Fin p) → ℝ}
    (A : ∀ e, AF (physicalDomain U K) (physicalF U K e) (P e) (h e)) :
    Sys (physicalDomain U K) (physicalF U K) P h := by
  classical
  refine ⟨A,L.end_disjoint,fun e f => ?_⟩
  have h₂ : ({e,f} : Finset (Option (Fin p))).card <
      (Finset.univ : Finset (Option (Fin p))).card := by
    rw [Finset.card_univ,Fintype.card_option,Fintype.card_fin]
    have := Finset.card_le_two (a:=e) (b:=f)
    have := L.two
    omega
  obtain ⟨g,_,hg⟩ := Finset.exists_mem_notMem_of_card_lt_card h₂
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hg
  exact ⟨g,hg⟩

/-- Low collars cover actual relative neighborhoods of their ends. The outer
collar covers the part of the exterior domain outside a genuine compact C;
each inner collar covers the domain portion of a neighborhood of its hole. -/
structure EndExhaustion (P : Option (Fin p) → ℂ → ℂ) (h : Option (Fin p) → ℝ) : Prop where
  outer : ∀ t > 0, ∃ C ⊆ U, IsCompact C ∧
    physicalDomain U K \ C ⊆ P none '' S t
  inner : ∀ i t, 0 < t → ∃ O, IsOpen O ∧ K i ⊆ O ∧
    O ∩ physicalDomain U K ⊆ P (some i) '' S t

/-- Removing all low collars of any fixed positive fraction of the annular
height leaves a compact subset of the actual punctured plane. -/
theorem PhysicalHoles.compact_cutoff {P : Option (Fin p) → ℂ → ℂ} {h : Option (Fin p) → ℝ}
    (A : Sys (physicalDomain U K) (physicalF U K) P h)
    (E : EndExhaustion (U:=U) (K:=K) P h)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1/4) :
    IsCompact (Cp (physicalDomain U K) P h η) := by
  classical
  let t : Option (Fin p) → ℝ := fun e => (1/2-2*η)*h e
  have ht (e : Option (Fin p)) : 0 < t e := mul_pos (by linarith) (A.pos e)
  have hth (e : Option (Fin p)) : t e ≤ h e := by
    dsimp [t]
    nlinarith [A.pos e,mul_pos hη (A.pos e)]
  obtain ⟨C,hCU,hCc,hC⟩ := E.outer _ (ht none)
  choose O hOo hKO hOY using fun i => E.inner i (t (some i)) (ht (some i))
  let V : Set ℂ := ⋃ e, P e '' S (t e)
  have hVo : IsOpen V := isOpen_iUnion fun e =>
    image_open (A.af e) (isOpen_S _) (S_mono (hth e))
  have hEq : Cp (physicalDomain U K) P h η = (C \ ⋃ i, O i) \ V := by
    ext w
    change w ∈ physicalDomain U K \ V ↔ w ∈ (C \ ⋃ i, O i) \ V
    constructor
    · intro hw
      have hwC : w ∈ C := by
        by_contra n
        apply hw.2
        exact mem_iUnion.mpr ⟨none,hC ⟨hw.1,n⟩⟩
      have hwO : w ∉ ⋃ i, O i := by
        intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact hw.2 (mem_iUnion.mpr ⟨some i,hOY i ⟨hi,hw.1⟩⟩)
      exact ⟨⟨hwC,hwO⟩,hw.2⟩
    · intro hw
      have hwK : w ∉ ⋃ i, K i := by
        intro hk
        obtain ⟨i,hi⟩ := mem_iUnion.mp hk
        exact hw.1.2 (mem_iUnion.mpr ⟨i,hKO i hi⟩)
      exact ⟨⟨hCU hw.1.1,hwK⟩,hw.2⟩
  rw [hEq]
  exact (hCc.inter_right (isOpen_iUnion hOo).isClosed_compl).inter_right hVo.isClosed_compl

end GeneralMultibrot.CanonicalCoreArea
