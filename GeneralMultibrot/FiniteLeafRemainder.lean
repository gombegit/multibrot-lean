/-
SPDX-License-Identifier: Apache-2.0
Connectedness of a finite physical regulated-hull complement of a
leaf disk, derived from actual unique marked attachment, and
fullness of an ordered one-point attachment model.
-/
module

public import GeneralMultibrot.FiniteHullBoundary
public import GeneralMultibrot.PlanarTopologyFacts
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

open Set Filter Topology Function Relation
open scoped Classical

namespace GeneralMultibrot.FiniteLeafRemainder

noncomputable section
set_option linter.style.haveILetI false

/-- Collapse the unique leaf to its unique neighboring piece.
Every remaining contact persists; a contact involving the deleted leaf
becomes a reflexive step. This gives genuine connectedness after removing
the physical leaf set when the truncated neighboring piece is connected. -/
theorem connected_remainder_of_unique_contact {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι→Set X) (hA : ∀ i,IsClosed (A i)) (hne : ∀ i,(A i).Nonempty)
    (hConn : IsPreconnected (⋃ i,A i)) {i₀ j₀ : ι} (hji : j₀≠i₀)
    (hUnique : ∀ k, k≠i₀ → (A i₀∩A k).Nonempty → k=j₀)
    (hRemain : ∀ k,k≠i₀→IsPreconnected (A k\A i₀)) :
    IsPreconnected ((⋃ i,A i)\A i₀) := by
  let I := {k : ι // k≠i₀}
  let B (k : I) : Set X := A k.val\A i₀
  let collapse (k : ι) : I :=
    if h : k=i₀ then ⟨j₀,hji⟩ else ⟨k,h⟩
  have hcollapse (k : I) : collapse k.val=k := by
    dsimp [collapse]; rw [dite_eq_right k.property]
  have hcollapse₀ : collapse i₀=⟨j₀,hji⟩ := by simp [collapse]
  have hmap (a b : ι) (he : (A a∩A b).Nonempty) :
      ReflTransGen (fun u v : I=>(B u∩B v).Nonempty) (collapse a) (collapse b) := by
    by_cases ha : a=i₀
    · subst a
      by_cases hb : b=i₀
      · subst b; exact .refl
      · have hb' := hUnique b hb he
        rw [hcollapse₀,hb']
        have h := hcollapse (⟨j₀,hji⟩ : I)
        rw [h]
    · by_cases hb : b=i₀
      · subst b
        have ha' := hUnique a ha (by simpa [inter_comm] using he)
        rw [hcollapse₀,ha']
        have h := hcollapse (⟨j₀,hji⟩ : I)
        rw [h]
      · by_cases hab : a=b
        · subst b; exact .refl
        · obtain ⟨x,hxa,hxb⟩ := he
          have hxNot : x∉A i₀ := by
            intro hx
            have ha' := hUnique a ha ⟨x,hx,hxa⟩
            have hb' := hUnique b hb ⟨x,hx,hxb⟩
            exact hab (ha'.trans hb'.symm)
          rw [show collapse a=(⟨a,ha⟩:I) from hcollapse (⟨a,ha⟩:I),
            show collapse b=(⟨b,hb⟩:I) from hcollapse (⟨b,hb⟩:I)]
          exact .single ⟨x,⟨hxa,hxNot⟩,⟨hxb,hxNot⟩⟩
  have hpaths (a b : ι) (h : ReflTransGen (fun a b=>(A a∩A b).Nonempty) a b) :
      ReflTransGen (fun u v : I=>(B u∩B v).Nonempty) (collapse a) (collapse b) := by
    induction h with
    | refl => exact .refl
    | tail h₁ h₂ ih=> exact ih.trans (hmap _ _ h₂)
  have hK (u v : I) : ReflTransGen (fun a b : I=>(B a∩B b).Nonempty) u v := by
    have h := hpaths u.val v.val
      (GeneralMultibrot.FiniteHullBoundary.finite_closed_contacts_connected A hA hne hConn u.val v.val)
    rwa [hcollapse u,hcollapse v] at h
  have hBconn := IsPreconnected.iUnion_of_reflTransGen (fun k : I=>hRemain k.val k.property) hK
  have hEq : (⋃ k,B k)=((⋃ i,A i)\A i₀) := by
    ext x; constructor
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨k.val,hk.1⟩,hk.2⟩
    · rintro ⟨hx,hn⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      have hk0 : k≠i₀ := fun he=>hn (he ▸ hk)
      exact mem_iUnion.mpr ⟨⟨k,hk0⟩,⟨hk,hn⟩⟩
  rwa [←hEq]

/-- Truncating an injective compact physical arc at its initial endpoint
leaves an actual preconnected half-open arc. -/
theorem simple_arc_remove_start {X : Type*} [TopologicalSpace X]
    {γ : unitInterval→X} (hc : Continuous γ) (hi : Injective γ) :
    IsPreconnected (range γ\{γ 0}) := by
  have he : range γ\{γ 0}=γ '' Ioi (0:unitInterval) := by
    ext z; constructor
    · rintro ⟨⟨t,rfl⟩,hn⟩
      have ht : t≠0 := fun h=>hn (by rw [h]; exact mem_singleton _)
      have ht' : (0:unitInterval)<t := lt_of_le_of_ne (unitInterval.nonneg t) ht.symm
      exact ⟨t,ht',rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨mem_range_self t,fun he=>ne_of_gt (show (0:unitInterval)<t from ht) (hi he)⟩
  rw [he]
  exact isPreconnected_Ioi.image _ hc.continuousOn

/-- Actual physical finite leaf disk: it touches precisely one simple
connector at its first endpoint. The connected hull minus the disk
is connected, with no assumed exterior angular incidence. -/
theorem connected_finite_hull_leaf_remainder {ι κ : Type*} [Finite ι] [Finite κ]
    (C : ι→Set ℂ) (γ : κ→unitInterval→ℂ)
    (hC : ∀ i,IsCompact (C i)) (hDisk : ∀ i,IsConnected (C i))
    (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hγ : ∀ j,Continuous (γ j)) (hi : ∀ j,Injective (γ j))
    (hConn : IsPreconnected ((⋃ k,C k)∪⋃ l,range (γ l)))
    {i₀ : ι} {j₀ : κ}
    (hAttach : C i₀∩range (γ j₀)={γ j₀ 0})
    (hOther : ∀ j,j≠j₀→Disjoint (C i₀) (range (γ j))) :
    IsPreconnected (((⋃ k,C k)∪⋃ l,range (γ l))\C i₀) := by
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  let A : ι⊕κ→Set ℂ := Sum.elim C (fun j=>range (γ j))
  have hEq : (⋃ k,A k)=(⋃ k,C k)∪⋃ l,range (γ l) := by
    ext x; constructor
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      cases k with
      | inl i=>exact Or.inl (mem_iUnion.mpr ⟨i,hk⟩)
      | inr j=>exact Or.inr (mem_iUnion.mpr ⟨j,hk⟩)
    · rintro (hx|hx)
      · obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inl i,hi'⟩
      · obtain ⟨j,hj'⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inr j,hj'⟩
  have hA (k : ι⊕κ) : IsClosed (A k) := by
    cases k with
    | inl i=>exact (hC i).isClosed
    | inr j=>exact (isCompact_range (hγ j)).isClosed
  have hne (k : ι⊕κ) : (A k).Nonempty := by
    cases k with
    | inl i=>exact (hDisk i).nonempty
    | inr j=>exact ⟨γ j 0,mem_range_self 0⟩
  have hUnique (k : ι⊕κ) (hk : k≠Sum.inl i₀)
      (h : (A (Sum.inl i₀)∩A k).Nonempty) : k=Sum.inr j₀ := by
    cases k with
    | inl i =>
      have hi' : i≠i₀ := fun he=>hk (congrArg Sum.inl he)
      obtain ⟨x,hx,hy⟩ := h
      exact (disjoint_left.1 (hd i i₀ hi') hy hx).elim
    | inr j =>
      by_contra! hn
      have hj : j≠j₀ := fun he=>hn (congrArg Sum.inr he)
      obtain ⟨x,hx,hy⟩ := h
      exact disjoint_left.1 (hOther j hj) hx hy
  have hR (k : ι⊕κ) (hk : k≠Sum.inl i₀) :
      IsPreconnected (A k\A (Sum.inl i₀)) := by
    cases k with
    | inl i =>
      have hi' : i≠i₀ := fun he=>hk (congrArg Sum.inl he)
      change IsPreconnected (C i\C i₀)
      rw [(hd i i₀ hi').sdiff_eq_left]
      exact (hDisk i).isPreconnected
    | inr j =>
      change IsPreconnected (range (γ j)\C i₀)
      by_cases hj : j=j₀
      · subst j
        have eq : range (γ j₀)\C i₀=range (γ j₀)\{γ j₀ 0} := by
          ext x
          constructor
          · rintro ⟨hx,hn⟩
            exact ⟨hx,fun he=>hn (show x∈C i₀ from
              (show x∈C i₀∩range (γ j₀) from hAttach.symm ▸ he).1)⟩
          · rintro ⟨hx,hn⟩
            exact ⟨hx,fun he=>hn (hAttach ▸ (show x∈C i₀∩range (γ j₀) from ⟨he,hx⟩))⟩
        rw [eq]
        exact simple_arc_remove_start (hγ j₀) (hi j₀)
      · rw [(hOther j hj).symm.sdiff_eq_left]
        exact isPreconnected_range (hγ j)
  have h := connected_remainder_of_unique_contact A hA hne (hEq.symm ▸ hConn)
    (show Sum.inr j₀ ≠ (Sum.inl i₀:ι⊕κ) from Sum.inr_ne_inl) hUnique hR
  rwa [hEq] at h

/-! ## Fullness of a finite one-point attachment model -/

def initialPieces {X : Type*} (A : ℕ→Set X) (n : ℕ) : Set X :=
  ⋃ i∈Finset.range n,A i

theorem initialPieces_zero {X : Type*} (A : ℕ→Set X) : initialPieces A 0=∅ := by
  simp [initialPieces]

theorem initialPieces_succ {X : Type*} (A : ℕ→Set X) (n : ℕ) :
    initialPieces A (n+1)=initialPieces A n∪A n := by
  ext x
  simp only [initialPieces,mem_iUnion,Finset.mem_range,mem_union]
  constructor
  · rintro ⟨i,hi,hx⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · exact Or.inr hx
    · exact Or.inl ⟨i,h,hx⟩
  · rintro (⟨i,hi,hx⟩|hx)
    · exact ⟨i,hi.trans (Nat.lt_succ_self n),hx⟩
    · exact ⟨n,Nat.lt_succ_self n,hx⟩

/-- Ordered attachment of finitely many compact, full, preconnected
physical pieces at exactly one point per new piece preserves
compactness, connectedness and fullness. The first piece starts
the model. Janiszewski I is supplied by the proved pinned source. -/
theorem ordered_attachment_full (A : ℕ→Set ℂ) (N : ℕ)
    (hC : ∀ i<N,IsCompact (A i)) (hP : ∀ i<N,IsPreconnected (A i))
    (hF : ∀ i<N,IsPreconnected (A i)ᶜ)
    (hAttach : ∀ i<N,0 < i → ∃ z : ℂ,initialPieces A i∩A i={z}) :
    IsCompact (initialPieces A N) ∧ IsPreconnected (initialPieces A N) ∧
      IsPreconnected (initialPieces A N)ᶜ := by
  have h (n : ℕ) (hn : n≤N) :
      IsCompact (initialPieces A n) ∧ IsPreconnected (initialPieces A n) ∧
        IsPreconnected (initialPieces A n)ᶜ := by
    induction n with
    | zero =>
      rw [initialPieces_zero,compl_empty]
      exact ⟨isCompact_empty,isPreconnected_empty,isPreconnected_univ⟩
    | succ k ih =>
      obtain ⟨hkc,hkp,hkf⟩ := ih (Nat.le_of_lt hn)
      have hk : k<N := Nat.lt_of_succ_le hn
      rw [initialPieces_succ]
      by_cases hzero : k=0
      · subst k
        rw [initialPieces_zero,empty_union]
        exact ⟨hC 0 hk,hP 0 hk,hF 0 hk⟩
      · obtain ⟨z,hz⟩ := hAttach k hk (Nat.pos_of_ne_zero hzero)
        have hmem : z∈initialPieces A k∩A k := hz.symm ▸ mem_singleton z
        refine ⟨hkc.union (hC k hk),hkp.union z hmem.1 hmem.2 (hP k hk),?_⟩
        exact GeneralMultibrot.PlanarTopologyFacts.janiszewski_first
          _ _ hkc (hC k hk) hkf (hF k hk) (hz.symm ▸ isPreconnected_singleton)
  exact h N le_rfl

/-- A simple physical compact arc is itself a compact, preconnected
full piece. -/
theorem simple_arc_full_piece {γ : unitInterval→ℂ} (hc : Continuous γ) (hi : Injective γ) :
    IsCompact (range γ) ∧ IsPreconnected (range γ) ∧ IsPreconnected (range γ)ᶜ := by
  let P : Path (γ 0) (γ 1) := ⟨⟨γ,hc⟩,rfl,rfl⟩
  exact ⟨isCompact_range hc,isPreconnected_range hc,
    GeneralMultibrot.PlanarTopologyFacts.simple_path_compl_preconnected P hi⟩

/-- A physical closed disk presented by a global planar homeomorphism
is itself a compact, preconnected full piece. -/
theorem physical_closedDisk_full_piece (e : ℂ≃ₜℂ) :
    IsCompact (e '' Metric.closedBall 0 1) ∧
    IsPreconnected (e '' Metric.closedBall 0 1) ∧
    IsPreconnected (e '' Metric.closedBall 0 1)ᶜ := by
  have hRank : 1<Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  refine ⟨(isCompact_closedBall (0:ℂ) 1).image e.continuous,
    (convex_closedBall (0:ℂ) 1).isPreconnected.image _ e.continuous.continuousOn,?_⟩
  rw [←e.image_compl]
  exact ((TauCeti.isPathConnected_compl_closedBall hRank (0:ℂ) 1).isConnected.isPreconnected).image _
    e.continuous.continuousOn

/-- Consequently, a physically ordered union of actual disks and
simple arcs is full without a supplied hull-fullness assertion. -/
theorem ordered_disk_arc_hull_full (A : ℕ→Set ℂ) (N : ℕ)
    (hModel : ∀ i<N,
      (∃ e : ℂ≃ₜℂ,A i=e '' Metric.closedBall 0 1) ∨
      ∃ γ : unitInterval→ℂ,Continuous γ ∧ Injective γ ∧ A i=range γ)
    (hAttach : ∀ i<N,0 < i → ∃ z : ℂ,initialPieces A i∩A i={z}) :
    IsCompact (initialPieces A N) ∧ IsPreconnected (initialPieces A N) ∧
      IsPreconnected (initialPieces A N)ᶜ := by
  have h (i : ℕ) (hi : i<N) :
      IsCompact (A i) ∧ IsPreconnected (A i) ∧ IsPreconnected (A i)ᶜ := by
    rcases hModel i hi with ⟨e,he⟩|⟨γ,hc,hinj,he⟩
    · rw [he]; exact physical_closedDisk_full_piece e
    · rw [he]; exact simple_arc_full_piece hc hinj
  exact ordered_attachment_full A N (fun i hi=>(h i hi).1)
    (fun i hi=>(h i hi).2.1) (fun i hi=>(h i hi).2.2) hAttach

end
end GeneralMultibrot.FiniteLeafRemainder
