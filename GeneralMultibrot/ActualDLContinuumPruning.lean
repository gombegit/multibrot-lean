/-
Degree-independent continuum pruning for the actual DL obstacle
continua. Adapted from Kaarel Kurik mandelbrot-mlc, MLC/WvA.lean
section 1, commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. The topology is unchanged in arbitrary degree.
-/
module
public import GeneralMultibrot.TauCeti.Topology.Continuum
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
namespace GeneralMultibrot.ActualDLContinuumPruning
set_option maxHeartbeats 1800000
/-- removal of countably many open connected sets `V i` with at most one frontier point in the full continuum `E` leaves a full continuum -/
def Remove : Prop := ∀ (ι : Type) [Countable ι] (E : Set ℂ) (V : ι → Set ℂ) (e : ℂ), IsCompact E → IsConnected E → IsPreconnected Eᶜ → e ∈ E → (∀ i, IsOpen (V i)) → (∀ i, IsPreconnected (V i)) →
  (∀ i, (V i \ E).Nonempty) → (∀ i, (frontier (V i) ∩ E).Subsingleton) → (∀ i, e ∉ V i) → IsCompact (E \ ⋃ i, V i) ∧ IsConnected (E \ ⋃ i, V i) ∧ IsPreconnected (E \ ⋃ i, V i)ᶜ

/-- one sector -/
lemma remove_one {E V : Set ℂ} (hE : IsPreconnected E) (hc : IsClosed E) (hV : IsOpen V) (hf : (frontier V ∩ E).Subsingleton) : IsPreconnected (E \ V) := by
  have hd : IsClosed (E \ V) := hc.sdiff hV
  -- a closed part of `E \ V` that contains the frontier point is closed together with `E ∩ V`
  have key : ∀ A B : Set ℂ, IsClosed A → IsClosed B → E \ V ⊆ A ∪ B → (E \ V ∩ B).Nonempty → (E \ V ∩ (A ∩ B)) = ∅ → frontier V ∩ E ⊆ A → E \ V ∩ A = ∅ ∧ E ∩ V = ∅ := fun A B hA hB hAB h1 h2 h3 => by
    have h4 : IsClosed ((E \ V ∩ A) ∪ (E ∩ closure V)) := (hd.inter hA).union (hc.inter isClosed_closure)
    have h5 : IsClosed (E \ V ∩ B) := hd.inter hB
    have h6 : (E ∩ ((E \ V ∩ A ∪ E ∩ closure V) ∩ (E \ V ∩ B))) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hzE, h7, h8, h9⟩ := hz
      have h10 : z ∈ A := by
        rcases h7 with h7 | h7
        · exact h7.2
        · exact h3 ⟨by rw [hV.frontier_eq]; exact ⟨h7.2, h8.2⟩, hzE⟩
      exact eq_empty_iff_forall_notMem.1 h2 z ⟨h8, h10, h9⟩
    by_contra hcon
    have h7 : (E ∩ (E \ V ∩ A ∪ E ∩ closure V)).Nonempty := by
      by_contra h
      refine hcon ⟨?_, ?_⟩ <;> refine eq_empty_of_forall_notMem fun z hz => h ⟨z, ?_, ?_⟩
      · exact hz.1.1
      · exact Or.inl hz
      · exact hz.1
      · exact Or.inr ⟨hz.1, subset_closure hz.2⟩
    have h8 := isPreconnected_closed_iff.1 hE _ _ h4 h5 (fun z hz => ?_) h7 (h1.mono fun z (hz : z ∈ E \ V ∩ B) => ⟨hz.1.1, hz⟩)
    · rw [h6] at h8; exact h8.ne_empty rfl
    · by_cases h : z ∈ V
      · exact Or.inl (Or.inr ⟨hz, subset_closure h⟩)
      · rcases hAB ⟨hz, h⟩ with h' | h'
        · exact Or.inl (Or.inl ⟨⟨hz, h⟩, h'⟩)
        · exact Or.inr ⟨⟨hz, h⟩, h'⟩
  refine isPreconnected_closed_iff.2 fun A B hA hB hAB h1 h2 => ?_
  by_contra h3
  rw [not_nonempty_iff_eq_empty] at h3
  rcases (frontier V ∩ E).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact h1.ne_empty (key A B hA hB hAB h2 h3 (by rw [h]; exact empty_subset _)).1
  · have h4 : frontier V ∩ E ⊆ {x} := fun z hz => hf hz hx
    have h5 : x ∈ E \ V := ⟨hx.2, by have := hx.1; rw [hV.frontier_eq] at this; exact this.2⟩
    rcases hAB h5 with h | h
    · exact h1.ne_empty (key A B hA hB hAB h2 h3 (h4.trans (singleton_subset_iff.2 h))).1
    · exact h2.ne_empty (key B A hB hA (by rwa [union_comm]) h1 (by rwa [inter_comm B A]) (h4.trans (singleton_subset_iff.2 h))).1

/-- **Removing sectors from a full continuum.** -/
theorem remove : Remove := fun ι _ E V e hE hEc hf he hV hVc hne hfr heV => by
  have hU : IsOpen (⋃ i, V i) := isOpen_iUnion hV
  refine ⟨hE.diff hU, ⟨⟨e, he, by simpa using heV⟩, ?_⟩, ?_⟩
  · rcases isEmpty_or_nonempty ι with h | h
    · simpa using hEc.isPreconnected
    obtain ⟨u, hu⟩ := exists_surjective_nat ι
    -- the first `k` sets removed
    have h1 : ∀ k : ℕ, IsPreconnected (E \ ⋃ i ∈ Finset.range k, V (u i)) := fun k => by
      induction k with
      | zero => simpa using hEc.isPreconnected
      | succ k ih =>
        have e1 : E \ ⋃ i ∈ Finset.range (k + 1), V (u i) = (E \ ⋃ i ∈ Finset.range k, V (u i)) \ V (u k) := by
          ext z; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists, Nat.lt_succ_iff_lt_or_eq]
          exact ⟨fun h => ⟨⟨h.1, fun i hi => h.2 i (Or.inl hi)⟩, h.2 k (Or.inr rfl)⟩, fun h => ⟨h.1.1, fun i hi => hi.elim (h.1.2 i) fun hi => hi ▸ h.2⟩⟩
        rw [e1]
        exact remove_one ih (hE.isClosed.sdiff (isOpen_biUnion fun i _ => hV _)) (hV _) ((hfr _).anti (inter_subset_inter_right _ sdiff_subset))
    have e2 : E \ ⋃ i, V i = ⋂ k : ℕ, E \ ⋃ i ∈ Finset.range k, V (u i) := by
      ext z; simp only [Set.mem_sdiff, mem_iUnion, mem_iInter, Finset.mem_range, not_exists]
      exact ⟨fun h k => ⟨h.1, fun i _ => h.2 _⟩, fun h => ⟨(h 0).1, fun i => by obtain ⟨k, rfl⟩ := hu i; exact (h (k + 1)).2 k (Nat.lt_succ_self k)⟩⟩
    rw [e2]
    exact TauCeti.isPreconnected_iInter_of_directed (Antitone.directed_ge fun a b hab => sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun i hi => Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hab)))
      (fun k => hE.diff (isOpen_biUnion fun i _ => hV _)) h1
  · have e3 : (E \ ⋃ i, V i)ᶜ = Eᶜ ∪ ⋃ i, (Eᶜ ∪ V i) := by
      ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_iUnion, mem_union, not_and, not_not]
      constructor
      · intro h; by_cases hz : z ∈ E
        · obtain ⟨i, hi⟩ := h hz; exact Or.inr ⟨i, Or.inr hi⟩
        · exact Or.inl hz
      · rintro (h | ⟨i, h | h⟩) hz
        · exact absurd hz h
        · exact absurd hz h
        · exact ⟨i, h⟩
    rw [e3]
    obtain ⟨w, hw⟩ : (Eᶜ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      exact noncompact_univ ℂ (h ▸ hE)
    rcases isEmpty_or_nonempty ι with h | h
    · simpa using hf
    refine hf.union w hw (mem_iUnion.2 ⟨Classical.arbitrary ι, Or.inl hw⟩) (isPreconnected_iUnion ⟨w, mem_iInter.2 fun i => Or.inl hw⟩ fun i => ?_)
    obtain ⟨z, hz, hz'⟩ := hne i
    exact hf.union z hz' hz (hVc i)


end GeneralMultibrot.ActualDLContinuumPruning
