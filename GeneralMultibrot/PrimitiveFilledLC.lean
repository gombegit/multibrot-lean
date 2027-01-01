/-
SPDX-License-Identifier: Apache-2.0
Adapted from Kaarel Kurik, mandelbrot-mlc (pinned Apache-2.0 commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296), MLC/ModelFactsC.lean.
Generic topology only: compact filled set connected and locally
connected from connected/LC frontier, null interior components, and
LC component closures. This is independent of dynamical degree.
-/
module
public import GeneralMultibrot.PrimitiveRegulatedTopology

@[expose] public section
set_option autoImplicit true
set_option maxHeartbeats 5000000

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
namespace GeneralMultibrot.PrimitiveFilledLC
noncomputable section
variable {K V : Set ℂ}

/-- the closure of a component meets the Julia set -/
lemma cl_meets (hK : IsCompact K) (hV : Comp K V) : (closure V ∩ frontier K).Nonempty := by
  have hb : Bornology.IsBounded V := hK.isBounded.subset hV.sub
  have h1 : (frontier V).Nonempty := nonempty_frontier_iff.2 ⟨hV.nonempty, fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)⟩
  obtain ⟨v, hv⟩ := h1
  rw [hV.isOpen.frontier_eq] at hv
  exact ⟨v, hv.1, (show ∀ w : ℂ,w∈K∧w∉interior K→w∈frontier K from fun w hw=>⟨subset_closure hw.1,hw.2⟩) _ ⟨closure_minimal hV.sub hK.isClosed hv.1, fun h => hv.2 (hV.mem_of_int hv.1 h)⟩⟩

/-- the filled Julia set is connected if the Julia set is -/
theorem fill_conn (hK : IsCompact K) (hJc : IsPreconnected (frontier K)) : IsPreconnected K := by
  rcases (frontier K).eq_empty_or_nonempty with h | ⟨j, hj⟩
  · intro
    have h1 : interior K = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨v, -, hv⟩ := cl_meets hK (V := connectedComponentIn (interior K) w) ⟨w, hw, rfl⟩
      rw [h] at hv; exact hv
    have h2 : K = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => by
      by_cases h3 : w ∈ interior K
      · rw [h1] at h3; exact h3
      · have := (show ∀ w : ℂ,w∈K∧w∉interior K→w∈frontier K from fun w hw=>⟨subset_closure hw.1,hw.2⟩) _ ⟨hw, h3⟩; rw [h] at this; exact this
    rw [h2]; exact isPreconnected_empty _
  refine isPreconnected_of_forall j fun w hw => ?_
  by_cases h3 : w ∈ interior K
  · have hV : Comp K (connectedComponentIn (interior K) w) := ⟨w, h3, rfl⟩
    obtain ⟨v, hv, hv'⟩ := cl_meets hK hV
    exact ⟨_, union_subset (closure_minimal hV.sub hK.isClosed) hK.isClosed.frontier_subset, Or.inr hj, Or.inl (subset_closure (mem_connectedComponentIn h3)),
      hV.conn.closure.union v hv hv' hJc⟩
  · exact ⟨_, hK.isClosed.frontier_subset, hj, (show ∀ w : ℂ,w∈K∧w∉interior K→w∈frontier K from fun w hw=>⟨subset_closure hw.1,hw.2⟩) _ ⟨hw, h3⟩, hJc⟩

/-- **Local connectivity of the filled Julia set**, from that of the Julia set and the smallness of the components -/
theorem fill_lc (hK : IsCompact K) (hnull : ∀ ε > 0, {V | Comp K V ∧ ε < diam V}.Finite) (hch : ∀ V, Comp K V → LC (closure V)) (hJl : LC (frontier K)) : LC K := by
  intro x hx O hO
  by_cases hxi : x ∈ interior K
  · obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem hO (mem_interior_iff_mem_nhds.1 hxi))
    exact ⟨ball x r, hr', (convex_ball x r).isPreconnected, mem_ball_self hr, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨A, a1, a2, a3, a4⟩ := hJl x ((show ∀ w : ℂ,w∈K∧w∉interior K→w∈frontier K from fun w hw=>⟨subset_closure hw.1,hw.2⟩) _ ⟨hx, hxi⟩) (ball x (ε / 4)) (ball_mem_nhds _ (by positivity))
  obtain ⟨η₀, hη₀, hA₀⟩ := Metric.mem_nhdsWithin_iff.1 a4
  set η := min η₀ (ε / 4) with hη
  have hη0 : 0 < η := by positivity
  have hA : ball x η ∩ frontier K ⊆ A := (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hA₀
  have hfin := hnull (η / 2) (by positivity)
  have hN : ∀ V, ∃ N : Set ℂ, Comp K V ∧ x ∈ closure V → N ⊆ ball x ε ∩ closure V ∧ IsPreconnected N ∧ x ∈ N ∧ N ∈ 𝓝[closure V] x := fun V => by
    by_cases h : Comp K V ∧ x ∈ closure V
    · obtain ⟨N, hN⟩ := hch V h.1 x h.2 (ball x ε) (ball_mem_nhds _ hε)
      exact ⟨N, fun _ => hN⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose N hN using hN
  set B₁ : Set (Set ℂ) := {V | (Comp K V ∧ η / 2 < diam V) ∧ x ∈ closure V} with hB₁
  set B₂ : Set (Set ℂ) := {V | (Comp K V ∧ diam V ≤ η / 2) ∧ (closure V ∩ A).Nonempty} with hB₂
  have hbd : ∀ {V}, Comp K V → Bornology.IsBounded (closure V) := fun hV => (hK.isBounded.subset hV.sub).closure
  have hclK : ∀ {V}, Comp K V → closure V ⊆ K := fun hV => closure_minimal hV.sub hK.isClosed
  have hAK : A ⊆ K := fun w hw => hK.isClosed.frontier_subset (a1 hw).2
  refine ⟨A ∪ ((⋃ V ∈ B₁, N V) ∪ ⋃ V ∈ B₂, closure V), ?_, ?_, Or.inl a3, ?_⟩
  · refine union_subset (fun w hw => ⟨hεO (ball_subset_ball (by linarith) (a1 hw).1), hAK hw⟩) (union_subset (iUnion₂_subset fun V hV => ?_) (iUnion₂_subset fun V hV => ?_))
    · exact fun w hw => ⟨hεO ((hN V ⟨hV.1.1, hV.2⟩).1 hw).1, hclK hV.1.1 ((hN V ⟨hV.1.1, hV.2⟩).1 hw).2⟩
    · obtain ⟨v, hv, hvA⟩ := hV.2
      refine fun w hw => ⟨hεO ?_, hclK hV.1.1 hw⟩
      have h1 := dist_le_diam_of_mem (hbd hV.1.1) hw hv
      rw [diam_closure] at h1
      have h2 := mem_ball.1 (a1 hvA).1
      have h3 : η ≤ ε / 4 := min_le_right _ _
      rw [mem_ball]
      linarith [dist_triangle w v x, hV.1.2]
  · refine isPreconnected_of_forall x ?_
    rintro w (hw | hw | hw)
    · exact ⟨A, subset_union_left, a3, hw, a2⟩
    · obtain ⟨V, hV, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨-, n2, n3, -⟩ := hN V ⟨hV.1.1, hV.2⟩
      exact ⟨N V, (subset_biUnion_of_mem (u := N) hV).trans (subset_union_left.trans subset_union_right), n3, hw, n2⟩
    · obtain ⟨V, hV, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨v, hv, hvA⟩ := hV.2
      exact ⟨A ∪ closure V, union_subset_union_right _ ((subset_biUnion_of_mem (u := fun V => closure V) hV).trans subset_union_right), Or.inl a3, Or.inr hw, a2.union v hvA hv hV.1.1.conn.closure⟩
  · have e1 : ∀ᶠ y in 𝓝[K] x, ∀ V ∈ {V | Comp K V ∧ η / 2 < diam V}, y ∈ closure V → x ∈ closure V ∧ y ∈ N V := by
      refine (eventually_all_finite hfin).2 fun V hV => ?_
      by_cases h : x ∈ closure V
      · have h1 := eventually_nhdsWithin_iff.1 (show ∀ᶠ y in 𝓝[closure V] x, y ∈ N V from (hN V ⟨hV.1, h⟩).2.2.2)
        filter_upwards [nhdsWithin_le_nhds h1] with y hy hy' using ⟨h, hy hy'⟩
      · filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds h)] with y hy hy' using absurd hy' hy
    filter_upwards [e1, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hη0))] with y y1 y2 y3
    by_cases hyi : y ∈ interior K
    · have hV : Comp K (connectedComponentIn (interior K) y) := ⟨y, hyi, rfl⟩
      have hyV := subset_closure (mem_connectedComponentIn hyi)
      set V := connectedComponentIn (interior K) y
      rcases lt_or_ge (η / 2) (diam V) with h | h
      · obtain ⟨h1, h2⟩ := y1 V ⟨hV, h⟩ hyV
        exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨V, ⟨⟨hV, h⟩, h1⟩, h2⟩))
      · refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨V, ⟨⟨hV, h⟩, ?_⟩, hyV⟩))
        obtain ⟨v, hv, hvJ⟩ := cl_meets hK hV
        refine ⟨v, hv, hA ⟨?_, hvJ⟩⟩
        have h1 := dist_le_diam_of_mem (hbd hV) hv hyV
        rw [diam_closure] at h1
        rw [mem_ball] at y3 ⊢
        linarith [dist_triangle v y x]
    · exact Or.inl (hA ⟨ball_subset_ball (by linarith) y3, (show ∀ w : ℂ,w∈K∧w∉interior K→w∈frontier K from fun w hw=>⟨subset_closure hw.1,hw.2⟩) _ ⟨y2, hyi⟩⟩)


end
end GeneralMultibrot.PrimitiveFilledLC
