/-
SPDX-License-Identifier: Apache-2.0
Actual complete-block graph flag extraction for retained walks;
degree-independent proof from Kurik Amplification.lean/AmpFinal.lean,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Integrates with the verified physical primitive disk Blocks.
-/
module
public import GeneralMultibrot.PrimitiveFiniteBlocks

@[expose] public section
open Set Finset
namespace GeneralMultibrot.PrimitiveFiniteRegulatedHull
noncomputable section
set_option maxHeartbeats 5000000
namespace Blocks
variable {V : Type*} {G : SimpleGraph V} (T : Blocks G)

/-- The flag of edges of the block `Q` at `v`. -/
def flag (v : V) (Q : T.B) : Set (Sym2 V) := {e | ∃ u ∈ T.verts Q, u ≠ v ∧ e = s(v, u)}

/-- After its last visit to `x`, a walk from `x` to `y ≠ x` leaves by an edge `x u` and then
avoids `x`. -/
lemma exists_last_exit [DecidableEq V] {x : V} : ∀ {v y : V} (w : G.Walk v y), x ∈ w.support →
    y ≠ x → ∃ u, G.Adj x u ∧ s(x, u) ∈ w.edges ∧ ∃ w' : G.Walk u y, x ∉ w'.support
  | _, _, .nil, hx, hy => by simp at hx; exact absurd hx.symm hy
  | v, y, .cons (v := b) h w, hx, hy => by
    by_cases hw : x ∈ w.support
    · obtain ⟨u, h1, h2, h3⟩ := exists_last_exit w hw hy
      exact ⟨u, h1, by simp [h2], h3⟩
    · have hxv : x = v := by simpa [hw] using hx
      subst hxv
      exact ⟨b, h, by simp, w, hw⟩

end Blocks

theorem exists_flags' {V : Type*} {G : SimpleGraph V} (T : Blocks G) {v v' : V} (hr : G.Reachable v v') (hvv : v ≠ v') :
    ∃ (x : ℕ → V) (Q : ℕ → T.B), (∀ i < G.dist v v', x i ∈ T.verts (Q i)) ∧
      (∀ i < G.dist v v', ∀ j < G.dist v v', i ≠ j →
        Disjoint (T.flag (x i) (Q i)) (T.flag (x j) (Q j))) ∧
      ∀ w : G.Walk v v', ∀ i < G.dist v v', ∃ e ∈ w.edges, e ∈ T.flag (x i) (Q i) := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  set q := G.dist v v'
  set x : ℕ → V := p.getVert
  have hx0 : x 0 = v := p.getVert_zero
  have hxq : x q = v' := by rw [← hp]; exact p.getVert_length
  have hadj : ∀ i < q, G.Adj (x i) (x (i + 1)) := fun i hi => p.adj_getVert_succ (hp ▸ hi)
  -- sub-walks of the geodesic
  have hsub : ∀ i j, i ≤ j → j ≤ q → ∃ w : G.Walk (x i) (x j), w.length = j - i ∧
      ∀ u ∈ w.support, ∃ k, i ≤ k ∧ k ≤ j ∧ u = x k := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact ⟨.nil, by simp, fun u hu => ⟨i, le_rfl, le_rfl, by simpa using hu⟩⟩
    | succ j hij ih =>
      intro hj
      obtain ⟨w, hw, hs⟩ := ih (by omega)
      refine ⟨w.concat (hadj j (by omega)), by rw [SimpleGraph.Walk.length_concat]; omega, ?_⟩
      intro u hu
      rw [SimpleGraph.Walk.support_concat, List.mem_append] at hu
      rcases hu with hu | hu
      · obtain ⟨k, h1, h2, h3⟩ := hs u hu; exact ⟨k, h1, by omega, h3⟩
      · exact ⟨j + 1, by omega, le_rfl, by simpa using hu⟩
  have hdist : ∀ i j, i ≤ j → j ≤ q → ∀ w : G.Walk (x i) (x j), j - i ≤ w.length := by
    intro i j hij hj w
    obtain ⟨w1, h1, -⟩ := hsub 0 i (Nat.zero_le _) (by omega)
    obtain ⟨w2, h2, -⟩ := hsub j q hj le_rfl
    have := SimpleGraph.dist_le (((w1.append w).append w2).copy hx0 hxq)
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append] at this
    change q ≤ _ at this
    omega
  have hne : ∀ i j, i < j → j ≤ q → x i ≠ x j := by
    intro i j hij hj he
    have := hdist i j hij.le hj (SimpleGraph.Walk.nil.copy rfl he)
    simp at this; omega
  have hnadj : ∀ i j, i + 1 < j → j ≤ q → ¬ G.Adj (x i) (x j) := by
    intro i j hij hj ha
    have := hdist i j (by omega) hj ha.toWalk
    simp at this; omega
  have hq0 : 0 < q := hr.pos_dist_of_ne hvv
  have : Nonempty T.B := ⟨(T.cover (hadj 0 hq0)).choose⟩
  choose! Q hQ1 hQ2 using fun i (hi : i < q) => T.cover (hadj i hi)
  have hQne : ∀ i, i + 1 < q → Q i ≠ Q (i + 1) := by
    intro i hi he
    exact hnadj i (i + 2) (by omega) (by omega)
      (T.complete (Q i) _ (hQ1 i (by omega)) _ (he ▸ hQ2 (i + 1) hi) (hne _ _ (by omega) (by omega)))
  have hdis : ∀ i j, i < j → j < q → Disjoint (T.flag (x i) (Q i)) (T.flag (x j) (Q j)) := by
    intro i j hij hj
    rw [Set.disjoint_left]
    rintro e ⟨u, hu, hune, rfl⟩ ⟨u', hu', hune', he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hne i j hij hj.le h1
    · rw [h2] at hu
      rw [← h1] at hu'
      have hQQ : Q i = Q j := T.edge_unique (hne i j hij hj.le) (hQ1 i (by omega)) hu hu' (hQ1 j hj)
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact hnadj i j h hj.le (T.complete (Q i) _ (hQ1 i (by omega)) _ hu (hne i j hij hj.le))
      · obtain rfl : j = i + 1 := by omega
        exact hQne i hj hQQ
  refine ⟨x, Q, hQ1, fun i hi j hj hij => ?_, fun w i hi => ?_⟩
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hdis i j h hj
    · exact (hdis j i h hi).symm
  · -- the walk visits `x i`
    obtain ⟨w2, -, hs2⟩ := hsub (i + 1) q (by omega) le_rfl
    have hav2 : x i ∉ w2.support := fun hm => by
      obtain ⟨k, h1, h2, h3⟩ := hs2 _ hm; exact hne i k (by omega) h2 h3
    have hvis : x i ∈ w.support := by
      by_contra hnot
      obtain ⟨w1, hav1⟩ : ∃ w1 : G.Walk (x 0) (x (i - 1)), 0 < i → x i ∉ w1.support := by
        obtain ⟨w1, -, hs1⟩ := hsub 0 (i - 1) (Nat.zero_le _) (by omega)
        refine ⟨w1, fun h0 hm => ?_⟩
        obtain ⟨k, h1, h2, h3⟩ := hs1 _ hm
        exact hne k i (by omega) (by omega) h3.symm
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exact hnot (by rw [h0, hx0]; exact w.start_mem_support)
      · have hi1 : i - 1 + 1 = i := by omega
        have h2 : x i ∈ T.verts (Q (i - 1)) := by have := hQ2 (i - 1) (by omega); rwa [hi1] at this
        have hQ' : Q (i - 1) = Q i := T.sep h2 (hQ1 i hi) (hQ1 (i - 1) (by omega)) (hQ2 i hi)
          (hne _ _ (by omega) (by omega)) (hne _ _ (by omega) (by omega)).symm
          ⟨(w1.reverse.append (w.copy hx0.symm hxq.symm)).append w2.reverse, by
            simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
              List.mem_reverse, SimpleGraph.Walk.support_copy, not_or]
            exact ⟨⟨hav1 h0, hnot⟩, hav2⟩⟩
        have := hQne (i - 1) (by omega)
        rw [hi1] at this
        exact this hQ'
    obtain ⟨u, hau, hue, w', hw'⟩ := Blocks.exists_last_exit w hvis (hxq ▸ (hne i q hi le_rfl).symm)
    obtain ⟨Q', h1, h2⟩ := T.cover hau
    have hQ' : Q' = Q i := T.sep h1 (hQ1 i hi) h2 (hQ2 i hi) hau.ne' (hne _ _ (by omega) hi).symm
      ⟨(w'.copy rfl hxq.symm).append w2.reverse, by
        simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
          List.mem_reverse, SimpleGraph.Walk.support_copy, not_or]
        exact ⟨hw', hav2⟩⟩
    exact ⟨_, hue, u, hQ' ▸ h2, hau.ne', rfl⟩


end
end GeneralMultibrot.PrimitiveFiniteRegulatedHull
