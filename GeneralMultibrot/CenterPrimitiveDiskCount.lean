/-
SPDX-License-Identifier: Apache-2.0
Actual primitive generation disk count and graph distance.
Adapted from Kaarel Kurik's KahnTreeA1.lean, pinned 1927e00ddc59,
retaining the full quantitative 2^l−1 subdivision argument.
-/
module
public import GeneralMultibrot.CenterPrimitiveSubdivision
public import GeneralMultibrot.PrimitiveFiniteDiskGraph

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitivePreimageContacts GeneralMultibrot.CenterPrimitiveConnector
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.CenterPrimitiveSubdivision
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveDiskCount
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
include hd hc M hDisj

omit hDisj in
theorem hull_zero_le {l : ℕ} : hull K M.φ 0 (preVertices d p c 0)⊆hull K M.φ 0 (preVertices d p c l) := by
  simpa using root_hull_mono hd hc M 0 l

theorem component_stable (n : ℕ) {m : ℕ} {w : ℂ} (hw : w∈preDiskUnion d p c m) :
    connectedComponentIn (preDiskUnion d p c (m+n)) w=connectedComponentIn (preDiskUnion d p c m) w :=
  disk_component_mono hd hc M hDisj m n hw

omit hDisj in
theorem disk_iter_mem {m n : ℕ} {w : ℂ} : w∈preDiskUnion d p c (m+n)↔F^[n] w∈preDiskUnion d p c m :=
  iterate_disks_mem hd hc M m n

variable {x y : ℂ}
theorem actual_primitive_disk_count (l : ℕ) : ∀ x y, Ed K M.φ 0 (preVertices d p c 0) (preDiskUnion d p c 0) x y →
    ∃ s : Finset (Set ℂ), s.card = 2 ^ l - 1 ∧ ∀ C ∈ s, ∃ w ∈ seg K M.φ x y, w ≠ x ∧ w ≠ y ∧ w ∈ preDiskUnion d p c (p * l) ∧ C = connectedComponentIn (preDiskUnion d p c (p * l)) w := by
  classical
  induction l with
  | zero => exact fun x y _ => ⟨∅, by simp, by simp⟩
  | succ l ih =>
    intro x y h
    have B := actual_primitive_level_connector_data hd hc M hDisj p
    have A := B.A
    have hs : preDiskUnion d p c 0 ⊆ preDiskUnion d p c p := by simpa using disks_mono hd hc M 0 p
    have en : p * (l + 1) = p * l + p := by ring
    have hs' : preDiskUnion d p c p ⊆ preDiskUnion d p c (p * (l + 1)) := by rw [en, add_comm]; exact disks_mono hd hc M p _
    have hxK := A.sub (hull_zero_le hd hc M h.xQ); have hyK := A.sub (hull_zero_le hd hc M h.yQ)
    obtain ⟨m, m1, m2, m3, m4⟩ := actual_kahn_4_8 hd hc M hDisj h
    have hmQ := A.seg_sub (hull_zero_le hd hc M h.xQ) (hull_zero_le hd hc M h.yQ) m1
    have hmK := A.sub hmQ
    -- the disk of `m` is neither the one of `x` nor the one of `y`
    have far : ∀ q ∈ preDiskUnion d p c 0, q ∈ seg K M.φ x y → (∀ w ∈ seg K M.φ q m, w ≠ q → w ∉ preDiskUnion d p c 0) → q ≠ m → m ∉ connectedComponentIn (preDiskUnion d p c p) q := fun q hq hq1 hq2 hne hm => by
      have e := component_stable hd hc M hDisj p hq
      rw [zero_add] at e
      rw [e] at hm
      exact hq2 m (A.right (A.segK hxK hyK hq1) hmK) hne.symm (connectedComponentIn_subset _ _ hm)
    -- one half
    have half : ∀ q ∈ preDiskUnion d p c 0, q ∈ seg K M.φ x y → (∀ w ∈ seg K M.φ q m, w ≠ q → w ∉ preDiskUnion d p c 0) → q ≠ m →
        ∃ s : Finset (Set ℂ), s.card = 2 ^ l - 1 ∧ ∀ C ∈ s, ∃ w ∈ seg K M.φ q m, w ≠ q ∧ w ∈ preDiskUnion d p c (p * (l + 1)) ∧ w ∉ preDiskUnion d p c p ∧ C = connectedComponentIn (preDiskUnion d p c (p * (l + 1))) w := by
      intro q hq hq1 hq2 hne
      have hqQ := A.seg_sub (hull_zero_le hd hc M h.xQ) (hull_zero_le hd hc M h.yQ) hq1
      have hqK := A.sub hqQ
      obtain ⟨x', hx', y', hy', hE⟩ := B.find hqQ hmQ (hs hq) m4 (far q hq hq1 hq2 hne)
      obtain ⟨s, s1, s2⟩ := ih _ _ (actual_ed_image hd hc M hE)
      obtain ⟨-, i2⟩ := map_segment_iterate hd hc M (A.sub hE.xQ) (A.sub hE.yQ) hE.int (n := p) (by omega)
      have s3 : ∀ C ∈ s, ∃ w ∈ seg K M.φ x' y', w ≠ x' ∧ w ≠ y' ∧ w ∈ preDiskUnion d p c (p * (l + 1)) ∧ C = connectedComponentIn (preDiskUnion d p c (p * l)) (F^[p] w) := fun C hC => by
        obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2 C hC
        rw [← i2] at w1
        obtain ⟨v, hv, rfl⟩ := w1
        exact ⟨v, hv, fun e => w2 (by rw [e]), fun e => w3 (by rw [e]), by rw [en]; exact (disk_iter_mem hd hc M).2 w4, w5⟩
      choose! g g1 g2 g3 g4 g5 using s3
      refine ⟨s.image fun C => connectedComponentIn (preDiskUnion d p c (p * (l + 1))) (g C), ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, s1]
        intro C hC C' hC' e
        have e : connectedComponentIn (preDiskUnion d p c (p * (l + 1))) (g C) = connectedComponentIn (preDiskUnion d p c (p * (l + 1))) (g C') := e
        rw [g5 C hC, g5 C' hC']
        refine connectedComponentIn_eq ?_
        have hsub : F^[p] '' connectedComponentIn (preDiskUnion d p c (p * (l + 1))) (g C) ⊆ connectedComponentIn (preDiskUnion d p c (p * l)) (F^[p] (g C)) := by
          refine (isPreconnected_connectedComponentIn.image _ ((show Continuous F from by unfold criticalIter;fun_prop).iterate p).continuousOn).subset_connectedComponentIn ⟨_, mem_connectedComponentIn (g4 C hC), rfl⟩ ?_
          rintro _ ⟨w, hw, rfl⟩
          have := connectedComponentIn_subset _ _ hw
          rw [en] at this; exact (disk_iter_mem hd hc M).1 this
        exact hsub ⟨g C', e ▸ mem_connectedComponentIn (g4 C' hC'), rfl⟩
      · intro C' hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
        have h3 := hE.int _ (g1 C hC) (g2 C hC) (g3 C hC)
        exact ⟨g C, A.sub' hqK hmK hx' hy' (g1 C hC), fun e => h3 (e ▸ hs hq), g4 C hC, h3, rfl⟩
    obtain ⟨t1, t2⟩ := A.split hxK hyK m1
    have hx1 : ∀ w ∈ seg K M.φ x m, w ≠ x → w ∉ preDiskUnion d p c 0 := fun w hw hne => h.int w (t1 ▸ Or.inl hw) hne fun e => by
      have : y ∈ seg K M.φ x m ∩ seg K M.φ m y := ⟨e ▸ hw, A.right hmK hyK⟩
      rw [t2] at this; exact m3 this.symm
    have hy1 : ∀ w ∈ seg K M.φ y m, w ≠ y → w ∉ preDiskUnion d p c 0 := fun w hw hne => by
      rw [A.symm hmK hyK] at hw
      refine h.int w (t1 ▸ Or.inr hw) (fun e => ?_) hne
      have : x ∈ seg K M.φ x m ∩ seg K M.φ m y := ⟨A.left hxK hmK, e ▸ hw⟩
      rw [t2] at this; exact m2 this.symm
    obtain ⟨s, s1, s2⟩ := half x h.xE (A.left hxK hyK) hx1 m2.symm
    obtain ⟨s', s1', s2'⟩ := half y h.yE (A.right hxK hyK) hy1 m3.symm
    have B' := actual_primitive_level_connector_data hd hc M hDisj (p * (l + 1))
    set cp := connectedComponentIn (preDiskUnion d p c (p * (l + 1))) with hcp
    -- the disk of `m` is not in the two families
    have cm : ∀ w ∈ preDiskUnion d p c (p * (l + 1)), w ∉ preDiskUnion d p c p → cp w ≠ cp m := fun w hw hw' e => by
      have e1 : cp m = connectedComponentIn (preDiskUnion d p c p) m := by
        rw [hcp, en, add_comm]; exact component_stable hd hc M hDisj _ m4
      have hm : w ∈ cp w := mem_connectedComponentIn hw
      rw [e, e1] at hm
      exact hw' (connectedComponentIn_subset _ _ hm)
    have dj : Disjoint s s' := Finset.disjoint_left.2 fun C hC hC' => by
      obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2 C hC
      obtain ⟨w', w1', w2', w3', w4', w5'⟩ := s2' C hC'
      rw [A.symm hmK hyK] at w1'
      have hwK := B'.EK w3; have hwK' := B'.EK w3'
      have hc := B'.seg_cp w3 (show w' ∈ cp w from w5 ▸ w5' ▸ mem_connectedComponentIn w3')
      refine cm w w3 w4 (connectedComponentIn_eq (hc ?_))
      have : seg K M.φ w w' = seg K M.φ w m ∪ seg K M.φ m w' := A.join hwK hmK hwK' (Subset.antisymm
        (t2 ▸ inter_subset_inter (A.sub' hxK hmK w1 (A.right hxK hmK)) (A.sub' hmK hyK (A.left hmK hyK) w1')) (singleton_subset_iff.2 ⟨A.right hwK hmK, A.left hmK hwK'⟩))
      rw [this]; exact Or.inl (A.right hwK hmK)
    refine ⟨insert (cp m) (s ∪ s'), ?_, fun C hC => ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint dj, s1, s1', pow_succ]
      · have := Nat.one_le_two_pow (n := l); omega
      · rw [Finset.mem_union]
        rintro (hC | hC)
        · obtain ⟨w, -, -, w3, w4, w5⟩ := s2 _ hC; exact cm w w3 w4 w5.symm
        · obtain ⟨w, -, -, w3, w4, w5⟩ := s2' _ hC; exact cm w w3 w4 w5.symm
    · rcases Finset.mem_insert.1 hC with rfl | hC
      · exact ⟨m, m1, m2, m3, hs' m4, rfl⟩
      rcases Finset.mem_union.1 hC with hC | hC
      · obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2 C hC
        exact ⟨w, t1 ▸ Or.inl w1, w2, fun e => w4 (e ▸ hs h.yE), w3, w5⟩
      · obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2' C hC
        rw [A.symm hmK hyK] at w1
        exact ⟨w, t1 ▸ Or.inr w1, fun e => w4 (e ▸ hs h.xE), w2, w3, w5⟩

/-- **[Kah06, Corollary 4.10]** in the plane, for any graph that describes the arcs between the disks of level `p l`. -/
theorem actual_primitive_graph_distance (l : ℕ) (h : Ed K M.φ 0 (preVertices d p c 0) (preDiskUnion d p c 0) x y)
    {T : Type} {G : SimpleGraph T} {j : Set ℂ → T} (hj : Function.Injective j)
    (hG : ∀ u v, G.Adj u v ↔ ∃ x y, Ed K M.φ 0 (preVertices d p c (p * l)) (preDiskUnion d p c (p * l)) x y ∧ u = j (connectedComponentIn (preDiskUnion d p c (p * l)) x) ∧ v = j (connectedComponentIn (preDiskUnion d p c (p * l)) y)) :
    2 ^ l ≤ G.dist (j (connectedComponentIn (preDiskUnion d p c (p * l)) x)) (j (connectedComponentIn (preDiskUnion d p c (p * l)) y)) := by
  have B₀ := actual_primitive_level_connector_data hd hc M hDisj 0
  have B := actual_primitive_level_connector_data hd hc M hDisj (p * l)
  have hs : preDiskUnion d p c 0 ⊆ preDiskUnion d p c (p * l) := by simpa using disks_mono hd hc M 0 (p * l)
  have e : ∀ q ∈ preDiskUnion d p c 0, connectedComponentIn (preDiskUnion d p c (p * l)) q = connectedComponentIn (preDiskUnion d p c 0) q := fun q hq => by
    have := component_stable hd hc M hDisj (p * l) hq
    rwa [zero_add] at this
  obtain ⟨s, s1, s2⟩ := actual_primitive_disk_count hd hc M hDisj l x y h
  have h1 := B.dist_le hj hG (x := x) (y := y) ⟨hull_zero_le hd hc M h.xQ, hs h.xE⟩ ⟨hull_zero_le hd hc M h.yQ, hs h.yE⟩ (by rw [e x h.xE, e y h.yE]; exact B₀.ends' h) s fun C hC => by
    obtain ⟨w, w1, w2, w3, w4, rfl⟩ := s2 C hC
    have h2 := h.int w w1 w2 w3
    refine ⟨fun e' => ?_, fun e' => ?_, w, w1, w4, rfl⟩
    · rw [e x h.xE] at e'; exact h2 (connectedComponentIn_subset _ _ (e' ▸ mem_connectedComponentIn w4))
    · rw [e y h.yE] at e'; exact h2 (connectedComponentIn_subset _ _ (e' ▸ mem_connectedComponentIn w4))
  have := Nat.one_le_two_pow (n := l)
  omega


end
end GeneralMultibrot.CenterPrimitiveDiskCount
