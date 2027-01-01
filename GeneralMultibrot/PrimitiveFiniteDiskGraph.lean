/-
SPDX-License-Identifier: Apache-2.0
Degree-independent finite physical disk graph lemmas from Kaarel
Kurik's KahnTreeBase.lean (pinned revision 1927e00d, Apache-2.0).
Adapted to actual regulated geometry; no dynamics assumed.
-/
module
public import GeneralMultibrot.PrimitiveFiniteRegulatedHull
public import GeneralMultibrot.PrimitiveIncidenceOrder

@[expose] public section
open Set Filter Topology Metric
namespace GeneralMultibrot.PrimitiveFiniteRegulatedHull.Dk
noncomputable section
set_option maxHeartbeats 5000000
open GeneralMultibrot.PrimitiveRegulatedCore
variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y E : Set ℂ} {x y : ℂ}
variable (B : Dk K φ o Y E)
include B
local notation "Q" => hull K φ o Y
local notation "cp" => connectedComponentIn E
local notation "⟦" x ", " y "⟧" => seg K φ x y
variable {V : Type} {G : SimpleGraph V} {j : Set ℂ → V} (hj : Function.Injective j)
  (hG : ∀ u v, G.Adj u v ↔ ∃ x y, Ed K φ o Y E x y ∧ u = j (connectedComponentIn E x) ∧ v = j (connectedComponentIn E y))
include hj hG

/-- a walk is carried by a closed connected subset of the tree, which meets no other disks -/
lemma carry {c d : V} (W : G.Walk c d) : ∀ x ∈ Q ∩ E, c = j (cp x) → ∀ y ∈ Q ∩ E, d = j (cp y) →
    ∃ S, IsClosed S ∧ IsPreconnected S ∧ S ⊆ Q ∧ x ∈ S ∧ y ∈ S ∧ ∀ w ∈ S ∩ E, j (cp w) ∈ W.support := by
  have base : ∀ x ∈ Q ∩ E, ∀ y ∈ Q ∩ E, cp x = cp y → IsClosed ⟦x, y⟧ ∧ IsPreconnected ⟦x, y⟧ ∧ ⟦x, y⟧ ⊆ Q ∧ x ∈ ⟦x, y⟧ ∧ y ∈ ⟦x, y⟧ ∧ ∀ w ∈ ⟦x, y⟧, cp w = cp x := fun x hx y hy e => by
    have hxK := B.EK hx.2; have hyK := B.EK hy.2
    exact ⟨(B.A.cpt hxK hyK).isClosed, B.A.pre hxK hyK, B.A.seg_sub hx.1 hy.1, B.A.left hxK hyK, B.A.right hxK hyK, fun w hw =>
      (connectedComponentIn_eq (B.seg_cp hx.2 (e ▸ mem_connectedComponentIn hy.2) hw)).symm⟩
  induction W with
  | nil =>
    intro x hx h1 y hy h2
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base x hx y hy (hj (h1.symm.trans h2))
    exact ⟨_, b1, b2, b3, b4, b5, fun w hw => by rw [b6 w hw.1, ← h1]; simp⟩
  | cons hadj W ih =>
    intro x hx h1 y hy h2
    obtain ⟨e, e', he, h3, h4⟩ := (hG _ _).1 hadj
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base x hx e ⟨he.xQ, he.xE⟩ (hj (h1.symm.trans h3))
    obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := ih e' ⟨he.yQ, he.yE⟩ h4 y hy h2
    have heK := B.EK he.xE; have heK' := B.EK he.yE
    refine ⟨⟦x, e⟧ ∪ (⟦e, e'⟧ ∪ S), b1.union ((B.A.cpt heK heK').isClosed.union s1), b2.union e b5 (Or.inl (B.A.left heK heK')) ((B.A.pre heK heK').union e' (B.A.right heK heK') s4 s2),
      union_subset b3 (union_subset (B.A.seg_sub he.xQ he.yQ) s3), Or.inl b4, Or.inr (Or.inr s5), ?_⟩
    rintro w ⟨hw | hw | hw, hwE⟩
    · rw [b6 w hw, ← h1]; simp
    · by_cases w1 : w = e
      · rw [w1, ← h3]; simp
      by_cases w2 : w = e'
      · rw [w2, ← h4]; simp
      exact absurd hwE (he.int w hw w1 w2)
    · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (s6 w ⟨hw, hwE⟩)

/-- the tree property of the blocks -/
lemma sep {X X' : Set ℂ} (hX : IsX K φ o Y E X) (hX' : IsX K φ o Y E X') {q r q' r' : ℂ} (hq : q ∈ closure X ∩ E) (hr : r ∈ closure X ∩ E)
    (hq' : q' ∈ closure X' ∩ E) (hr' : r' ∈ closure X' ∩ E) (hv : cp r = cp r') (W : G.Walk (j (cp q)) (j (cp q'))) (hW : j (cp r) ∉ W.support) : X = X' := by
  have cQ := fun {r} (h : r ∈ closure X) => B.cl_X hX h
  have cQ' := fun {r} (h : r ∈ closure X') => B.cl_X hX' h
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := B.carry hj hG W q ⟨cQ hq.1, hq.2⟩ rfl q' ⟨cQ' hq'.1, hq'.2⟩ rfl
  have hrS : r ∉ S := fun h => hW (s6 r ⟨h, hr.2⟩)
  have hK := fun {r} (hr : r ∈ E) => B.EK hr
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 s1.isOpen_compl r hrS
  obtain ⟨w, w1, w2, w3⟩ := B.A.H.seg_near B.A.hAF (hK hr.2) (hK hq.2) (fun h => hrS (h ▸ s4)) hρ
  have wS : w ∉ S := hρ' w3
  have wX : w ∈ X := B.thru hX hr.1 hq.1 w1 w2 fun h => wS (h ▸ s4)
  have hP : IsPreconnected (S ∪ (⟦q', r'⟧ ∪ ⟦r', r⟧)) :=
    s2.union q' s5 (Or.inl (B.A.left (hK hq'.2) (hK hr'.2))) ((B.A.pre (hK hq'.2) (hK hr'.2)).union r' (B.A.right (hK hq'.2) (hK hr'.2)) (B.A.left (hK hr'.2) (hK hr.2)) (B.A.pre (hK hr'.2) (hK hr.2)))
  have h1 := B.A.conv hP (union_subset s3 (union_subset (B.A.seg_sub (cQ' hq'.1) (cQ' hr'.1)) (B.A.seg_sub (cQ' hr'.1) (cQ hr.1))))
    (Or.inr (Or.inr (B.A.right (hK hr'.2) (hK hr.2)))) (Or.inl s4) w1
  have wE := (hX.sub wX).2
  rcases h1 with h | h | h
  · exact absurd h wS
  · refine hX.eq_of hX' wX (B.thru hX' hq'.1 hr'.1 h ?_ ?_)
    · rintro rfl; exact wE hq'.2
    · rintro rfl; exact wE hr'.2
  · exact absurd (B.conv r' hr'.2 r (hv ▸ mem_connectedComponentIn hr.2) h) wE

omit hj in
/-- the graph is connected -/
lemma reach : ∀ x ∈ Q ∩ E, ∀ y ∈ Q ∩ E, G.Reachable (j (cp x)) (j (cp y)) := by
  intro x hx y hy
  -- the vertices at a point of the tree
  let R : ℂ → Set V := fun u => {v | (u ∈ E ∧ v = j (cp u)) ∨ (u ∉ E ∧ ∃ q ∈ closure (connectedComponentIn (Q \ E) u) ∩ E, v = j (cp q))}
  have hf : ∀ u ∈ Q, u ∉ E → ∀ e ∈ Q ∩ E, ∃ q ∈ ⟦u, e⟧, q ∈ E ∧ q ∈ closure (connectedComponentIn (Q \ E) u) := fun u hu huE e he => by
    obtain ⟨q, hq, q1, q2⟩ := B.A.first (B.A.sub hu) (B.EK he.2) B.cl he.2
    have hqQ := B.A.seg_sub hu he.1 q1
    refine ⟨q, q1, hq, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    have huq : u ≠ q := fun h => huE (h ▸ hq)
    obtain ⟨r, r1, r2, r3⟩ := B.A.H.seg_near B.A.hAF (B.EK hq) (B.A.sub hu) huq.symm hε
    refine ⟨r, ?_, by rwa [dist_comm]⟩
    rw [B.A.symm (B.A.sub hu) (B.EK hq)] at r1
    have hrQ := B.A.seg_sub hu hqQ r1
    refine in_comp (B.A.pre (B.A.sub hu) (B.A.sub hrQ)) (B.A.left (B.A.sub hu) (B.A.sub hrQ)) (B.A.right (B.A.sub hu) (B.A.sub hrQ)) fun s hs => ⟨B.A.seg_sub hu hrQ hs, fun hsE => ?_⟩
    have h1 : s ∈ ⟦u, q⟧ ∩ E := ⟨B.A.sub' (B.A.sub hu) (B.EK hq) (B.A.left (B.A.sub hu) (B.EK hq)) r1 hs, hsE⟩
    rw [q2] at h1
    have h2 : q ∈ ⟦u, r⟧ := h1 ▸ hs
    exact r2 (B.A.H.seg_antisymm B.A.hJ B.A.hAF (B.EK hq) (B.A.sub hu) (by rwa [B.A.symm (B.A.sub hu) (B.EK hq)]) (by rwa [B.A.symm (B.A.sub hu) (B.A.sub hrQ)]))
  have hne : ∀ u ∈ Q, (R u).Nonempty := fun u hu => by
    by_cases h : u ∈ E
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨q, -, h1, h2⟩ := hf u hu h x hx
      exact ⟨_, Or.inr ⟨h, q, ⟨h2, h1⟩, rfl⟩⟩
  have hX : ∀ u ∈ Q, u ∉ E → IsX K φ o Y E (connectedComponentIn (Q \ E) u) := fun u hu h => ⟨u, ⟨hu, h⟩, rfl⟩
  have adj : ∀ {X}, IsX K φ o Y E X → ∀ q ∈ closure X ∩ E, ∀ q' ∈ closure X ∩ E, G.Reachable (j (cp q)) (j (cp q')) := fun hX q hq q' hq' => by
    by_cases h : q = q'
    · rw [h]
    · exact ((hG _ _).2 ⟨q, q', B.ed hX hq.1 hq'.1 hq.2 hq'.2 h, rfl, rfl⟩).reachable
  have key : ∀ u ∈ Q, ∀ᶠ u' in 𝓝[Q] u, ∀ v ∈ R u, ∀ v' ∈ R u', G.Reachable v v' := fun u hu => by
    by_cases h : u ∈ E
    · obtain ⟨O, hO, hO'⟩ := B.loc u h
      filter_upwards [B.A.near hu hO, self_mem_nhdsWithin] with u' h1 hu' v hv v' hv'
      obtain ⟨-, rfl⟩ | ⟨h2, -⟩ := hv
      swap; · exact absurd h h2
      obtain ⟨h2, rfl⟩ | ⟨h2, q', hq', rfl⟩ := hv'
      · rw [connectedComponentIn_eq (hO' ⟨h1 (B.A.left (B.A.sub hu') (B.A.sub hu)), h2⟩)]
      · obtain ⟨q, q1, q2, q3⟩ := hf u' hu' h2 u ⟨hu, h⟩
        rw [connectedComponentIn_eq (hO' ⟨h1 q1, q2⟩)]
        exact adj (hX u' hu' h2) q ⟨q3, q2⟩ q' hq'
    · filter_upwards [B.A.near hu (B.cl.isOpen_compl.mem_nhds h), self_mem_nhdsWithin] with u' h1 hu' v hv v' hv'
      obtain ⟨h2, -⟩ | ⟨-, q, hq, rfl⟩ := hv
      · exact absurd h2 h
      have hK := B.A.sub hu; have hK' := B.A.sub hu'
      have h3 : u ∈ connectedComponentIn (Q \ E) u' := in_comp (B.A.pre hK' hK) (B.A.left hK' hK) (B.A.right hK' hK) fun s hs => ⟨B.A.seg_sub hu' hu hs, h1 hs⟩
      obtain ⟨h2, -⟩ | ⟨-, q', hq', rfl⟩ := hv'
      · exact absurd h2 (h1 (B.A.left hK' hK))
      rw [connectedComponentIn_eq h3] at hq'
      exact adj (hX u hu h) q hq q' hq'
  refine B.A.conn.induction₂' (fun u u' => ∀ v ∈ R u, ∀ v' ∈ R u', G.Reachable v v') (fun u hu => ?_) (fun a b c _ hb _ h1 h2 v hv v' hv' => ?_) hx.1 hy.1 _ (Or.inl ⟨hx.2, rfl⟩) _ (Or.inl ⟨hy.2, rfl⟩)
  · filter_upwards [key u hu] with u' h
    exact ⟨h, fun v hv v' hv' => (h v' hv' v hv).symm⟩
  · obtain ⟨m, hm⟩ := hne b hb
    exact (h1 v hv m hm).trans (h2 m hm v' hv')

/-- A walk passes through all disks on the arc between its ends: the count of [Jas26a, A.5, "The distances (2.2)", Step 3]. -/
lemma dist_le (hx : x ∈ Q ∩ E) (hy : y ∈ Q ∩ E) (hxy : cp x ≠ cp y) (s : Finset (Set ℂ)) (hs : ∀ C ∈ s, C ≠ cp x ∧ C ≠ cp y ∧ ∃ w ∈ ⟦x, y⟧, w ∈ E ∧ C = cp w) :
    s.card + 1 ≤ G.dist (j (cp x)) (j (cp y)) := by
  classical
  obtain ⟨W, hW⟩ := (B.reach hG x hx y hy).exists_walk_length_eq_dist
  obtain ⟨S, s1, s2, s3, s4, s5, s6⟩ := B.carry hj hG W x hx rfl y hy rfl
  have h1 := B.A.conv s2 s3 s4 s5
  have h2 : (insert (cp x) (insert (cp y) s)).image j ⊆ W.support.toFinset := by
    intro v hv
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hv
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.1 hC with rfl | hC
    · simp
    rcases Finset.mem_insert.1 hC with rfl | hC
    · simp
    obtain ⟨-, -, w, w1, w2, rfl⟩ := hs C hC
    exact s6 w ⟨h1 w1, w2⟩
  have h3 := (Finset.card_le_card h2).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hj, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, SimpleGraph.Walk.length_support, hW] at h3
  · omega
  · exact fun h => (hs _ h).2.1 rfl
  · rw [Finset.mem_insert]; rintro (h | h)
    · exact hxy h
    · exact (hs _ h).1 rfl


end
end GeneralMultibrot.PrimitiveFiniteRegulatedHull.Dk
