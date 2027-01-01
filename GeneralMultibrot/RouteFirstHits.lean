/-
Private general-degree Multibrot.
Adaptation of Kaarel Kurik, mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/Walks.lean, Apache-2.0.
Degree-neutral first-hit route topology, no quadratic map assumptions.
-/
module
public import GeneralMultibrot.MarkedRouteRegion

@[expose] public section

open Set MeasureTheory ENNReal
open scoped Classical Finset

noncomputable section
namespace GeneralMultibrot.RouteFirstHits

section Comb
variable {σ V : Type*}

/-- The successive vertices of a walk with segments `f 0, f 1, …`. -/
def vis (src : σ → V) (tgt : σ → Option V) (f : ℕ → σ) : ℕ → Option V
  | 0 => some (src (f 0))
  | n + 1 => tgt (f n)

/-- The distinct vertices met up to time `n`. -/
def met (v : ℕ → Option V) (n : ℕ) : Finset V := ((Finset.range (n + 1)).image v).eraseNone

/-- The time of arrival at the `k`-th distinct vertex other than the start. -/
def hit (v : ℕ → Option V) (k : ℕ) : ℕ := sInf {n | k + 1 ≤ #(met v n)}

lemma mem_met {v : ℕ → Option V} {n : ℕ} {x : V} : x ∈ met v n ↔ ∃ k ≤ n, v k = some x := by
  simp [met]

lemma met_mono (v : ℕ → Option V) {n n' : ℕ} (h : n ≤ n') : met v n ⊆ met v n' := fun x hx => by
  rw [mem_met] at hx ⊢; obtain ⟨k, hk, h1⟩ := hx; exact ⟨k, hk.trans h, h1⟩

lemma card_met_zero (v : ℕ → Option V) : #(met v 0) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  rw [mem_met] at ha hb
  obtain ⟨k, hk, h1⟩ := ha; obtain ⟨k', hk', h2⟩ := hb
  obtain rfl : k = 0 := by omega
  obtain rfl : k' = 0 := by omega
  exact Option.some.inj (h1.symm.trans h2)

lemma one_le_card_met {v : ℕ → Option V} {x : V} (h : v 0 = some x) (n : ℕ) : 1 ≤ #(met v n) :=
  Finset.card_pos.2 ⟨x, mem_met.2 ⟨0, Nat.zero_le _, h⟩⟩

lemma met_succ (v : ℕ → Option V) (n : ℕ) : (v (n + 1) = none ∧ met v (n + 1) = met v n) ∨
    ∃ x, v (n + 1) = some x ∧ met v (n + 1) = insert x (met v n) := by
  rcases h : v (n + 1) with _ | x
  · refine Or.inl ⟨rfl, ?_⟩
    ext y; rw [mem_met, mem_met]
    constructor
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_or_ge k (n + 1) with h2 | h2
      · exact ⟨k, by omega, h1⟩
      · obtain rfl : k = n + 1 := by omega
        rw [h] at h1; cases h1
    · rintro ⟨k, hk, h1⟩; exact ⟨k, by omega, h1⟩
  · refine Or.inr ⟨x, rfl, ?_⟩
    ext y; rw [Finset.mem_insert, mem_met, mem_met]
    constructor
    · rintro ⟨k, hk, h1⟩
      rcases Nat.lt_or_ge k (n + 1) with h2 | h2
      · exact Or.inr ⟨k, by omega, h1⟩
      · obtain rfl : k = n + 1 := by omega
        rw [h] at h1; exact Or.inl (Option.some.inj h1).symm
    · rintro (rfl | ⟨k, hk, h1⟩)
      · exact ⟨n + 1, le_rfl, h⟩
      · exact ⟨k, by omega, h1⟩

lemma card_met_succ_le (v : ℕ → Option V) (n : ℕ) : #(met v (n + 1)) ≤ #(met v n) + 1 := by
  rcases met_succ v n with ⟨-, h⟩ | ⟨x, -, h⟩ <;> rw [h]
  · omega
  · exact Finset.card_insert_le _ _

variable {v : ℕ → Option V} {k n : ℕ}

lemma le_card_hit (h : ∃ n, k + 1 ≤ #(met v n)) : k + 1 ≤ #(met v (hit v k)) :=
  Nat.sInf_mem (show {n | k + 1 ≤ #(met v n)}.Nonempty from h)

lemma hit_le (h : k + 1 ≤ #(met v n)) : hit v k ≤ n := Nat.sInf_le h

lemma lt_of_lt_hit (h : n < hit v k) : #(met v n) ≤ k := by
  by_contra hc; exact absurd (hit_le (v := v) (k := k) (n := n) (by omega)) (by omega)

lemma hit_pos (hk : 1 ≤ k) (h : ∃ n, k + 1 ≤ #(met v n)) : 0 < hit v k := by
  by_contra h0
  have h1 := le_card_hit h
  rw [show hit v k = 0 by omega] at h1
  have := card_met_zero v; omega

lemma card_hit (h : ∃ n, k + 1 ≤ #(met v n)) : #(met v (hit v k)) = k + 1 := by
  refine le_antisymm ?_ (le_card_hit h)
  rcases Nat.eq_zero_or_pos (hit v k) with h0 | h0
  · rw [h0]; have := card_met_zero v; omega
  · obtain ⟨n, hn⟩ : ∃ n, hit v k = n + 1 := ⟨hit v k - 1, by omega⟩
    have h1 := lt_of_lt_hit (v := v) (k := k) (n := n) (by omega)
    rw [hn]; have := card_met_succ_le v n; omega

lemma hit_new (hk : 1 ≤ k) (h : ∃ n, k + 1 ≤ #(met v n)) :
    ∃ x, v (hit v k) = some x ∧ x ∉ met v (hit v k - 1) := by
  have h0 := hit_pos hk h
  obtain ⟨n, hn⟩ : ∃ n, hit v k = n + 1 := ⟨hit v k - 1, by omega⟩
  have h1 := lt_of_lt_hit (v := v) (k := k) (n := n) (by omega)
  have h2 := card_hit h
  rw [hn] at h2 ⊢
  rcases met_succ v n with ⟨-, h3⟩ | ⟨x, h3, h4⟩
  · rw [h3] at h2; omega
  · refine ⟨x, h3, fun hx => ?_⟩
    rw [h4, Finset.insert_eq_of_mem (by simpa using hx)] at h2; omega

lemma hit_lt_hit {k' : ℕ} (hkk : k < k') (h : ∃ n, k' + 1 ≤ #(met v n)) : hit v k < hit v k' := by
  have h' : ∃ n, k + 1 ≤ #(met v n) := h.imp fun n hn => by omega
  have h1 := card_hit h'
  have h2 := card_hit h
  have : hit v k ≤ hit v k' := hit_le (by omega)
  refine lt_of_le_of_ne this fun he => ?_
  rw [he] at h1; omega

/-- What the topology says about a path `v` whose `k`-th terminal segment is a vertical side inside
the little rectangle of a bundle with start `R` and first hits `I 1, …, I k`: traced backwards from its `k`-th hit,
it stays in the big rectangle, which meets no islands but `I 1, …, I k`; or it leaves through the base on `R`,
and from there it crosses `I 1, …, I k` (p. 23, using [KL09b, Lemma 2.9]). -/
def Trace (v : ℕ → Option V) (R : Option V) (I : ℕ → Option V) (k : ℕ) : Prop :=
  (∀ n ≤ hit v k, ∃ j, 1 ≤ j ∧ j ≤ k ∧ v n = I j) ∨
    ∃ n₀ ≤ hit v k, v n₀ = R ∧ ∀ j, 1 ≤ j → j ≤ k → ∃ n, n₀ < n ∧ n ≤ hit v k ∧ v n = I j

/-- The counting step in the proof of Lemma 3.9: a path as in `Trace` that does not return to its start
starts at `R`. -/
theorem start_eq_of_trace {R : V} {I : ℕ → Option V} (h : ∃ n, k + 1 ≤ #(met v n))
    (hv0 : (v 0).isSome) (hret : ∀ n, 1 ≤ n → n ≤ hit v k → v n ≠ v 0)
    (hI : ∀ j, 1 ≤ j → j ≤ k → (I j).isSome ∧ I j ≠ some R)
    (hinj : ∀ i j, 1 ≤ i → i < j → j ≤ k → I i ≠ I j)
    (ht : Trace v (some R) I k) : v 0 = some R := by
  have hc := card_hit h
  have himg : #((Finset.Icc 1 k).image I) = k := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]; · omega
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · exact absurd hij (hinj i j hi.1 h1 hj.2)
    · exact h1
    · exact absurd hij.symm (hinj j i hj.1 h1 hi.2)
  have hmap : #((met v (hit v k)).image some) = k + 1 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective V), hc]
  rcases ht with h1 | ⟨n₀, hn₀, hR, h2⟩
  · exfalso
    have : (met v (hit v k)).image some ⊆ (Finset.Icc 1 k).image I := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n, hn, hnx⟩ := mem_met.1 hx
      obtain ⟨j, hj1, hj2, hj⟩ := h1 n hn
      exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, by rw [← hj, hnx]⟩
    have := Finset.card_le_card this
    omega
  · have hsub : insert (some R) ((Finset.Icc 1 k).image I) ⊆ (met v (hit v k)).image some := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Finset.mem_image.2 ⟨R, mem_met.2 ⟨n₀, hn₀, hR⟩, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_Icc] at hj
        obtain ⟨n, -, hn, hnj⟩ := h2 j hj.1 hj.2
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hI j hj.1 hj.2).1
        exact Finset.mem_image.2 ⟨x, mem_met.2 ⟨n, hn, hnj.trans hx⟩, hx.symm⟩
    have hnot : some R ∉ (Finset.Icc 1 k).image I := fun hm => by
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 hm
      rw [Finset.mem_Icc] at hj
      exact (hI j hj.1 hj.2).2 he
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_insert_of_notMem hnot, himg, hmap])
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv0
    have hm : some x ∈ (met v (hit v k)).image some :=
      Finset.mem_image.2 ⟨x, mem_met.2 ⟨0, Nat.zero_le _, hx⟩, rfl⟩
    rw [← heq] at hm
    rcases Finset.mem_insert.1 hm with h3 | h3
    · rw [hx, h3]
    · exfalso
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h3
      rw [Finset.mem_Icc] at hj
      obtain ⟨n, hn0, hn, hnj⟩ := h2 j hj.1 hj.2
      exact hret n (by omega) hn (by rw [hnj, he, hx])

/-! ### Counting -/

/-- Vertices at the end of a walk of exactly `k` admissible segments from `S`. -/
def Reach (src : σ → V) (tgt : σ → Option V) (ok : σ → Prop) (S : Set V) : ℕ → Set V
  | 0 => S
  | k + 1 => {y | ∃ s, src s ∈ Reach src tgt ok S k ∧ ok s ∧ tgt s = some y}

lemma Reach.mono {src : σ → V} {tgt : σ → Option V} {ok ok' : σ → Prop} {S : Set V}
    (h : ∀ s, ok s → ok' s) : ∀ k, Reach src tgt ok S k ⊆ Reach src tgt ok' S k
  | 0 => subset_rfl
  | k + 1 => fun _ ⟨s, h1, h2, h3⟩ => ⟨s, Reach.mono h k h1, h s h2, h3⟩

/-- In a walk whose segments are admissible for the cutoffs of the times they are used at, all vertices
met so far lie within `#met - 1` steps of the start, by segments admissible for the last cutoff. -/
lemma met_subset_reach {src : σ → V} {tgt : σ → Option V} {ok : ℕ → σ → Prop}
    (hok : ∀ s s' x, s ≤ s' → ok s x → ok s' x) {f : ℕ → σ} {n : ℕ}
    (hchain : ∀ i < n, vis src tgt f i = some (src (f i)))
    (ha : ∀ i < n, ok #(met (vis src tgt f) i) (f i)) :
    ∀ x ∈ met (vis src tgt f) n, ∃ k ≤ #(met (vis src tgt f) n) - 1,
      x ∈ Reach src tgt (ok (#(met (vis src tgt f) n) - 1)) {src (f 0)} k := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨k, hk, h⟩ := mem_met.1 hx
    obtain rfl : k = 0 := by omega
    exact ⟨0, Nat.zero_le _, (Option.some.inj h).symm⟩
  | succ n ih =>
    have ih := ih (fun i hi => hchain i (by omega)) (fun i hi => ha i (by omega))
    rcases met_succ (vis src tgt f) n with ⟨-, h⟩ | ⟨y, hy, h⟩
    · rw [h]; exact ih
    · by_cases hmem : y ∈ met (vis src tgt f) n
      · rw [h, Finset.insert_eq_of_mem hmem]; exact ih
      · have h1 : 1 ≤ #(met (vis src tgt f) n) :=
          one_le_card_met (v := vis src tgt f) (x := src (f 0)) rfl n
        have hc : #(met (vis src tgt f) (n + 1)) = #(met (vis src tgt f) n) + 1 := by
          rw [h, Finset.card_insert_of_notMem hmem]
        have hup : ∀ k, Reach src tgt (ok (#(met (vis src tgt f) n) - 1)) {src (f 0)} k ⊆
            Reach src tgt (ok (#(met (vis src tgt f) (n + 1)) - 1)) {src (f 0)} k :=
          Reach.mono fun s => hok _ _ _ (by omega)
        intro x hx
        rw [h, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · obtain ⟨k, hk, hk'⟩ := ih (src (f n)) (mem_met.2 ⟨n, le_rfl, hchain n (by omega)⟩)
          refine ⟨k + 1, by omega, f n, hup k hk', ?_, hy⟩
          rw [hc, Nat.add_sub_cancel]; exact ha n (by omega)
        · obtain ⟨k, hk, hk'⟩ := ih x hx
          exact ⟨k, by omega, hup k hk'⟩

lemma encard_biUnion_le {α β : Type*} {S : Set α} {f : α → Set β} {a b : ℕ} (hS : S.encard ≤ a)
    (hf : ∀ x ∈ S, (f x).encard ≤ b) : (⋃ x ∈ S, f x).encard ≤ (a * b : ℕ) := by
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hS
  have h1 : ∀ x ∈ S, (f x).Finite := fun x hx => (Set.encard_le_coe_iff_finite_ncard_le.1 (hf x hx)).1
  refine Set.encard_le_coe_iff_finite_ncard_le.2 ⟨hfin.biUnion h1, ?_⟩
  let g : α → Finset β := fun x => if h : x ∈ S then (h1 x h).toFinset else ∅
  have h2 : (⋃ x ∈ S, f x) = ↑(hfin.toFinset.biUnion g) := by
    ext y
    simp only [mem_iUnion, Finset.coe_biUnion, Finite.coe_toFinset, exists_prop, g]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    simp [hx]
  rw [h2, Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ b fun x hx => ?_).trans ?_
  · have hx' : x ∈ S := hfin.mem_toFinset.1 hx
    simp only [g, hx', dite_true]
    rw [← Set.ncard_eq_toFinset_card (f x) (h1 x hx')]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 (hf x hx')).2
  · rw [← Set.ncard_eq_toFinset_card S hfin]
    exact Nat.mul_le_mul_right _ hcard

/-- Out-degree at most `q`: at most `a q^k` vertices after `k` steps. -/
lemma encard_reach_le {src : σ → V} {tgt : σ → Option V} {ok : σ → Prop} {S : Set V} {a q : ℕ}
    (hS : S.encard ≤ a) (hq : ∀ x, {s | src s = x ∧ ok s}.encard ≤ q) :
    ∀ k, (Reach src tgt ok S k).encard ≤ (a * q ^ k : ℕ)
  | 0 => by simpa [Reach] using hS
  | k + 1 => by
    have h1 := encard_biUnion_le (encard_reach_le (tgt := tgt) hS hq k) (fun x _ => hq x)
    have h2 : some '' Reach src tgt ok S (k + 1) ⊆
        tgt '' ⋃ x ∈ Reach src tgt ok S k, {s | src s = x ∧ ok s} := by
      rintro _ ⟨y, ⟨s, h1, h2, h3⟩, rfl⟩
      exact ⟨s, mem_iUnion₂.2 ⟨_, h1, rfl, h2⟩, h3⟩
    rw [← (Option.some_injective V).encard_image]
    refine (encard_le_encard h2).trans ((encard_image_le _ _).trans (h1.trans (le_of_eq ?_)))
    rw [pow_succ, mul_assoc]

/-- At most `∑_{k<n} a q^k` vertices in fewer than `n` steps. -/
lemma encard_reach_lt_le {src : σ → V} {tgt : σ → Option V} {ok : σ → Prop} {S : Set V} {a q : ℕ}
    (hS : S.encard ≤ a) (hq : ∀ x, {s | src s = x ∧ ok s}.encard ≤ q) (n : ℕ) :
    (⋃ k ∈ Finset.range n, Reach src tgt ok S k).encard ≤ (∑ k ∈ Finset.range n, a * q ^ k : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert (by simp), Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (encard_reach_le hS hq n) ih)

end Comb

section Hits
variable {V W : Type*} {v : ℕ → Option V} {k : ℕ}

lemma met_map {φ : V → W} (v : ℕ → Option V) (n : ℕ) :
    met (fun n => (v n).map φ) n = (met v n).image φ := by
  ext y; simp only [mem_met, Finset.mem_image, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, x, hx, rfl⟩; exact ⟨x, ⟨k, hk, hx⟩, rfl⟩
  · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩; exact ⟨k, hk, x, hx, rfl⟩

lemma card_met_map {φ : V → W} (hφ : Function.Injective φ) (v : ℕ → Option V) (n : ℕ) :
    #(met (fun n => (v n).map φ) n) = #(met v n) := by
  rw [met_map, Finset.card_image_of_injective _ hφ]

lemma hit_map {φ : V → W} (hφ : Function.Injective φ) (v : ℕ → Option V) (k : ℕ) :
    hit (fun n => (v n).map φ) k = hit v k := by
  unfold hit; simp only [card_met_map hφ]

/-- The first hits are vertices, different from the start and from each other. -/
lemma hits_ne_start {R : V} (h : ∃ n, k + 1 ≤ #(met v n)) (h0 : v 0 = some R) (hk : 1 ≤ k) :
    (v (hit v k)).isSome ∧ v (hit v k) ≠ some R := by
  obtain ⟨x, hx, hnot⟩ := hit_new hk h
  refine ⟨by rw [hx]; rfl, fun he => hnot ?_⟩
  rw [hx] at he; obtain rfl := Option.some.inj he
  exact mem_met.2 ⟨0, Nat.zero_le _, h0⟩

lemma hits_ne {i j : ℕ} (h : ∃ n, j + 1 ≤ #(met v n)) (hij : i < j) : v (hit v i) ≠ v (hit v j) := by
  obtain ⟨x, hx, hnot⟩ := hit_new (by omega) h
  intro he
  have := hit_lt_hit hij h
  exact hnot (mem_met.2 ⟨hit v i, by omega, he.trans hx⟩)

/-- Up to its `k`-th first hit the path `v` joins different islands: its prefix `C_j` joins the starting island `R` to
`I_j ≠ R`, and its `j`-th terminal segment joins an island to `I_j`, a different one. This is what makes the surfaces that
carry these paths admissible in [KL09b, Lemma 2.1], which is stated for a connected surface that is not an annulus: a
component of `Σ°`, with some islands filled, meets the outer boundary `G⁻¹(∂U)` by [Jas26a, Lemma 3.6], so if it carries a
path between two different islands, it has at least three boundary circles ([Jas26a, end of Section 3.5]). -/
def JoinsDistinct (v : ℕ → Option V) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → (v 0).isSome ∧ (v (hit v j)).isSome ∧ (v (hit v j - 1)).isSome ∧
    v (hit v j) ≠ v 0 ∧ v (hit v j) ≠ v (hit v j - 1)

end Hits

end GeneralMultibrot.RouteFirstHits
