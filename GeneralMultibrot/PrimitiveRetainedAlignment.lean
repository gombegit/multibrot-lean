/-
SPDX-License-Identifier: Apache-2.0
Actual retained alignment support: source's Lemmas 4.1, 4.2, 4.4
adapted from Kurik AmpFinal.lean, pinned 1927e00ddc59. The horizon N
is arbitrary (needed for degree-dependent flag exponent), and only the
existing verified Arcs weight/cardinality record plus explicit actual
segment representatives/cuts are inputs. No alignment of retained
segments is assumed.
-/
module
public import GeneralMultibrot.PrimitiveKahnSourceAlign
public import GeneralMultibrot.PrimitiveQuantitative

@[expose] public section
open Set Finset Filter Topology Function MeasureTheory ENNReal
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveQuantitative
open scoped Classical BigOperators Finset
namespace GeneralMultibrot.PrimitiveRetainedAlignment
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

structure SegmentAlign {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ}
    (B : Arcs p κ w Wout Cerr) (Λ : Type) (N : ℕ) where
  M : Sys p
  K : Kahn M
  rev_ne : ∀ α,B.rev α≠α
  mark : B.Arc→ C(I,M.S)
  mark_arc : ∀ α,M.HArc 0 (mark α)
  mark_src : ∀ α,mark α 0∈M.D (B.asrc α)
  mark_rev : ∀ α,Hom (M.Fl 0) (mark (B.rev α)) (revp (mark α))
  mark_disj : ∃ R : B.Arc→ C(I,M.S),
    (∀ α,Hom (M.Fl 0) (mark α) (R α)∧Function.Injective (R α))∧
    (∀ α,range (R (B.rev α))=range (R α))∧
    ∀ α α',α'≠α→α'≠B.rev α→ Disjoint (range (R α)) (range (R α'))
  arc : Λ→ B.Arc
  tlen : ℕ→Λ→ℕ
  tseg : ℕ→Λ→ℕ→ C(I,M.S)
  tseg_arc : ∀ t≤N,∀ ℓ,∀ n<tlen t ℓ,M.HArc t (tseg t ℓ n)
  cut : ∀ t<N,∀ ℓ,∀ n<tlen t ℓ,∃ L b,
    (∀ a∈L,∃ i<tlen (t+1) ℓ,a=tseg (t+1) ℓ i)∧
      Conc (M.Dl (t+1)\M.Dl t) L b∧Hom (M.Fl t) b (tseg t ℓ n)
  whole : ∀ t≤N,∀ ℓ,∃ b,
    Conc (M.Dl t\M.Dl 0) ((List.range (tlen t ℓ)).map (tseg t ℓ)) b∧Hom (M.Fl 0) b (mark (arc ℓ))

namespace SegmentAlign
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} {B : Arcs p κ w Wout Cerr}
variable {Λ : Type} {N : ℕ} (A : SegmentAlign B Λ N)

/-! ### Unoriented arcs -/

/-- Forget the orientation. -/
def ori : Setoid B.Arc where
  r α β := β = α ∨ β = B.rev α
  iseqv := ⟨fun α => Or.inl rfl, fun {α β} h => by
    rcases h with rfl | rfl
    exacts [Or.inl rfl, Or.inr (B.rev_rev _).symm], fun {α β γ} h h' => by
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (B.rev_rev _)]⟩

/-- The set `𝒮` of unoriented arcs. -/
abbrev Un (B : Arcs p κ w Wout Cerr) := Quotient (ori (B := B))

/-- The unoriented arc of `α`. -/
def un (α : B.Arc) : Un B := Quotient.mk ori α

lemma un_eq {α β : B.Arc} : un α = un β ↔ β = α ∨ β = B.rev α := Quotient.eq (r := ori)

include A in
/-- `𝒮` has at most `3p` elements. -/
lemma card_un : Fintype.card (Un B) ≤ 3 * p := by
  have h1 : Fintype.card B.Arc = ∑ u : Un B, #{α | un α = u} := by
    rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have h2 : ∀ u : Un B, 2 ≤ #{α | un α = u} := by
    intro u
    obtain ⟨α, rfl⟩ := Quotient.exists_rep u
    have : ({α, B.rev α} : Finset B.Arc) ⊆ Finset.univ.filter fun β => un β = un α := by
      intro β hβ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (un_eq.2 ?_).symm⟩
      simpa using hβ
    calc 2 = #({α, B.rev α} : Finset B.Arc) := (Finset.card_pair (A.rev_ne α).symm).symm
      _ ≤ _ := Finset.card_le_card this
  have h3 := Finset.card_nsmul_le_sum Finset.univ (fun u : Un B => #{α | un α = u}) 2 fun u _ => h2 u
  rw [Finset.card_univ, smul_eq_mul] at h3
  have := B.card_arc
  omega

lemma HomU_mark {α β : B.Arc} (h : un α = un β) : HomU (A.M.Fl 0) (A.mark α) (A.mark β) := by
  rcases un_eq.1 h with rfl | rfl
  · exact Or.inl (Hom.refl (A.mark_arc _).1)
  · refine Or.inr ?_
    have := (A.mark_rev α).revp
    rw [revp_revp] at this; exact this.symm

/-! ### Lemmas 4.1 and 4.2 -/

/-- The operator `ℛ` of Section 4 on sets of arcs of `𝒮`. -/
def Rop (E : Set (Un B)) : Set (Un B) :=
  {u | ∃ α, un α = u ∧ A.M.Realized (A.M.Pull fun b => ∃ β, un β ∈ E ∧ b = A.mark β) (A.mark α)}

lemma Rop_mono : Monotone A.Rop := by
  rintro E E' h u ⟨α, hα, L, b, h1, h2⟩
  refine ⟨α, hα, L, b, fun a ha => ?_, h2⟩
  obtain ⟨h3, b', ⟨β, h4, h5⟩, h6⟩ := h1 a ha
  exact ⟨h3, b', ⟨β, h h4, h5⟩, h6⟩

/-- The set `𝒳_t` of the walk of `ℓ`. -/
def Xt (ℓ : Λ) (t : ℕ) : Set (Un B) :=
  {u | ∃ α, un α = u ∧ ∃ n < A.tlen t ℓ, Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)}

/-- **Lemma 4.1**: `𝒳_t ⊆ ℛ(𝒳_{t+1})`. The hypothesis `hS` says that the time-`(t+1)` arcs lie in `𝒮`; it is proved
for retained walks in `proj_mark`. -/
theorem lemma_4_1 {ℓ : Λ} {t : ℕ} (ht : t < N)
    (hS : ∀ n < A.tlen (t + 1) ℓ, ∃ α, Hom (A.M.Fl 0) ((A.M.it (t + 1)).comp (A.tseg (t + 1) ℓ n)) (A.mark α)) :
    A.Xt ℓ t ⊆ A.Rop (A.Xt ℓ (t + 1)) := by
  rintro u ⟨α, hα, n, hn, h⟩
  obtain ⟨L, b, hL, hb, hb'⟩ := A.cut t ht ℓ n hn
  refine ⟨α, hα, L.map (A.M.it t).comp, (A.M.it t).comp b, fun a ha => ?_, hb.map _ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, hi, rfl⟩ := hL x hx
    obtain ⟨β, hβ⟩ := hS i hi
    have h1 := (A.tseg_arc (t + 1) (by omega) ℓ i hi).1
    have h2 : A.M.f.comp ((A.M.it t).comp (A.tseg (t + 1) ℓ i)) = (A.M.it (t + 1)).comp (A.tseg (t + 1) ℓ i) := by
      ext s
      exact (Function.iterate_succ_apply' A.M.f t _).symm
    refine ⟨?_, A.mark β, ⟨β, ⟨β, rfl, i, hi, hβ⟩, rfl⟩, h2 ▸ hβ⟩
    have e : A.M.Fl (t + 1) = A.M.it t ⁻¹' A.M.Fl 1 := by rw [add_comm t 1]; exact A.M.Fl_add t 1
    rw [e] at h1
    exact h1
  · rintro x ⟨h1, h2⟩
    have e1 := A.M.Dl_add t 1
    have e2 := A.M.Dl_add t 0
    rw [add_comm] at e1; rw [zero_add] at e2
    rw [e1] at h1; rw [e2] at h2
    exact ⟨h1, h2⟩
  · have e2 := A.M.Fl_add t 0
    rw [zero_add] at e2; rw [e2] at hb'
    exact hb'.map.trans h

/-- The invariant set `𝒮_{k₀}`. -/
def Inv (k : ℕ) : Set (Un B) := GeneralMultibrot.PrimitiveQuantitative.prune A.Rop univ k

/-- **Lemma 4.2**: some `k₀ ≤ 3p` has `𝒮_{k₀} ⊆ ℛ(𝒮_{k₀})`, and `𝒳_t ⊆ 𝒮_{k₀}` for `t ≤ 5p`. -/
theorem lemma_4_2 : ∃ k ≤ 3 * p, A.Inv k ⊆ A.Rop (A.Inv k) ∧ ∀ ℓ,
    (∀ t ≤ N, ∀ n < A.tlen t ℓ, ∃ α, Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)) →
    ∀ t, t+3*p≤N → A.Xt ℓ t ⊆ A.Inv k := by
  obtain ⟨k, hk, -, h⟩ := GeneralMultibrot.PrimitiveQuantitative.prune_stable A.Rop univ (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hk
  have hk' := hk.trans A.card_un
  refine ⟨k, hk', h, fun ℓ hS t ht => ?_⟩
  exact GeneralMultibrot.PrimitiveQuantitative.subset_prune A.Rop univ A.Rop_mono (X := A.Xt ℓ) (N := N) (fun _ => subset_univ _)
    (fun t ht => A.lemma_4_1 ht (hS (t + 1) ht)) k t (by omega)

/-- **Lemma 4.4** for `𝒮_{k₀}`. -/
theorem inv_aligned {k : ℕ} (h : A.Inv k ⊆ A.Rop (A.Inv k)) {α : B.Arc} (hα : un α ∈ A.Inv k) :
    A.M.Aligned 0 (A.mark α) := by
  let L : List C(I, A.M.S) := ((Finset.univ.filter fun α => un α ∈ A.Inv k).toList).map A.mark
  have hL : ∀ {b}, b ∈ L ↔ ∃ α, un α ∈ A.Inv k ∧ A.mark α = b := by simp [L]
  obtain ⟨R, r1, r2, r3⟩ := A.mark_disj
  have : Nonempty B.Arc := ⟨α⟩
  choose! g _ hg using fun a (ha : a ∈ L) => hL.1 ha
  refine A.K.lemma_4_4 L ?_ (fun a => R (g a)) (fun a ha => ?_) ?_ ?_ _ (hL.2 ⟨α, hα, rfl⟩)
  · intro a ha; obtain ⟨β, -, rfl⟩ := hL.1 ha; exact A.mark_arc β
  · have h1 := r1 (g a)
    rwa [hg a ha] at h1
  · intro a _ b _
    by_cases h1 : g b = g a
    · exact Or.inl (by rw [h1])
    by_cases h2 : g b = B.rev (g a)
    · exact Or.inl (by rw [h2, r2])
    exact Or.inr (r3 _ _ h1 h2)
  · intro b hb
    obtain ⟨β, hβ, rfl⟩ := hL.1 hb
    obtain ⟨γ, h1, h2⟩ := h hβ
    refine ⟨A.mark γ, hL.2 ⟨γ, h1 ▸ hβ, rfl⟩, A.HomU_mark h1.symm, Kahn.realized_congr h2 ?_⟩
    rintro a ⟨h3, b, ⟨δ, h4, rfl⟩, h5⟩
    exact ⟨a, ⟨h3, _, hL.2 ⟨δ, h4, rfl⟩, h5⟩, Hom.refl h3⟩



/-- Local retained alignment at any generation with the 3p pruning
buffer. No assertion about other leaves is needed. -/
theorem retained_aligned_local (ℓ : Λ)
    (hproj : ∀ t≤N,∀ n<A.tlen t ℓ,
      ∃ α,Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)) :
    ∀ t,t+3*p≤N→∀ n<A.tlen t ℓ,A.M.Aligned t (A.tseg t ℓ n) := by
  obtain ⟨k,hk,hInv,hX⟩ := A.lemma_4_2
  intro t ht n hn
  obtain ⟨α,hα⟩ := hproj t (by omega) n hn
  have h1 : un α∈A.Inv k := hX ℓ hproj t ht ⟨α,rfl,n,hn,hα⟩
  obtain ⟨g,hg,hT⟩ := A.inv_aligned hInv h1
  exact A.K.aligned_lift (A.tseg_arc t (by omega) ℓ n hn).1 ⟨g,hα.trans hg,hT⟩

theorem retained_aligned (hproj : ∀ ℓ,∀ t≤N,∀ n<A.tlen t ℓ,
    ∃ α,Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)) :
    ∀ t,t+3*p≤N→∀ ℓ,∀ n<A.tlen t ℓ,A.M.Aligned t (A.tseg t ℓ n) :=
  fun t ht ℓ n hn=>A.retained_aligned_local ℓ (hproj ℓ) t ht n hn

/-- The marked base class of every retained leaf is aligned as well.
The exact whole realization at t=0 has just one piece, since the
new-disk joining region is empty. -/
theorem retained_base_aligned (hN : 3*p≤N) (ℓ : Λ)
    (hproj : ∀ t≤N,∀ n<A.tlen t ℓ,
      ∃ α,Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)) :
    A.M.Aligned 0 (A.mark (A.arc ℓ)) := by
  obtain ⟨b,hC,hH⟩ := A.whole 0 (by omega) ℓ
  generalize he : (List.range (A.tlen 0 ℓ)).map (A.tseg 0 ℓ)=L at hC
  have hb : ∃ n<A.tlen 0 ℓ,b=A.tseg 0 ℓ n := by
    cases hC with
    | single =>
      have hmem : b∈(List.range (A.tlen 0 ℓ)).map (A.tseg 0 ℓ) := by rw [he];simp
      obtain ⟨n,hn,hE⟩ := List.mem_map.1 hmem
      exact ⟨n,List.mem_range.1 hn,hE.symm⟩
    | cons a e b L h1 h2 hE hC => exact False.elim ((hE 0).2 (hE 0).1)
  obtain ⟨n,hn,rfl⟩ := hb
  obtain ⟨g,hg,hT⟩ := A.retained_aligned_local ℓ hproj 0 (by omega) n hn
  exact ⟨g,hH.symm.trans hg,hT⟩

/-- Whole genuine retained segment concatenations induce walks in the
actual aligned disk graph, with no postulated independent adjacency. -/
theorem retained_whole_walk (t : ℕ) (ht : t+3*p≤N) (ℓ : Λ)
    (hproj : ∀ t≤N,∀ n<A.tlen t ℓ,
      ∃ α,Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)) :
    ∃ v : (A.M.H t).Walk (A.M.comp t (A.mark (A.arc ℓ) 0)) (A.M.comp t (A.mark (A.arc ℓ) 1)),
      ∀ e∈v.edges,∃ n<A.tlen t ℓ,e=s(A.M.comp t (A.tseg t ℓ n 0),A.M.comp t (A.tseg t ℓ n 1)) := by
  obtain ⟨b,hC,hH⟩ := A.whole t (by omega) ℓ
  obtain ⟨_,v,hV⟩ := A.K.exists_walk (l:=t) sdiff_subset hC (fun a ha=>by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.1 ha
    exact ⟨A.tseg_arc t (by omega) ℓ n (List.mem_range.1 hn),A.retained_aligned_local ℓ hproj t ht n (List.mem_range.1 hn)⟩)
  obtain ⟨h0,h1⟩ := A.M.comp_hom (l:=t) hH.symm (A.mark_arc _).2.1 (A.mark_arc _).2.2.1
  refine ⟨v.copy h0.symm h1.symm,fun e he=>?_⟩
  rw [SimpleGraph.Walk.edges_copy] at he
  obtain ⟨a,ha,rfl⟩ := hV e he
  obtain ⟨n,hn,rfl⟩ := List.mem_map.1 ha
  exact ⟨n,List.mem_range.1 hn,rfl⟩

end SegmentAlign
end
end GeneralMultibrot.PrimitiveRetainedAlignment
