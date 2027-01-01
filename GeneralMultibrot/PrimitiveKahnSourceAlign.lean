/-
SPDX-License-Identifier: Apache-2.0
Degree-independent source proof copied from Kurik AmpFinal.lean
(pinned 1927e00ddc59), no quadratic dynamics imported. Original author
attribution and license in project PROVENANCE.md. This module proves the
generic proper-arc concatenation and orbit alignment argument, to be
instantiated with the actual arbitrary-degree center sphere.
-/
module
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import GeneralMultibrot.PrimitiveFiniteBlocks

@[expose] public section
open Set Filter Topology Metric Function unitInterval
open scoped Classical Finset
namespace GeneralMultibrot.PrimitiveKahnSource
noncomputable section
set_option maxHeartbeats 5000000
/-! ## The superstable model (Sections 2.4 to 2.6) -/

/-- The topological data of the superstable model: `S` is the sphere, `f` the polynomial `P`, `D j` the closed
immediate basins, `Out = {∞}`, `T` the Hubbard tree. The fields are obvious for these. -/
structure Sys (p : ℕ) [NeZero p] where
  /-- the sphere -/
  S : Type
  /-- its topology -/
  [top : TopologicalSpace S]
  /-- the map `P` -/
  f : C(S, S)
  /-- the closed immediate basins `D_0, …, D_{p-1}` -/
  D : ZMod p → Set S
  /-- the outer end -/
  Out : Set S
  /-- the Hubbard tree -/
  T : Set S
  /-- the `D_j` are closed. `ACCEPTED` [Kah06, 4.1] -/
  D_closed : ∀ j, IsClosed (D j)
  /-- the `D_j` are pairwise disjoint. `ACCEPTED` [Kah06, 4.1] -/
  D_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j)
  /-- `∞` is closed -/
  Out_closed : IsClosed Out
  /-- the basins are bounded -/
  D_Out : ∀ j, Disjoint (D j) Out
  /-- `P(D_j) ⊆ D_{j+1}` -/
  f_D : ∀ j, MapsTo f (D j) (D (j + 1))
  /-- `P⁻¹(∞) = ∞` -/
  f_Out : f ⁻¹' Out = Out
  /-- the components of `P⁻¹(D)` other than the `D_j` have a closed union: there are finitely many components -/
  iso : IsClosed ((f ⁻¹' ⋃ j, D j) \ ⋃ j, D j)

attribute [instance] Sys.top

namespace Sys
variable {p : ℕ} [NeZero p] (M : Sys p)

/-- `P^l`. -/
def it (l : ℕ) : C(M.S, M.S) := ⟨M.f^[l], M.f.continuous.iterate l⟩

/-- `D^l = P^{-l}(D)`. -/
def Dl (l : ℕ) : Set M.S := M.f^[l] ⁻¹' ⋃ j, M.D j

/-- The holes of `ℂ \ P^{-l}(D)`, the outer one included. -/
def Fl (l : ℕ) : Set M.S := M.Dl l ∪ M.Out

lemma mem_D0 {x : M.S} : x ∈ M.Dl 0 ↔ ∃ j, x ∈ M.D j := by simp [Dl]

lemma f_Dl0 {x : M.S} (h : x ∈ M.Dl 0) : M.f x ∈ M.Dl 0 := by
  obtain ⟨j, h⟩ := M.mem_D0.1 h; exact M.mem_D0.2 ⟨_, M.f_D j h⟩

lemma Dl_add (t l : ℕ) : M.Dl (l + t) = M.it t ⁻¹' M.Dl l := by
  ext x; simp only [Dl, it, mem_preimage, ContinuousMap.coe_mk, Function.iterate_add_apply]

lemma Dl_mono_add (l : ℕ) : ∀ t, M.Dl l ⊆ M.Dl (l + t)
  | 0 => subset_rfl
  | t + 1 => (Dl_mono_add l t).trans fun x hx => by
      change M.f^[l + t + 1] x ∈ ⋃ j, M.D j
      rw [Function.iterate_succ_apply']; exact M.f_Dl0 hx

lemma Dl_mono {l l' : ℕ} (h : l ≤ l') : M.Dl l ⊆ M.Dl l' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h; exact M.Dl_mono_add l t

lemma it_Out (t : ℕ) : M.it t ⁻¹' M.Out = M.Out := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : M.it (t + 1) ⁻¹' M.Out = M.f ⁻¹' (M.it t ⁻¹' M.Out) := by
      ext x; simp only [it, mem_preimage, ContinuousMap.coe_mk, Function.iterate_succ_apply]
    rw [this, ih, M.f_Out]

lemma Fl_add (t l : ℕ) : M.Fl (l + t) = M.it t ⁻¹' M.Fl l := by
  rw [Fl, Fl, preimage_union, M.it_Out, M.Dl_add]

lemma Fl_succ (l : ℕ) : M.Fl (l + 1) = M.f ⁻¹' M.Fl l := M.Fl_add 1 l

lemma D0_closed : IsClosed (M.Dl 0) := isClosed_iUnion_of_finite M.D_closed
lemma F0_closed : IsClosed (M.Fl 0) := M.D0_closed.union M.Out_closed

lemma D0_Out : Disjoint (M.Dl 0) M.Out := Set.disjoint_left.2 fun x h h' => by
  obtain ⟨j, h⟩ := M.mem_D0.1 h; exact Set.disjoint_left.1 (M.D_Out j) h h'

lemma Dl_Out (l : ℕ) : Disjoint (M.Dl l) M.Out := by
  have h1 := M.Dl_add l 0
  have h2 := M.it_Out l
  rw [zero_add] at h1
  have h3 : Disjoint (M.it l ⁻¹' M.Dl 0) (M.it l ⁻¹' M.Out) := M.D0_Out.preimage _
  rwa [← h1, h2] at h3

/-- The components of `P⁻¹(D)` other than the `D_j`, inside which arcs may be joined. -/
def J1 : Set M.S := M.Dl 1 \ M.Dl 0

lemma J1_closed : IsClosed M.J1 := M.iso
lemma J1_F0 : Disjoint M.J1 (M.Fl 0) := by
  rw [Fl, disjoint_union_right]
  exact ⟨disjoint_sdiff_left, (M.Dl_Out 1).mono_left sdiff_subset⟩
lemma F1_eq : M.Fl 1 = M.J1 ∪ M.Fl 0 := by
  rw [Fl, Fl, J1, ← union_assoc, sdiff_union_self, union_eq_self_of_subset_right (M.Dl_mono zero_le_one)]

/-- Horizontal arc of `ℂ \ P^{-l}(D)`: a non-trivial class with an embedded representative. -/
def HArc (l : ℕ) (a : C(I, M.S)) : Prop :=
  Proper (M.Fl l) a ∧ a 0 ∈ M.Dl l ∧ a 1 ∈ M.Dl l ∧ ¬ Trivial (M.Fl l) a ∧
    ∃ a', Hom (M.Fl l) a a' ∧ Function.Injective a'

/-- Vertical arc of `ℂ \ P^{-l}(D)` that lands on `D`. -/
def VArc (l : ℕ) (c : C(I, M.S)) : Prop :=
  Proper (M.Fl l) c ∧ c 0 ∈ M.Dl 0 ∧ c 1 ∈ M.Out ∧ ∃ c', Hom (M.Fl l) c c' ∧ Function.Injective c'

/-- Aligned with `T^l = P^{-l}(T)`: the class has a representative that runs in `T^l` (so in one component of
`T^l \ D^l`, being connected and disjoint from `D^l` between its ends). -/
def Aligned (l : ℕ) (a : C(I, M.S)) : Prop :=
  ∃ a', Hom (M.Fl l) a a' ∧ ∀ t, t ≠ 0 → t ≠ 1 → a' t ∈ M.it l ⁻¹' M.T

/-- The disk of level `l` that contains `x`. -/
def comp (l : ℕ) (x : M.S) : Set M.S := connectedComponentIn (M.Dl l) x

/-- The graph `ℋ_l` of the arcs aligned with `T^l`; its vertices are the disks of level `l` (all other sets are
isolated vertices). -/
def H (l : ℕ) : SimpleGraph (Set M.S) where
  Adj u v := u ≠ v ∧ ∃ a, M.HArc l a ∧ M.Aligned l a ∧ s(u, v) = s(M.comp l (a 0), M.comp l (a 1))
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `b` is realized from the set `E` of arcs of `ℂ \ P⁻¹(D)` (end of Section 2.4): it is represented by a
concatenation, not necessarily embedded, of representatives, joined inside components of `P⁻¹(D) \ D`. -/
def Realized (E : C(I, M.S) → Prop) (b : C(I, M.S)) : Prop :=
  ∃ L b', (∀ a ∈ L, E a) ∧ Conc M.J1 L b' ∧ Hom (M.Fl 0) b' b

/-- Iterated lifts of a vertical arc. A lift is a vertical arc of `ℂ \ P⁻¹(D)` landing on `D`; it is then read in
`ℂ \ D`, the other components of `P⁻¹(D)` being filled. -/
inductive Iter (γ₀ : C(I, M.S)) : C(I, M.S) → Prop
  | base (γ : C(I, M.S)) (h : Hom (M.Fl 0) γ γ₀) : Iter γ₀ γ
  | step (γ γ' : C(I, M.S)) (h : Iter γ₀ γ) (h1 : M.VArc 1 γ') (h2 : Hom (M.Fl 0) (M.f.comp γ') γ) : Iter γ₀ γ'
  | hom (γ γ' : C(I, M.S)) (h : Iter γ₀ γ) (h1 : Hom (M.Fl 0) γ' γ) : Iter γ₀ γ'

end Sys

/-- What is used about the model beyond its definition. Every field is `ACCEPTED`: textbook topology of surfaces and
coverings, or a statement of [Kah06] about the superstable polynomial itself, for which the paper changes nothing. -/
structure Kahn {p : ℕ} [NeZero p] (M : Sys p) where
  /-- homotopy lifting for the covering `P : ℂ \ P^{-l-1}(D) → ℂ \ P^{-l}(D)`; at the ends it extends to the circles
  `∂P^{-l-1}(D)` and to `∞`. `ACCEPTED` (textbook) -/
  lift_hom : ∀ l a a₀, Proper (M.Fl (l + 1)) a → Hom (M.Fl l) (M.f.comp a) a₀ →
    ∃ a', Hom (M.Fl (l + 1)) a a' ∧ M.f.comp a' = a₀
  /-- finitely many embedded arcs between the disks, any two disjoint or with the same range, leave room for a vertical arc: the unbounded component of the complement meets `D`.
  PROVED for the model (`PlaneArcs.outerArc`); first step of the proof of [Kah06, Lemma 5.4] -/
  outer : ∀ L : List C(I, M.S), (∀ a ∈ L, Proper (M.Fl 0) a ∧ a 0 ∈ M.Dl 0 ∧ a 1 ∈ M.Dl 0 ∧ Function.Injective a) →
    (∀ a ∈ L, ∀ b ∈ L, range a = range b ∨ Disjoint (range a) (range b)) → ∃ γ, M.VArc 0 γ ∧ ∀ a ∈ L, Disjoint (range a) (range γ)
  /-- the iterated lifts of any vertical arc include every vertical arc that does not meet `T`. `ACCEPTED`
  [Kah06, Lemma 4.11] -/
  vert : ∀ γ₀ γ, M.VArc 0 γ₀ → M.VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.T) → M.Iter γ₀ γ
  /-- a horizontal arc that meets no vertical arc of the complement of `T` is aligned. `ACCEPTED` (last step of the
  proof of [Kah06, Lemma 5.4]) -/
  last : ∀ b, M.HArc 0 b → (∀ γ, M.VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.T) → Dj (M.Fl 0) b γ) → M.Aligned 0 b
  /-- a component of `T^l \ D^l` meets each disk in at most one point, so aligned arcs join distinct disks.
  `ACCEPTED` [Kah06, 4.2, 4.3] -/
  ends_ne : ∀ l a, M.HArc l a → M.Aligned l a → M.comp l (a 0) ≠ M.comp l (a 1)
  /-- `ℋ_l` is a tree of complete graphs. `ACCEPTED` [Kah06, 4.3, 4.7] -/
  blocks : ∀ l, GeneralMultibrot.PrimitiveFiniteRegulatedHull.Blocks.{0,0} (M.H l)
  /-- `P^l` is injective on each flag of `ℋ_l`, whose elements are arcs. `ACCEPTED` [Kah06, 4.7] -/
  flag_inj : ∀ l (Q : (blocks l).B) a a', M.HArc l a → M.Aligned l a → M.HArc l a' → M.Aligned l a' →
    M.comp l (a 0) = M.comp l (a' 0) → M.comp l (a 0) ∈ (blocks l).verts Q → M.comp l (a 1) ∈ (blocks l).verts Q →
    M.comp l (a' 1) ∈ (blocks l).verts Q → Hom (M.Fl 0) ((M.it l).comp a) ((M.it l).comp a') → Hom (M.Fl l) a a'
  /-- (2.2): the ends of an arc of `ℋ` have distance at least `2^l` in `ℋ_{pl}`. `ACCEPTED` [Kah06, Cor. 4.10] -/
  dist : ∀ l, 1 ≤ l → ∀ a, M.HArc 0 a → M.Aligned 0 a →
    2 ^ l ≤ (M.H (p * l)).dist (M.comp (p * l) (a 0)) (M.comp (p * l) (a 1))

namespace Kahn
variable {p : ℕ} [NeZero p] {M : Sys p} (K : Kahn M)
include K

/-- Homotopy lifting for `P^l`. -/
lemma lift_it : ∀ l a a₀, Proper (M.Fl l) a → Hom (M.Fl 0) ((M.it l).comp a) a₀ →
    ∃ a', Hom (M.Fl l) a a' ∧ (M.it l).comp a' = a₀
  | 0, a, a₀, _, h => ⟨a₀, h, rfl⟩
  | l + 1, a, a₀, ha, h => by
    have h1 : Proper (M.Fl l) (M.f.comp a) := by rw [M.Fl_succ] at ha; exact ha
    obtain ⟨c, hc, hc'⟩ := lift_it l (M.f.comp a) a₀ h1 h
    obtain ⟨a', h2, h3⟩ := K.lift_hom l a c ha hc
    exact ⟨a', h2, by rw [← hc', ← h3]; rfl⟩

omit K in
/-- **Lemma 4.3.** If `b` is realized from a set `E` of arcs, and the representative `c₁` of the vertical arc `c`, landing on `D`, is disjoint from a representative of each arc of `E`, then `c₁`
is disjoint from a representative of `b`. The paper has "the class of `c` is disjoint from each class of `E`" instead, and finds `c₁` by minimal position; in Lemma 4.4 the induction provides `c₁`. -/
theorem lemma_4_3 {E : C(I, M.S) → Prop} {b c c₁ : C(I, M.S)} (hb : M.Realized E b) (hc : M.VArc 1 c) (h2 : Hom (M.Fl 1) c c₁)
    (h : ∀ a, E a → ∃ a₁, Hom (M.Fl 1) a a₁ ∧ Disjoint (range a₁) (range c₁)) : Hom (M.Fl 0) c c₁ ∧ ∃ b₁, Hom (M.Fl 0) b b₁ ∧ Disjoint (range b₁) (range c₁) := by
  obtain ⟨L, b', hL, hL', hb'⟩ := hb
  choose! g hg1 hg2 using h
  have h1 : List.Forall₂ (Hom (M.Fl 1)) L (L.map g) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun a ha => hg1 a (hL a ha)
  have h3 : ∀ a ∈ L.map g, Disjoint (range a) (range c₁) := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hg2 a (hL a ha)
  obtain ⟨b₁, h4, h5⟩ := Conc.congr M.J1_closed M.F0_closed M.J1_F0 M.F1_eq h1 hL' hb'.left
  have h2' := h2
  rw [M.F1_eq] at h2'
  obtain ⟨e0, e1, e2⟩ := h2'.stay M.J1_closed M.F0_closed M.J1_F0
  have hc0 : c 0 ∈ M.Fl 0 := Or.inl hc.2.1
  have hc1 : c 1 ∈ M.Fl 0 := Or.inr hc.2.2.1
  refine ⟨e2 hc0 hc1, b₁, hb'.symm.trans h5, h4.range_disj ?_ h3⟩
  rw [Set.disjoint_left]
  rintro _ hx ⟨t, rfl⟩
  by_cases ht0 : t = 0
  · subst ht0; exact Set.disjoint_left.1 M.J1_F0 hx (e0 hc0)
  by_cases ht1 : t = 1
  · subst ht1; exact Set.disjoint_left.1 M.J1_F0 hx (e1 hc1)
  exact h2.right.2.2 t ht0 ht1 (Or.inl hx.1)

/-- The arcs of `ℂ \ P⁻¹(D)` that are lifts of arcs of `L`: `P^* L`. -/
def _root_.GeneralMultibrot.PrimitiveKahnSource.Sys.Pull (M : Sys p) (L : C(I, M.S) → Prop) (a : C(I, M.S)) : Prop :=
  Proper (M.Fl 1) a ∧ ∃ b, L b ∧ Hom (M.Fl 0) (M.f.comp a) b

omit K in
/-- The pieces of a realization may be replaced by homotopic ones. -/
lemma realized_congr {E E' : C(I, M.S) → Prop} {b : C(I, M.S)} (h : M.Realized E b)
    (hE : ∀ a, E a → ∃ a', E' a' ∧ Hom (M.Fl 1) a a') : M.Realized E' b := by
  obtain ⟨L, b', hL, h1, h2⟩ := h
  choose! g hg1 hg2 using hE
  have hF : List.Forall₂ (Hom (M.Fl 1)) L (L.map g) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun a ha => hg2 a (hL a ha)
  obtain ⟨b₁, h4, h5⟩ := Conc.congr M.J1_closed M.F0_closed M.J1_F0 M.F1_eq hF h1 h2.left
  refine ⟨_, b₁, fun a ha => ?_, h4, h5.symm.trans h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact hg1 x (hL x hx)

/-- **Lemma 4.4**, for any finite set `L` of horizontal arcs that are realized by embedded arcs `R a`, any two of them disjoint or with the same range, and each of which, in one of its orientations, is
realized from `P^* L`: all of them are aligned with `T`. The induction hypothesis is stronger than in the paper: ONE representative of the vertical arc is disjoint from a representative of each arc of
`L`. It passes to lifts, so minimal position is not needed. -/
theorem lemma_4_4 (L : List C(I, M.S)) (hL : ∀ a ∈ L, M.HArc 0 a) (R : C(I, M.S) → C(I, M.S)) (hR : ∀ a ∈ L, Hom (M.Fl 0) a (R a) ∧ Function.Injective (R a))
    (hd : ∀ a ∈ L, ∀ b ∈ L, range (R a) = range (R b) ∨ Disjoint (range (R a)) (range (R b)))
    (hinv : ∀ b ∈ L, ∃ b' ∈ L, HomU (M.Fl 0) b b' ∧ M.Realized (M.Pull (· ∈ L)) b') :
    ∀ b ∈ L, M.Aligned 0 b := by
  have hq : ∀ {P : C(I, M.S) → Prop}, (∀ a ∈ L, P (R a)) → ∀ x ∈ L.map R, P x := fun h x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha
  obtain ⟨γ₀, hγ₀, h₀⟩ := K.outer (L.map R) (hq fun a ha => by
    obtain ⟨-, h0, h1, -⟩ := hL a ha
    have h2 := (hR a ha).1
    have h3 := M.F0_closed
    have h4 : Hom (M.Out ∪ M.Dl 0) a (R a) := by rw [union_comm]; exact h2
    obtain ⟨e0, e1, -⟩ := h4.stay M.Out_closed M.D0_closed M.D0_Out.symm
    exact ⟨h2.right, e0 h0, e1 h1, (hR a ha).2⟩) (hq fun a ha => hq fun b hb => hd a ha b hb)
  have key : ∀ γ, M.Iter γ₀ γ → ∃ c, Hom (M.Fl 0) γ c ∧ ∀ b ∈ L, ∃ b₁, Hom (M.Fl 0) b b₁ ∧ Disjoint (range b₁) (range c) := by
    intro γ h
    induction h with
    | base γ h => exact ⟨γ₀, h, fun b hb => ⟨R b, (hR b hb).1, h₀ _ (List.mem_map_of_mem hb)⟩⟩
    | hom γ γ' _ h1 ih => obtain ⟨c, h2, h3⟩ := ih; exact ⟨c, h1.trans h2, h3⟩
    | step γ γ' _ h1 h2 ih =>
      obtain ⟨c, h3, h4⟩ := ih
      obtain ⟨c', h5, h6⟩ := K.lift_hom 0 γ' c h1.1 (h2.trans h3)
      -- the lifts of the arcs of `L` avoid the lift `c'`
      have h7 : ∀ a, M.Pull (· ∈ L) a → ∃ a₁, Hom (M.Fl 1) a a₁ ∧ Disjoint (range a₁) (range c') := by
        rintro a ⟨ha, x, hx, hax⟩
        obtain ⟨x₁, h8, h9⟩ := h4 x hx
        obtain ⟨a', e1, e2⟩ := K.lift_hom 0 a x₁ ha (hax.trans h8)
        refine ⟨a', e1, Set.disjoint_left.2 ?_⟩
        rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
        exact Set.disjoint_left.1 h9 ⟨t, rfl⟩ ⟨s, by rw [← e2, ← h6]; exact congrArg M.f hs⟩
      have h8 : ∀ b ∈ L, Hom (M.Fl 0) γ' c' ∧ ∃ b₁, Hom (M.Fl 0) b b₁ ∧ Disjoint (range b₁) (range c') := fun b hb => by
        obtain ⟨b', -, hbb, hr⟩ := hinv b hb
        obtain ⟨e0, b₁, e1, e2⟩ := lemma_4_3 hr h1 h5 h7
        rcases hbb with hbb | hbb
        · exact ⟨e0, b₁, hbb.trans e1, e2⟩
        · exact ⟨e0, revp b₁, hbb.trans e1.revp, by rwa [range_revp]⟩
      refine ⟨c', ?_, fun b hb => (h8 b hb).2⟩
      have h9 := h5
      rw [M.F1_eq] at h9
      exact (h9.stay M.J1_closed M.F0_closed M.J1_F0).2.2 (Or.inl h1.2.1) (Or.inr h1.2.2.1)
  refine fun b hb => K.last b (hL b hb) fun γ hγ hT => ?_
  obtain ⟨c, h1, h2⟩ := key γ (K.vert γ₀ γ hγ₀ hγ hT)
  obtain ⟨b₁, h3, h4⟩ := h2 b hb
  exact ⟨b₁, c, h3, h1, h4⟩

end Kahn

namespace Sys
variable {p : ℕ} [NeZero p] (M : Sys p)

lemma comp_eq_of_conn {l : ℕ} {s : Set M.S} (hs : IsPreconnected s) (h : s ⊆ M.Dl l) {x y : M.S} (hx : x ∈ s)
    (hy : y ∈ s) : M.comp l x = M.comp l y :=
  connectedComponentIn_eq (hs.subset_connectedComponentIn hx h hy)

lemma mem_comp {l : ℕ} {x : M.S} (h : x ∈ M.Dl l) : x ∈ M.comp l x := mem_connectedComponentIn h

/-- Homotopic arcs of `ℂ \ D` have their ends in the same disks. -/
lemma comp_hom {l : ℕ} {a b : C(I, M.S)} (h : Hom (M.Fl 0) a b) (h0 : a 0 ∈ M.Dl 0) (h1 : a 1 ∈ M.Dl 0) :
    M.comp l (a 0) = M.comp l (b 0) ∧ M.comp l (a 1) = M.comp l (b 1) := by
  obtain ⟨H, e0, e1, e2⟩ := hom_iff.1 h
  have key : ∀ g : C(I, M.S), (∀ s, g s ∈ M.Fl 0) → g 0 ∈ M.Dl 0 → M.comp l (g 0) = M.comp l (g 1) := by
    intro g hg h0
    refine M.comp_eq_of_conn (range_pre g) ?_ ⟨0, rfl⟩ ⟨1, rfl⟩
    exact (stay M.D0_closed M.Out_closed M.D0_Out (range_pre g) (by rintro _ ⟨t, rfl⟩; exact hg t)
      ⟨g 0, ⟨0, rfl⟩, h0⟩).trans (M.Dl_mono (Nat.zero_le l))
  have k0 := key ⟨fun s => H (s, 0), by fun_prop⟩ (fun s => (e2 s).1) (by change H (0, 0) ∈ _; rwa [e0])
  have k1 := key ⟨fun s => H (s, 1), by fun_prop⟩ (fun s => (e2 s).2.1) (by change H (0, 1) ∈ _; rwa [e0])
  change M.comp l (H (0, 0)) = M.comp l (H (1, 0)) at k0
  change M.comp l (H (0, 1)) = M.comp l (H (1, 1)) at k1
  rw [e0, e1] at k0 k1
  exact ⟨k0, k1⟩

/-- A preconnected subset of `D` lies in one `D_j`. -/
lemma conn_D {s : Set M.S} (hs : IsPreconnected s) (h : s ⊆ M.Dl 0) {x : M.S} {j : ZMod p} (hx : x ∈ s)
    (hj : x ∈ M.D j) : s ⊆ M.D j := by
  refine stay (M.D_closed j) (B := ⋃ i ∈ {i | i ≠ j}, M.D i)
    ((Set.toFinite _).isClosed_biUnion fun i _ => M.D_closed i) ?_ hs (fun y hy => ?_) ⟨x, hx, hj⟩
  · rw [Set.disjoint_left]; intro y hy hy'
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hy'
    exact Set.disjoint_left.1 (M.D_disj i j hi) h hy
  · obtain ⟨i, hi⟩ := M.mem_D0.1 (h hy)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩)

lemma D_index {i j : ZMod p} {x : M.S} (hi : x ∈ M.D i) (hj : x ∈ M.D j) : i = j := by
  by_contra h; exact Set.disjoint_left.1 (M.D_disj i j h) hi hj

/-- The start of a homotopic arc of `ℂ \ D` is in the same `D_j`. -/
lemma hom_D {a b : C(I, M.S)} (h : Hom (M.Fl 0) a b) {j : ZMod p} (hj : a 0 ∈ M.D j) : b 0 ∈ M.D j := by
  obtain ⟨H, e0, e1, e2⟩ := hom_iff.1 h
  let g : C(I, M.S) := ⟨fun s => H (s, 0), by fun_prop⟩
  have h0 : g 0 = a 0 := e0 0
  have h1 : g 1 = b 0 := e1 0
  have h2 : range g ⊆ M.Dl 0 := stay M.D0_closed M.Out_closed M.D0_Out (range_pre g)
    (by rintro _ ⟨t, rfl⟩; exact (e2 t).1) ⟨g 0, ⟨0, rfl⟩, h0 ▸ M.mem_D0.2 ⟨j, hj⟩⟩
  rw [← h1]; exact M.conn_D (range_pre g) h2 ⟨0, rfl⟩ (h0 ▸ hj) ⟨1, rfl⟩

variable {M} in
lemma HArc.revp {l : ℕ} {a : C(I, M.S)} (h : M.HArc l a) : M.HArc l (revp a) := by
  obtain ⟨h1, h2, h3, h4, a', h5, h6⟩ := h
  refine ⟨h1.revp, by simpa using h3, by simpa using h2, ?_, GeneralMultibrot.PrimitiveKahnSource.revp a', h5.revp, fun x y hxy => ?_⟩
  · rintro ⟨H, e0, e1, e2⟩
    refine h4 ⟨H.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩, fun t => ?_, fun s hs => (e1 s hs).revp, fun t => e2 _⟩
    exact (e0 _).trans (by simp)
  · exact symm_bijective.injective (h6 hxy)

variable {M} in
lemma Aligned.revp {l : ℕ} {a : C(I, M.S)} (h : M.Aligned l a) : M.Aligned l (revp a) := by
  obtain ⟨a', h1, h2⟩ := h
  refine ⟨GeneralMultibrot.PrimitiveKahnSource.revp a', h1.revp, fun t h0 h1 => h2 _ ?_ ?_⟩
  · intro h; exact h1 (by simpa using congrArg σ h)
  · intro h; exact h0 (by simpa using congrArg σ h)

end Sys

/-- A lift of an arc aligned with `T` is aligned with `T^l`. -/
lemma Kahn.aligned_lift {p : ℕ} [NeZero p] {M : Sys p} (K : Kahn M) {l : ℕ} {a : C(I, M.S)}
    (ha : Proper (M.Fl l) a) (h : M.Aligned 0 ((M.it l).comp a)) : M.Aligned l a := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨a', h3, h4⟩ := K.lift_it l a b ha h1
  exact ⟨a', h3, fun t h0 h1 => by have := h2 t h0 h1; rw [← h4] at this; exact this⟩

/-- A concatenation of aligned arcs of level `l`, joined inside disks of level `l`, is a walk in `ℋ_l`. -/
lemma Kahn.exists_walk {p : ℕ} [NeZero p] {M : Sys p} (K : Kahn M) {l : ℕ} {J : Set M.S} (hJ : J ⊆ M.Dl l)
    {L : List C(I, M.S)} {b : C(I, M.S)} (h : Conc J L b) :
    (∀ a ∈ L, M.HArc l a ∧ M.Aligned l a) → b 0 ∈ M.Dl l ∧ ∃ w : (M.H l).Walk (M.comp l (b 0)) (M.comp l (b 1)),
      ∀ e ∈ w.edges, ∃ a ∈ L, e = s(M.comp l (a 0), M.comp l (a 1)) := by
  have hadj : ∀ a, M.HArc l a ∧ M.Aligned l a → (M.H l).Adj (M.comp l (a 0)) (M.comp l (a 1)) := fun a h =>
    ⟨K.ends_ne l a h.1 h.2, a, h.1, h.2, rfl⟩
  induction h with
  | single a =>
    intro h
    have ha := h a (by simp)
    exact ⟨ha.1.2.1, (hadj a ha).toWalk, fun e he => ⟨a, by simp, by simpa using he⟩⟩
  | cons a e b L h1 h2 he hb ih =>
    intro h
    have ha := h a (by simp)
    obtain ⟨h0, w, hw⟩ := ih fun x hx => h x (by simp [hx])
    have hc : M.comp l (a 1) = M.comp l (b 0) := by
      rw [h1, ← h2]
      exact M.comp_eq_of_conn (range_pre e) (by rintro _ ⟨t, rfl⟩; exact hJ (he t)) ⟨0, rfl⟩ ⟨1, rfl⟩
    rw [glue_zero, glue_one]
    refine ⟨ha.1.2.1, .cons (hc ▸ hadj a ha) w, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a, by simp, by rw [hc]⟩
    · obtain ⟨y, hy, h⟩ := hw x hx
      exact ⟨y, by simp [hy], h⟩


end
end GeneralMultibrot.PrimitiveKahnSource
