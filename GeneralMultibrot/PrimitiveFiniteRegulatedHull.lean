/-
SPDX-License-Identifier: Apache-2.0
Generic finite regulated hull and disk-connector geometry adapted from
Kaarel Kurik, mandelbrot-mlc, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/KahnTreeBase.lean,
sections 1–2, excluding metric measure constructions and quadratic
dynamics. All input geometry is the already checked regulated model.
-/
module
public import GeneralMultibrot.PrimitiveRegulatedTopology

@[expose] public section
set_option autoImplicit true
set_option maxHeartbeats 5000000

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PrimitiveRegulatedCore
namespace GeneralMultibrot.PrimitiveFiniteRegulatedHull
noncomputable section
variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {Y : Set ℂ} {o x y z u v w : ℂ}

/-! ## 1. The hull of a finite set -/

/-- the union of the regulated arcs from `o` to the points of `Y` -/
def hull (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y : Set ℂ) : Set ℂ := ⋃ y ∈ Y, seg K φ o y

lemma in_comp {S F : Set ℂ} (hS : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) (h : ∀ s ∈ S, s ∈ F) : y ∈ connectedComponentIn F x := hS.subset_connectedComponentIn hx h hy

lemma mem_hull : u ∈ hull K φ o Y ↔ ∃ y ∈ Y, u ∈ seg K φ o y := by simp [hull]

/-- the standing assumptions: a finite set `Y` in a full locally connected continuum -/
structure Fin' (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y : Set ℂ) : Prop where
  H : Cont K φ
  hJ : JordanFact
  hAF : ArcFact
  ho : o ∈ K
  oY : o ∈ Y
  hY : Y ⊆ K
  fin : Y.Finite

namespace Fin'
variable (A : Fin' K φ o Y)
include A

local notation "⟦" x ", " z "⟧" => seg K φ x z
local notation "Q" => hull K φ o Y

lemma sub : Q ⊆ K := fun u hu => by
  obtain ⟨y, hy, h⟩ := mem_hull.1 hu
  exact (A.H.seg_spec A.hAF A.ho (A.hY hy)).2.1 h

lemma left (hx : x ∈ K) (hy : y ∈ K) : x ∈ ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.left_mem
lemma right (hx : x ∈ K) (hy : y ∈ K) : y ∈ ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.right_mem
lemma segK (hx : x ∈ K) (hy : y ∈ K) : ⟦x, y⟧ ⊆ K := (A.H.seg_spec A.hAF hx hy).2.1
lemma symm (hx : x ∈ K) (hy : y ∈ K) : ⟦y, x⟧ = ⟦x, y⟧ := A.H.seg_symm A.hJ A.hAF hx hy
lemma cpt (hx : x ∈ K) (hy : y ∈ K) : IsCompact ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.isCompact
lemma pre (hx : x ∈ K) (hy : y ∈ K) : IsPreconnected ⟦x, y⟧ := (A.H.seg_spec A.hAF hx hy).1.isPreconnected
lemma self (hx : x ∈ K) : ⟦x, x⟧ = {x} := A.H.seg_self A.hAF hx

lemma Y_sub : Y ⊆ Q := fun y hy => mem_hull.2 ⟨y, hy, A.right A.ho (A.hY hy)⟩
lemma o_mem : o ∈ Q := A.Y_sub A.oY

lemma compact : IsCompact Q := A.fin.isCompact_biUnion fun _ hy => A.cpt A.ho (A.hY hy)

/-- the hull is convex -/
lemma seg_sub (hu : u ∈ Q) (hv : v ∈ Q) : ⟦u, v⟧ ⊆ Q := by
  obtain ⟨y, hy, h⟩ := mem_hull.1 hu
  obtain ⟨y', hy', h'⟩ := mem_hull.1 hv
  have h1 := A.H.seg_sub A.hJ A.hAF A.ho (A.hY hy) h (A.left A.ho (A.hY hy))
  have h2 := A.H.seg_sub A.hJ A.hAF A.ho (A.hY hy') (A.left A.ho (A.hY hy')) h'
  intro w hw
  rcases A.H.seg_triangle A.hJ A.hAF (A.sub hu) A.ho (A.sub hv) hw with h3 | h3
  · exact mem_hull.2 ⟨y, hy, h1 h3⟩
  · exact mem_hull.2 ⟨y', hy', h2 h3⟩

lemma conn : IsPreconnected Q := by
  refine isPreconnected_of_forall o fun u hu => ⟨⟦o, u⟧, A.seg_sub A.o_mem hu, A.left A.ho (A.sub hu), A.right A.ho (A.sub hu), A.pre A.ho (A.sub hu)⟩

/-- `[u', u]` is small for `u'` in the hull near `u` -/
lemma near (_hu : u ∈ Q) {O : Set ℂ} (hO : O ∈ 𝓝 u) : ∀ᶠ u' in 𝓝[Q] u, ⟦u', u⟧ ⊆ O := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 hO
  rw [hull, nhdsWithin_biUnion A.fin, eventually_iSup]
  intro y
  rw [eventually_iSup]
  intro hy
  by_cases h : u ∈ ⟦o, y⟧
  · obtain ⟨η, hη, h1⟩ := A.H.seg_small A.hJ A.hAF A.ho (A.hY hy) h hδ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hη)] with u' h2 h3
    exact (h1 u' h2 h3).trans hδ'
  · have : 𝓝[⟦o, y⟧] u = ⊥ := by
      rw [← notMem_closure_iff_nhdsWithin_eq_bot, (A.cpt A.ho (A.hY hy)).isClosed.closure_eq]; exact h
    rw [this]; exact eventually_bot

/-- **A connected subset of the hull is convex.** -/
lemma conv {C : Set ℂ} (hC : IsPreconnected C) (hCQ : C ⊆ Q) (hx : x ∈ C) (hy : y ∈ C) : ⟦x, y⟧ ⊆ C := by
  intro w hw
  by_contra hwC
  refine hC.induction₂' (fun u v => w ∉ ⟦u, v⟧) (fun u hu => ?_) (fun a b c ha hb hc h1 h2 h => ?_) hx hy hw
  · have hne : u ≠ w := fun h => hwC (h ▸ hu)
    filter_upwards [nhdsWithin_mono u hCQ (A.near (hCQ hu) (isOpen_compl_singleton.mem_nhds hne)), self_mem_nhdsWithin] with v h1 h2
    refine ⟨fun h => h1 (by rwa [A.symm (A.sub (hCQ hu)) (A.sub (hCQ h2))]) rfl, fun h => h1 h rfl⟩
  · exact (A.H.seg_triangle A.hJ A.hAF (A.sub (hCQ ha)) (A.sub (hCQ hb)) (A.sub (hCQ hc)) h).elim h1 h2

lemma tri (hx : x ∈ K) (hw : w ∈ K) (hz : z ∈ K) : ⟦x, z⟧ ⊆ ⟦x, w⟧ ∪ ⟦w, z⟧ := A.H.seg_triangle A.hJ A.hAF hx hw hz
lemma sub' (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ ⟦x, z⟧) (hv : v ∈ ⟦x, z⟧) : ⟦u, v⟧ ⊆ ⟦x, z⟧ := A.H.seg_sub A.hJ A.hAF hx hz hu hv
lemma split (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ ⟦x, z⟧) : ⟦x, u⟧ ∪ ⟦u, z⟧ = ⟦x, z⟧ ∧ ⟦x, u⟧ ∩ ⟦u, z⟧ = {u} := A.H.seg_split A.hJ A.hAF hx hz hu

/-- the first point of `[x, z]` in a closed set -/
lemma first (hx : x ∈ K) (hz : z ∈ K) {B : Set ℂ} (hB : IsClosed B) (hzB : z ∈ B) : ∃ q ∈ B, q ∈ ⟦x, z⟧ ∧ ⟦x, q⟧ ∩ B = {q} := by
  obtain ⟨h1, h2⟩ := A.H.seg_spec A.hAF hx hz
  obtain ⟨q, hq, A', h3, h4, h5⟩ := h1.first hB hzB
  exact ⟨q, hq, h3 h4.right_mem, by rw [A.H.seg_eq A.hJ A.hAF h4 (h2.mono h3)]; exact h5⟩

/-- two arcs that meet only at their common end -/
lemma join (hx : x ∈ K) (hu : u ∈ K) (hz : z ∈ K) (h : ⟦x, u⟧ ∩ ⟦u, z⟧ = {u}) : ⟦x, z⟧ = ⟦x, u⟧ ∪ ⟦u, z⟧ := by
  obtain ⟨h1, h2⟩ := A.H.seg_spec A.hAF hx hu
  obtain ⟨h3, h4⟩ := A.H.seg_spec A.hAF hu hz
  exact A.H.seg_eq A.hJ A.hAF (h1.concat h3 h) (h2.union h4)

end Fin'
/-! ## 2. Disks on a finite tree -/

/-- A closed set `E` (the disks) and a finite tree in `K`: the components of `E` are convex, and locally there is only one. -/
structure Dk (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y E : Set ℂ) : Prop where
  A : Fin' K φ o Y
  cl : IsClosed E
  EK : E ⊆ K
  conv : ∀ u ∈ E, ∀ v ∈ connectedComponentIn E u, seg K φ u v ⊆ E
  loc : ∀ u ∈ E, ∃ O ∈ 𝓝 u, O ∩ E ⊆ connectedComponentIn E u

/-- `x` and `y` are the ends of a subarc of the tree that lies between two disks -/
structure Ed (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y E : Set ℂ) (x y : ℂ) : Prop where
  xQ : x ∈ hull K φ o Y
  yQ : y ∈ hull K φ o Y
  xE : x ∈ E
  yE : y ∈ E
  ne : x ≠ y
  int : ∀ w ∈ seg K φ x y, w ≠ x → w ≠ y → w ∉ E

/-- a component of the tree without the disks -/
def IsX (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (o : ℂ) (Y E X : Set ℂ) : Prop := ∃ u ∈ hull K φ o Y \ E, X = connectedComponentIn (hull K φ o Y \ E) u

namespace IsX
variable {E X X' : Set ℂ}
lemma pre (h : IsX K φ o Y E X) : IsPreconnected X := by obtain ⟨u, -, rfl⟩ := h; exact isPreconnected_connectedComponentIn
lemma sub (h : IsX K φ o Y E X) : X ⊆ hull K φ o Y \ E := by obtain ⟨u, -, rfl⟩ := h; exact connectedComponentIn_subset _ _
lemma nonempty (h : IsX K φ o Y E X) : X.Nonempty := by obtain ⟨u, hu, rfl⟩ := h; exact ⟨u, mem_connectedComponentIn hu⟩
lemma eq_comp (h : IsX K φ o Y E X) (hu : u ∈ X) : X = connectedComponentIn (hull K φ o Y \ E) u := by
  obtain ⟨v, -, rfl⟩ := h; exact connectedComponentIn_eq hu
lemma eq_of (h : IsX K φ o Y E X) (h' : IsX K φ o Y E X') (hu : u ∈ X) (hu' : u ∈ X') : X = X' := (h.eq_comp hu).trans (h'.eq_comp hu').symm
end IsX

namespace Dk
variable {E X X' : Set ℂ} (B : Dk K φ o Y E)
include B

local notation "⟦" x ", " z "⟧" => seg K φ x z
local notation "Q" => hull K φ o Y
local notation "cp" => connectedComponentIn E

lemma seg_cp (hu : u ∈ E) (hv : v ∈ cp u) : ⟦u, v⟧ ⊆ cp u := by
  have hvE := connectedComponentIn_subset _ _ hv
  exact (B.A.pre (B.EK hu) (B.EK hvE)).subset_connectedComponentIn (B.A.left (B.EK hu) (B.EK hvE)) (B.conv u hu v hv)

lemma mid (hx : x ∈ K) (hy : y ∈ K) (h : x ≠ y) : ∃ w ∈ ⟦x, y⟧, w ≠ x ∧ w ≠ y := by
  obtain ⟨w, h1, h2, h3⟩ := B.A.H.seg_near B.A.hAF hx hy h (dist_pos.2 h.symm)
  exact ⟨w, h1, h2, fun h => h3.ne (by rw [h])⟩

lemma cl_X (hX : IsX K φ o Y E X) : closure X ⊆ Q := closure_minimal (hX.sub.trans sdiff_subset) B.A.compact.isClosed

/-- the half-open arc from a point of `X` to a point of its closure is in `X` -/
lemma half (hX : IsX K φ o Y E X) (hu : u ∈ X) {q : ℂ} (hq : q ∈ closure X) (hw : w ∈ ⟦u, q⟧) (hwq : w ≠ q) : w ∈ X := by
  have hqQ := B.cl_X hX hq
  have hXQ := hX.sub.trans sdiff_subset
  have h1 := eventually_nhdsWithin_iff.1 (B.A.near hqQ (isOpen_compl_singleton.mem_nhds (show q ∈ ({w} : Set ℂ)ᶜ from hwq.symm)))
  obtain ⟨q', h2, h3⟩ := ((mem_closure_iff_frequently.1 hq).and_eventually h1).exists
  rcases B.A.tri (B.A.sub (hXQ hu)) (B.A.sub (hXQ h2)) (B.A.sub hqQ) hw with h | h
  · exact B.A.conv hX.pre hXQ hu h2 h
  · exact absurd rfl (h3 (hXQ h2) h)

/-- the open arc between two points of the closure of `X` is in `X` -/
lemma thru (hX : IsX K φ o Y E X) {q q' : ℂ} (hq : q ∈ closure X) (hq' : q' ∈ closure X) (hw : w ∈ ⟦q, q'⟧) (h1 : w ≠ q) (h2 : w ≠ q') : w ∈ X := by
  obtain ⟨u, hu⟩ := hX.nonempty
  have hK := fun {r} (hr : r ∈ closure X) => B.A.sub (B.cl_X hX hr)
  rcases B.A.tri (hK hq) (hK (subset_closure hu)) (hK hq') hw with h | h
  · rw [B.A.symm (hK (subset_closure hu)) (hK hq)] at h; exact B.half hX hu hq h h1
  · exact B.half hX hu hq' h h2

/-- **the closure of a component of the tree without the disks meets each disk in at most one point** -/
lemma one (hX : IsX K φ o Y E X) {q q' : ℂ} (hq : q ∈ closure X) (hq' : q' ∈ closure X) (hE : q ∈ E) (h : q' ∈ cp q) : q = q' := by
  by_contra hne
  obtain ⟨w, h1, h2, h3⟩ := B.mid (B.EK hE) (B.EK (connectedComponentIn_subset _ _ h)) hne
  exact (hX.sub (B.thru hX hq hq' h1 h2 h3)).2 (B.conv q hE q' h h1)

lemma ed (hX : IsX K φ o Y E X) {q q' : ℂ} (hq : q ∈ closure X) (hq' : q' ∈ closure X) (hE : q ∈ E) (hE' : q' ∈ E) (h : q ≠ q') : Ed K φ o Y E q q' :=
  ⟨B.cl_X hX hq, B.cl_X hX hq', hE, hE', h, fun _ hw h1 h2 => (hX.sub (B.thru hX hq hq' hw h1 h2)).2⟩

lemma ed_symm (h : Ed K φ o Y E x y) : Ed K φ o Y E y x :=
  ⟨h.yQ, h.xQ, h.yE, h.xE, h.ne.symm, fun w hw h1 h2 => h.int w (by rwa [B.A.symm (B.A.sub h.xQ) (B.A.sub h.yQ)] at hw) h2 h1⟩

lemma ends (h : Ed K φ o Y E x y) : y ∉ cp x := fun hy => by
  obtain ⟨w, h1, h2, h3⟩ := B.mid (B.EK h.xE) (B.EK h.yE) h.ne
  exact h.int w h1 h2 h3 (B.conv x h.xE y hy h1)

lemma ends' (h : Ed K φ o Y E x y) : cp x ≠ cp y := fun e => B.ends h (e ▸ mem_connectedComponentIn h.yE)

lemma left_cl (h : Ed K φ o Y E x y) (hw : w ∈ ⟦x, y⟧) (h1 : w ≠ x) (h2 : w ≠ y) : x ∈ closure (connectedComponentIn (Q \ E) w) := by
  have hxK := B.A.sub h.xQ
  have hyK := B.A.sub h.yQ
  have hwK := B.A.segK hxK hyK hw
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨r, r1, r2, r3⟩ := B.A.H.seg_near B.A.hAF hxK hwK h1.symm hε
  refine ⟨r, ?_, by rwa [dist_comm]⟩
  have hrK := B.A.segK hxK hwK r1
  have hsub : ⟦r, w⟧ ⊆ ⟦x, w⟧ := B.A.sub' hxK hwK r1 (B.A.right hxK hwK)
  have hsub' : ⟦x, w⟧ ⊆ ⟦x, y⟧ := B.A.sub' hxK hyK (B.A.left hxK hyK) hw
  refine in_comp (B.A.pre hrK hwK) (B.A.right hrK hwK) (B.A.left hrK hwK) fun s hs => ⟨B.A.seg_sub h.xQ h.yQ (hsub' (hsub hs)), ?_⟩
  refine h.int s (hsub' (hsub hs)) (fun e => r2 ?_) fun e => h2 ?_
  · exact B.A.H.seg_antisymm B.A.hJ B.A.hAF hxK hwK r1 (e ▸ hs)
  · refine B.A.H.seg_antisymm B.A.hJ B.A.hAF hyK hxK (by rwa [B.A.symm hxK hyK]) ?_
    rw [B.A.symm hxK hwK]; exact e ▸ hsub hs

lemma ofEd (h : Ed K φ o Y E x y) : ∃ X, IsX K φ o Y E X ∧ x ∈ closure X ∧ y ∈ closure X := by
  obtain ⟨w, h1, h2, h3⟩ := B.mid (B.EK h.xE) (B.EK h.yE) h.ne
  refine ⟨_, ⟨w, ⟨B.A.seg_sub h.xQ h.yQ h1, h.int w h1 h2 h3⟩, rfl⟩, B.left_cl h h1 h2 h3, B.left_cl (B.ed_symm h) ?_ h3 h2⟩
  rwa [B.A.symm (B.EK h.xE) (B.EK h.yE)]

/-- the arc between two disks is unique -/
lemma bridge {x' y' : ℂ} (h : Ed K φ o Y E x y) (h' : Ed K φ o Y E x' y') (hx : x' ∈ cp x) (hy : y' ∈ cp y) : x = x' := by
  have hK := fun {r} (hr : r ∈ Q) => B.A.sub hr
  have s1 := B.conv x h.xE x' hx
  have hy' : y ∈ cp y' := by rw [← connectedComponentIn_eq hy]; exact mem_connectedComponentIn h.yE
  have s2 := B.conv y' h'.yE y hy'
  have hP : IsPreconnected (⟦x, x'⟧ ∪ ⟦x', y'⟧ ∪ ⟦y', y⟧) :=
    ((B.A.pre (hK h.xQ) (hK h'.xQ)).union x' (B.A.right (hK h.xQ) (hK h'.xQ)) (B.A.left (hK h'.xQ) (hK h'.yQ)) (B.A.pre (hK h'.xQ) (hK h'.yQ))).union y'
      (Or.inr (B.A.right (hK h'.xQ) (hK h'.yQ))) (B.A.left (hK h'.yQ) (hK h.yQ)) (B.A.pre (hK h'.yQ) (hK h.yQ))
  have hs := B.A.conv hP (union_subset (union_subset (B.A.seg_sub h.xQ h'.xQ) (B.A.seg_sub h'.xQ h'.yQ)) (B.A.seg_sub h'.yQ h.yQ))
    (Or.inl (Or.inl (B.A.left (hK h.xQ) (hK h'.xQ)))) (Or.inr (B.A.right (hK h'.yQ) (hK h.yQ)))
  have hx' : x ∈ ⟦x', y'⟧ := by
    rw [← (B.A.cpt (hK h'.xQ) (hK h'.yQ)).isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨r, r1, r2, r3⟩ := B.A.H.seg_near B.A.hAF (hK h.xQ) (hK h.yQ) h.ne (lt_min hε (dist_pos.2 h.ne.symm))
    have r4 : r ∉ E := h.int r r1 r2 fun e => (r3.trans_le (min_le_right _ _)).ne (by rw [e])
    refine ⟨r, ?_, by rw [dist_comm]; exact r3.trans_le (min_le_left _ _)⟩
    rcases hs r1 with (h1 | h1) | h1
    · exact absurd (s1 h1) r4
    · exact h1
    · exact absurd (s2 h1) r4
  by_contra hne
  by_cases e : x = y'
  · exact B.ends h (e ▸ hy')
  · exact h'.int x hx' hne e h.xE

/-- between two different disks there is an arc outside the disks -/
lemma find (hu : u ∈ Q) (hv : v ∈ Q) (huE : u ∈ E) (hvE : v ∈ E) (h : v ∉ cp u) : ∃ x ∈ ⟦u, v⟧, ∃ y ∈ ⟦u, v⟧, Ed K φ o Y E x y := by
  have huK := B.EK huE; have hvK := B.EK hvE
  obtain ⟨m, hm, hmE⟩ : ∃ m ∈ ⟦u, v⟧, m ∉ E := by
    by_contra hcon; push Not at hcon
    exact h ((B.A.pre huK hvK).subset_connectedComponentIn (B.A.left huK hvK) hcon (B.A.right huK hvK))
  have hmK := B.A.segK huK hvK hm
  have hmQ := B.A.seg_sub hu hv hm
  obtain ⟨x, hx, x1, x2⟩ := B.A.first hmK huK B.cl huE
  obtain ⟨y, hy, y1, y2⟩ := B.A.first hmK hvK B.cl hvE
  have x3 := B.A.sub' huK hvK hm (B.A.left huK hvK) x1
  have y3 := B.A.sub' huK hvK hm (B.A.right huK hvK) y1
  obtain ⟨s1, s2⟩ := B.A.split huK hvK hm
  refine ⟨x, x3, y, y3, B.A.seg_sub hu hv x3, B.A.seg_sub hu hv y3, hx, hy, fun e => ?_, fun w hw h1 h2 hwE => ?_⟩
  · have : x ∈ ⟦u, m⟧ ∩ ⟦m, v⟧ := ⟨by rwa [← B.A.symm huK hmK], e ▸ y1⟩
    rw [s2] at this; exact hmE (this ▸ hx)
  · rcases B.A.tri (B.EK hx) hmK (B.EK hy) hw with h | h
    · rw [B.A.symm hmK (B.EK hx)] at h
      have : w ∈ ⟦m, x⟧ ∩ E := ⟨h, hwE⟩
      rw [x2] at this; exact h1 this
    · have : w ∈ ⟦m, y⟧ ∩ E := ⟨h, hwE⟩
      rw [y2] at this; exact h2 this

end Dk
end
end GeneralMultibrot.PrimitiveFiniteRegulatedHull
