/-
SPDX-License-Identifier: Apache-2.0
Degree-independent source proof copied from Kurik AmpFinal.lean
(pinned 1927e00ddc59), no quadratic dynamics imported. Original author
attribution and license in project PROVENANCE.md. This module proves the
generic proper-arc concatenation and orbit alignment argument, to be
instantiated with the actual arbitrary-degree center sphere.
-/
module
public import GeneralMultibrot.PrimitiveSphereHorizontal

@[expose] public section
open Set Filter Topology Metric Function unitInterval
open scoped Classical Finset
namespace GeneralMultibrot.PrimitiveKahnSource
noncomputable section
set_option maxHeartbeats 5000000
/-! ## Proper paths and their homotopy classes -/

section Paths
variable {S : Type*} [TopologicalSpace S]

/-- A path that has its ends in the closed set `F` (the holes) and is otherwise disjoint from `F`: a proper path of
the surface `S \ F`, with its ends added. -/
def Proper (F : Set S) (a : C(I, S)) : Prop := a 0 ∈ F ∧ a 1 ∈ F ∧ ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ F

/-- Proper homotopy: the ends slide on the holes. Its classes are the classes of Section 2.3. -/
def Hom (F : Set S) (a b : C(I, S)) : Prop := ContinuousMap.HomotopicWith a b (Proper F)

lemma hom_iff {F : Set S} {a b : C(I, S)} : Hom F a b ↔ ∃ H : C(I × I, S), (∀ t, H (0, t) = a t) ∧
    (∀ t, H (1, t) = b t) ∧ ∀ s, Proper F (H.curry s) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap, H.map_zero_left, H.map_one_left, H.prop'⟩
  · rintro ⟨H, h0, h1, h2⟩
    exact ⟨⟨⟨H, h0, h1⟩, h2⟩⟩

lemma Hom.refl {F : Set S} {a : C(I, S)} (h : Proper F a) : Hom F a a := ContinuousMap.HomotopicWith.refl a h
lemma Hom.symm {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Hom F b a := ContinuousMap.HomotopicWith.symm h
lemma Hom.trans {F : Set S} {a b c : C(I, S)} (h : Hom F a b) (h' : Hom F b c) : Hom F a c :=
  ContinuousMap.HomotopicWith.trans h h'

lemma Hom.left {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Proper F a := by
  obtain ⟨H, h0, -, h2⟩ := hom_iff.1 h
  have : H.curry 0 = a := ContinuousMap.ext h0
  exact this ▸ h2 0

lemma Hom.right {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Proper F b := h.symm.left

/-- A preconnected set in the union of two disjoint closed sets lies in the one it meets. -/
lemma stay {A B s : Set S} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (hs : IsPreconnected s)
    (h : s ⊆ A ∪ B) (hm : (s ∩ A).Nonempty) : s ⊆ A := by
  intro x hx
  rcases h hx with h1 | h1
  · exact h1
  · obtain ⟨y, hy⟩ := (isPreconnected_closed_iff.1 hs) A B hA hB h hm ⟨x, hx, h1⟩
    exact absurd hy.2.2 (Set.disjoint_left.1 hd hy.2.1)

lemma range_pre (g : C(I, S)) : IsPreconnected (range g) := isPreconnected_range g.continuous

/-- The path run backwards. -/
def revp (a : C(I, S)) : C(I, S) := a.comp ⟨σ, continuous_symm⟩

@[simp] lemma revp_apply (a : C(I, S)) (t : I) : revp a t = a (σ t) := rfl
@[simp] lemma revp_revp (a : C(I, S)) : revp (revp a) = a := by ext t; simp

lemma range_revp (a : C(I, S)) : range (revp a) = range a := by
  ext x; constructor
  · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨σ t, by simp⟩

lemma Proper.revp {F : Set S} {a : C(I, S)} (h : Proper F a) : Proper F (revp a) := by
  refine ⟨by simpa using h.2.1, by simpa using h.1, fun t h0 h1 => h.2.2 _ ?_ ?_⟩
  · intro h; exact h1 (by simpa using congrArg σ h)
  · intro h; exact h0 (by simpa using congrArg σ h)

lemma Hom.revp {F : Set S} {a b : C(I, S)} (h : Hom F a b) : Hom F (revp a) (revp b) := by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
  refine hom_iff.2 ⟨H.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩, fun t => h0 _, fun t => h1 _, fun s => ?_⟩
  exact (h2 s).revp

/-- Homotopic up to orientation. -/
def HomU (F : Set S) (a b : C(I, S)) : Prop := Hom F a b ∨ Hom F a (GeneralMultibrot.PrimitiveKahnSource.revp b)

lemma Hom.map {S' : Type*} [TopologicalSpace S'] {F : Set S'} (g : C(S, S')) {a b : C(I, S)}
    (h : Hom (g ⁻¹' F) a b) : Hom F (g.comp a) (g.comp b) := by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
  exact hom_iff.2 ⟨g.comp H, fun t => congrArg g (h0 t), fun t => congrArg g (h1 t), fun s => h2 s⟩

/-- `⟨a, c⟩ = 0`: the classes have disjoint representatives. The paper takes embedded ones; geodesic representatives
show that this is the same (`ACCEPTED`, end of the proof of Lemma 4.3), so nothing is lost. -/
def Dj (F : Set S) (a c : C(I, S)) : Prop :=
  ∃ a' c', Hom F a a' ∧ Hom F c c' ∧ Disjoint (range a') (range c')

lemma Dj.congr {F : Set S} {a b c d : C(I, S)} (h : Dj F a c) (h1 : Hom F b a) (h2 : Hom F d c) : Dj F b d := by
  obtain ⟨a', c', e1, e2, e3⟩ := h
  exact ⟨a', c', h1.trans e1, h2.trans e2, e3⟩

lemma Dj.revp {F : Set S} {a c : C(I, S)} (h : Dj F a c) : Dj F (revp a) c := by
  obtain ⟨a', c', e1, e2, e3⟩ := h
  exact ⟨GeneralMultibrot.PrimitiveKahnSource.revp a', c', e1.revp, e2, by rwa [range_revp]⟩

/-- The path can be pushed into the holes. -/
def Trivial (F : Set S) (a : C(I, S)) : Prop :=
  ∃ H : C(I × I, S), (∀ t, H (0, t) = a t) ∧ (∀ s, s ≠ 1 → Proper F (H.curry s)) ∧ ∀ t, H (1, t) ∈ F

/-- a path that is homotopic to a trivial one is trivial -/
lemma triv_congr {S : Type*} [TopologicalSpace S] {F : Set S} {x y : C(I, S)} (h : Hom F x y) (hy : Trivial F y) : Trivial F x := by
  obtain ⟨H, h0, h1, h2⟩ := GeneralMultibrot.PrimitiveKahnSource.hom_iff.1 h
  obtain ⟨K, k0, k1, k2⟩ := hy
  let H₁ : ContinuousMap.Homotopy x y := ⟨H, h0, h1⟩
  let H₂ : ContinuousMap.Homotopy y (K.curry 1) := ⟨K, k0, fun t => rfl⟩
  have key : ∀ s : I, (∃ s' : I, ∀ t, (H₁.trans H₂) (s, t) = H (s', t)) ∨ ∃ s' : I, (s ≠ 1 → s' ≠ 1) ∧ ∀ t, (H₁.trans H₂) (s, t) = K (s', t) := fun s => by
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩, fun t => by rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left hs]; rfl⟩
    · refine Or.inr ⟨⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩, fun h h' => h ?_, fun t => by rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right hs]; rfl⟩
      have h' : 2 * (s : ℝ) - 1 = 1 := congrArg Subtype.val h'
      exact Subtype.ext (show (s : ℝ) = 1 by linarith)
  refine ⟨(H₁.trans H₂).toContinuousMap, fun t => (H₁.trans H₂).apply_zero t, fun s hs => ?_, fun t => ?_⟩
  · rcases key s with ⟨s', h'⟩ | ⟨s', h3, h'⟩
    · have e : (H₁.trans H₂).toContinuousMap.curry s = H.curry s' := ContinuousMap.ext h'
      rw [e]; exact h2 s'
    · have e : (H₁.trans H₂).toContinuousMap.curry s = K.curry s' := ContinuousMap.ext h'
      rw [e]; exact k1 s' (h3 hs)
  · have e : (H₁.trans H₂) (1, t) = K (1, t) := (H₁.trans H₂).apply_one t
    change (H₁.trans H₂) (1, t) ∈ F
    rw [e]; exact k2 t

/-! ### Concatenation -/

/-- `a` on `[-1,0]`, `e` on `[0,1]`, `b` on `[1,2]`, constant outside. -/
def g3 (a e b : I → S) (x : ℝ) : S :=
  if x ≤ 0 then a (projIcc 0 1 zero_le_one (x + 1)) else
    if x ≤ 1 then e (projIcc 0 1 zero_le_one x) else b (projIcc 0 1 zero_le_one (x - 1))

lemma g3_cont {Y : Type*} [TopologicalSpace Y] {a e b : Y × I → S} (ha : Continuous a) (he : Continuous e)
    (hb : Continuous b) (h1 : ∀ y, a (y, 1) = e (y, 0)) (h2 : ∀ y, e (y, 1) = b (y, 0)) :
    Continuous fun z : Y × ℝ => g3 (fun t => a (z.1, t)) (fun t => e (z.1, t)) (fun t => b (z.1, t)) z.2 := by
  have hp : Continuous (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
  unfold g3
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) ?_) (by fun_prop) (by fun_prop) ?_
  · rintro ⟨y, x⟩ (rfl : x = 1)
    simp [h2]
  · rintro ⟨y, x⟩ (rfl : x = 0)
    simp [h1]

omit [TopologicalSpace S] in
lemma g3_neg {a e b : I → S} (s : I) : g3 a e b (-(s:ℝ)) = a (σ s) := by
  unfold g3
  rw [ite_eq_left (by linarith [s.2.1])]
  congr 1; apply Subtype.ext
  rw [projIcc_of_mem _ (⟨by linarith [s.2.2], by linarith [s.2.1]⟩ : -(s:ℝ) + 1 ∈ Icc (0:ℝ) 1)]
  simp; ring

omit [TopologicalSpace S] in
lemma g3_mid {a e b : I → S} (s : I) (h : a 1 = e 0) : g3 a e b (s:ℝ) = e s := by
  unfold g3
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · have : s = 0 := Subtype.ext h0.symm
    subst this; simp [h]
  · rw [ite_eq_right (not_le.2 h0), ite_eq_left s.2.2, projIcc_val]

omit [TopologicalSpace S] in
lemma g3_pos {a e b : I → S} (s : I) (h : e 1 = b 0) : g3 a e b (1 + (s:ℝ)) = b s := by
  unfold g3
  rw [ite_eq_right (by linarith [s.2.1])]
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · have : s = 0 := Subtype.ext h0.symm
    subst this; simp [h]
  · rw [ite_eq_right (by linarith)]
    congr 1; apply Subtype.ext; simp

omit [TopologicalSpace S] in
/-- Every value of `g3` on `[-1, 2]`. -/
lemma g3_cases {a e b : I → S} {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) (h : a 1 = e 0) (h' : e 1 = b 0) :
    (∃ u : I, x = -(u:ℝ) ∧ g3 a e b x = a (σ u)) ∨ (∃ u : I, x = u ∧ g3 a e b x = e u) ∨
      ∃ u : I, x = 1 + u ∧ g3 a e b x = b u := by
  rcases le_total x 0 with h0 | h0
  · refine Or.inl ⟨⟨-x, by linarith, by linarith [hx.1]⟩, by simp, ?_⟩
    rw [← g3_neg (a := a) (e := e) (b := b)]; simp
  · rcases le_total x 1 with h1 | h1
    · exact Or.inr (Or.inl ⟨⟨x, h0, h1⟩, rfl, g3_mid ⟨x, h0, h1⟩ h⟩)
    · refine Or.inr (Or.inr ⟨⟨x - 1, by linarith, by linarith [hx.2]⟩, by simp, ?_⟩)
      rw [← g3_pos (a := a) _ h']; simp

lemma range3 (t : I) : 3 * (t:ℝ) - 1 ∈ Icc (-1:ℝ) 2 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The path `a`, then `e`, then `b`. -/
def glue (a e b : C(I, S)) (h1 : a 1 = e 0) (h2 : e 1 = b 0) : C(I, S) :=
  ⟨fun t => g3 a e b (3 * (t:ℝ) - 1), by
    have := g3_cont (Y := Unit) (a := fun z => a z.2) (e := fun z => e z.2) (b := fun z => b z.2) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ => h1) fun _ => h2
    exact this.comp (g := fun z : Unit × ℝ => _) (f := fun t : I => ((), 3 * (t:ℝ) - 1)) (by fun_prop)⟩

lemma glue_zero {a e b : C(I, S)} (h1 : a 1 = e 0) (h2 : e 1 = b 0) : glue a e b h1 h2 0 = a 0 := by
  have := g3_neg (a := a) (e := e) (b := b) 1
  simpa [glue] using this

lemma glue_one {a e b : C(I, S)} (h1 : a 1 = e 0) (h2 : e 1 = b 0) : glue a e b h1 h2 1 = b 1 := by
  have := g3_pos (a := a) (e := e) (b := b) 1 h2
  have h3 : 3 * ((1:I):ℝ) - 1 = 1 + ((1:I):ℝ) := by norm_num
  change g3 a e b (3 * ((1:I):ℝ) - 1) = _
  rw [h3, this]

lemma glue_cases {a e b : C(I, S)} (h1 : a 1 = e 0) (h2 : e 1 = b 0) (t : I) :
    (∃ u, glue a e b h1 h2 t = a u ∧ (t ≠ 0 → u ≠ 0)) ∨ (∃ u, glue a e b h1 h2 t = e u) ∨
      ∃ u, glue a e b h1 h2 t = b u ∧ (t ≠ 1 → u ≠ 1) := by
  rcases g3_cases (a := a) (e := e) (b := b) (range3 t) h1 h2 with ⟨u, h, h'⟩ | ⟨u, -, h'⟩ | ⟨u, h, h'⟩
  · refine Or.inl ⟨σ u, h', fun h0 h3 => h0 ?_⟩
    have : u = 1 := by simpa using congrArg σ h3
    subst this
    have h : 3 * (t:ℝ) - 1 = -1 := h
    exact Subtype.ext (show (t:ℝ) = 0 by linarith)
  · exact Or.inr (Or.inl ⟨u, h'⟩)
  · refine Or.inr (Or.inr ⟨u, h', fun h0 h3 => h0 ?_⟩)
    subst h3
    have h : 3 * (t:ℝ) - 1 = 1 + 1 := h
    exact Subtype.ext (show (t:ℝ) = 1 by linarith)

/-- `Conc J L b`: `b` is the concatenation of the paths of `L`, in order, consecutive ends joined by paths
inside `J`. It need not be embedded. -/
inductive Conc (J : Set S) : List C(I, S) → C(I, S) → Prop
  | single (a : C(I, S)) : Conc J [a] a
  | cons (a e b : C(I, S)) (L : List C(I, S)) (h1 : a 1 = e 0) (h2 : e 1 = b 0) (he : ∀ t, e t ∈ J)
      (hb : Conc J L b) : Conc J (a :: L) (glue a e b h1 h2)

lemma Conc.ne_nil {J : Set S} {L : List C(I, S)} {b : C(I, S)} (h : Conc J L b) : L ≠ [] := by
  cases h <;> simp

/-- Interior points of a concatenation avoid `F₀` if those of the pieces do and `J` does. -/
lemma Conc.interior {J F₀ F₁ : Set S} (hJ : Disjoint J F₀) (hF : F₀ ⊆ F₁) {L : List C(I, S)} {b : C(I, S)}
    (h : Conc J L b) : (∀ a ∈ L, Proper F₁ a) → ∀ t, t ≠ 0 → t ≠ 1 → b t ∉ F₀ := by
  induction h with
  | single a => intro hL t h0 h1 h; exact (hL a (by simp)).2.2 t h0 h1 (hF h)
  | cons a e b L h1 h2 he hb ih =>
    intro hL t h0 h1'
    have ih' := ih fun x hx => hL x (by simp [hx])
    have hJ' : ∀ u, e u ∉ F₀ := fun u h => Set.disjoint_left.1 hJ (he u) h
    rcases glue_cases h1 h2 t with ⟨u, h, hu⟩ | ⟨u, h⟩ | ⟨u, h, hu⟩ <;> rw [h]
    · by_cases hu1 : u = 1
      · rw [hu1, h1]; exact hJ' 0
      · exact fun h => (hL a (by simp)).2.2 u (hu h0) hu1 (hF h)
    · exact hJ' u
    · by_cases hu0 : u = 0
      · rw [hu0, ← h2]; exact hJ' 1
      · exact ih' u hu0 (hu h1')

lemma Conc.range_disj {J : Set S} {A : Set S} (hJ : Disjoint J A) {L : List C(I, S)} {b : C(I, S)}
    (h : Conc J L b) : (∀ a ∈ L, Disjoint (range a) A) → Disjoint (range b) A := by
  induction h with
  | single a => intro h; exact h a (by simp)
  | cons a e b L h1 h2 he hb ih =>
    intro hL
    have ih' := ih fun x hx => hL x (by simp [hx])
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    rcases glue_cases h1 h2 t with ⟨u, h, -⟩ | ⟨u, h⟩ | ⟨u, h, -⟩ <;> rw [h]
    · exact Set.disjoint_left.1 (hL a (by simp)) ⟨u, rfl⟩
    · exact Set.disjoint_left.1 hJ (he u)
    · exact Set.disjoint_left.1 ih' ⟨u, rfl⟩

lemma Conc.map {S' : Type*} [TopologicalSpace S'] (g : C(S, S')) {J : Set S} {J' : Set S'} (hJ : MapsTo g J J')
    {L : List C(I, S)} {b : C(I, S)} (h : Conc J L b) : Conc J' (L.map g.comp) (g.comp b) := by
  induction h with
  | single a => exact .single _
  | cons a e b L h1 h2 he hb ih =>
    have h := Conc.cons (g.comp a) (g.comp e) (g.comp b) _ (congrArg g h1) (congrArg g h2) (fun t => hJ (he t)) ih
    have h3 : g.comp (glue a e b h1 h2) = glue (g.comp a) (g.comp e) (g.comp b) (congrArg g h1) (congrArg g h2) := by
      ext t
      change g (g3 _ _ _ _) = g3 _ _ _ _
      unfold g3
      split_ifs <;> rfl
    rw [List.map_cons, h3]; exact h

/-- Joins can follow moving ends: the square retracts onto three of its sides. -/
lemma join_family (u v e : C(I, S)) (h0 : u 0 = e 0) (h1 : v 0 = e 1) : ∃ E : C(I × I, S),
    (∀ t, E (0, t) = e t) ∧ (∀ s, E (s, 0) = u s) ∧ (∀ s, E (s, 1) = v s) ∧
      ∀ J : Set S, (∀ t, u t ∈ J) → (∀ t, v t ∈ J) → (∀ t, e t ∈ J) → ∀ z, E z ∈ J := by
  have h0' : revp u 1 = e 0 := by simpa using h0
  have hc : Continuous fun z : Unit × ℝ => g3 (revp u) e v z.2 :=
    g3_cont (Y := Unit) (a := fun z => revp u z.2) (e := fun z => e z.2) (b := fun z => v z.2) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ => h0') fun _ => h1.symm
  have hmem : ∀ z : I × I, -(z.1:ℝ) + z.2 * (1 + 2 * z.1) ∈ Icc (-1:ℝ) 2 := by
    rintro ⟨⟨s, h1, h2⟩, ⟨t, h3, h4⟩⟩
    constructor <;> simp only <;> nlinarith [mul_nonneg h1 h3, mul_nonneg h1 (sub_nonneg.2 h4)]
  refine ⟨⟨fun z => g3 (revp u) e v (-(z.1:ℝ) + z.2 * (1 + 2 * z.1)),
    hc.comp (f := fun z : I × I => ((), -(z.1:ℝ) + z.2 * (1 + 2 * z.1))) (by fun_prop)⟩, fun t => ?_, fun s => ?_,
    fun s => ?_, fun J hu hv he z => ?_⟩
  · have := g3_mid (a := revp u) (e := e) (b := v) t h0'
    simpa using this
  · have := g3_neg (a := revp u) (e := e) (b := v) s
    simpa using this
  · have := g3_pos (a := revp u) (e := e) (b := v) s h1.symm
    have h3 : -(s:ℝ) + ((1:I):ℝ) * (1 + 2 * s) = 1 + s := by simp; ring
    change g3 _ _ _ (-(s:ℝ) + ((1:I):ℝ) * (1 + 2 * s)) = _
    rw [h3, this]
  · change g3 _ _ _ _ ∈ J
    rcases g3_cases (a := revp u) (e := e) (b := v) (hmem z) h0' h1.symm with ⟨w, -, h⟩ | ⟨w, -, h⟩ | ⟨w, -, h⟩ <;>
      rw [h]
    exacts [hu _, he _, hv _]

/-- A concatenation follows homotopies of its pieces. `F₁` is the union of the closed sets `J` and `F₁ \ J`. -/
lemma Conc.family {J F₁ : Set S} (hJ : IsClosed J) (hJ' : IsClosed (F₁ \ J)) :
    ∀ (Hs : List C(I × I, S)), (∀ H ∈ Hs, ∀ s, Proper F₁ (H.curry s)) → ∀ b,
      Conc J (Hs.map fun H => H.curry 0) b →
      ∃ K : C(I × I, S), K.curry 0 = b ∧ ∀ s, Conc J (Hs.map fun H => H.curry s) (K.curry s) := by
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ F₁) → g 0 ∈ J → ∀ s, g s ∈ J := fun g hg h0 s =>
    stay hJ hJ' disjoint_sdiff_right (range_pre g)
      (by rintro _ ⟨t, rfl⟩; by_cases h : g t ∈ J; exacts [Or.inl h, Or.inr ⟨hg t, h⟩])
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  intro Hs
  induction Hs with
  | nil => intro _ b h; exact absurd rfl h.ne_nil
  | cons H Hs ih =>
    intro hP b hb
    rw [List.map_cons] at hb
    generalize hLe : (Hs.map fun H => H.curry 0) = L at hb
    generalize hae : H.curry 0 = a at hb
    cases hb with
    | single =>
      have : Hs = [] := by simpa using hLe
      subst this
      exact ⟨H, hae, fun s => .single _⟩
    | cons _ e b' _ h1 h2 he hb' =>
      subst hLe; subst hae
      obtain ⟨K, hK0, hK⟩ := ih (fun H' h => hP H' (by simp [h])) b' hb'
      have hstart : ∀ s, K.curry s 0 ∈ F₁ := by
        intro s
        have := hK s
        generalize hL : (Hs.map fun H => H.curry s) = L at this
        have hLP : ∀ x ∈ L, Proper F₁ x := by
          rw [← hL]; intro x hx
          obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
          exact hP H' (by simp [h1]) s
        generalize K.curry s = k at this ⊢
        cases this with
        | single => exact (hLP _ (by simp)).1
        | cons a e b L h1 h2 => rw [glue_zero]; exact (hLP a (by simp)).1
      let u : C(I, S) := ⟨fun s => H (s, 1), by fun_prop⟩
      let v : C(I, S) := ⟨fun s => K (s, 0), by fun_prop⟩
      have hu0 : u 0 = e 0 := h1
      have hv0 : v 0 = e 1 := by rw [h2, ← hK0]; rfl
      have hu : ∀ s, u s ∈ J := hstay u (fun s => (hP H (by simp) s).2.1) (hu0 ▸ he 0)
      have hv : ∀ s, v s ∈ J := hstay v hstart (hv0 ▸ he 1)
      obtain ⟨E, hE0, hE1, hE2, hE3⟩ := join_family u v e hu0 hv0
      have e1 : ∀ s, H.curry s 1 = E.curry s 0 := fun s => (hE1 s).symm
      have e2 : ∀ s, E.curry s 1 = K.curry s 0 := fun s => hE2 s
      have hc := g3_cont (Y := I) H.continuous E.continuous K.continuous e1 e2
      refine ⟨⟨fun z => g3 (H.curry z.1) (E.curry z.1) (K.curry z.1) (3 * (z.2:ℝ) - 1),
        hc.comp (f := fun z : I × I => (z.1, 3 * (z.2:ℝ) - 1)) (by fun_prop)⟩, ?_, fun s => ?_⟩
      · have hE0' : E.curry 0 = e := ContinuousMap.ext hE0
        subst hK0; subst hE0'; rfl
      · exact .cons (H.curry s) (E.curry s) (K.curry s) _ (e1 s) (e2 s) (fun t => hE3 J hu hv he _) (hK s)

lemma exists_homs {F : Set S} {L L' : List C(I, S)} (h : List.Forall₂ (Hom F) L L') :
    ∃ Hs : List C(I × I, S), (∀ H ∈ Hs, ∀ s, Proper F (H.curry s)) ∧ (Hs.map fun H => H.curry 0) = L ∧
      (Hs.map fun H => H.curry 1) = L' := by
  induction h with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
    obtain ⟨Hs, e0, e1, e2⟩ := ih
    refine ⟨H :: Hs, ?_, ?_, ?_⟩
    · intro H' h'
      rcases List.mem_cons.1 h' with rfl | h'
      exacts [h2, e0 H' h']
    · rw [List.map_cons, e1]; congr 1; exact ContinuousMap.ext h0
    · rw [List.map_cons, e2]; congr 1; exact ContinuousMap.ext h1

/-- **The class of a concatenation depends only on the classes of its pieces**, up to the choice of the joins. -/
theorem Conc.congr {J F₀ F₁ : Set S} (hJ : IsClosed J) (hF₀ : IsClosed F₀) (hd : Disjoint J F₀)
    (hF : F₁ = J ∪ F₀) {L L' : List C(I, S)} (hL : List.Forall₂ (Hom F₁) L L') {b : C(I, S)} (h : Conc J L b)
    (hb : Proper F₀ b) : ∃ b', Conc J L' b' ∧ Hom F₀ b b' := by
  have hsd : F₁ \ J = F₀ := by rw [hF, union_sdiff_left]; exact hd.symm.sdiff_eq_left
  obtain ⟨Hs, hP, rfl, rfl⟩ := exists_homs hL
  obtain ⟨K, hK0, hK⟩ := Conc.family hJ (hsd ▸ hF₀) Hs hP b h
  refine ⟨K.curry 1, hK 1, hom_iff.2 ⟨K, fun t => by rw [← hK0]; rfl, fun t => rfl, fun s => ?_⟩⟩
  have hends : ∀ s, K.curry s 0 ∈ F₁ ∧ K.curry s 1 ∈ F₁ := by
    intro s
    have key : ∀ (L : List C(I, S)) c, Conc J L c → (∀ x ∈ L, Proper F₁ x) → c 0 ∈ F₁ ∧ c 1 ∈ F₁ := by
      intro L c hc
      induction hc with
      | single a => intro h; exact ⟨(h a (by simp)).1, (h a (by simp)).2.1⟩
      | cons a e b L h1 h2 he hb ih =>
        intro h
        rw [glue_zero, glue_one]
        exact ⟨(h a (by simp)).1, (ih fun x hx => h x (by simp [hx])).2⟩
    refine key _ _ (hK s) fun x hx => ?_
    obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
    exact hP H' h1 s
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ F₁) → g 0 ∈ F₀ → ∀ s, g s ∈ F₀ := fun g hg h0 s =>
    stay hF₀ hJ hd.symm (range_pre g) (by rintro _ ⟨t, rfl⟩; have := hg t; rw [hF] at this; exact this.symm)
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  refine ⟨hstay ⟨fun s => K (s, 0), by fun_prop⟩ (fun s => (hends s).1) ?_ s,
    hstay ⟨fun s => K (s, 1), by fun_prop⟩ (fun s => (hends s).2) ?_ s, ?_⟩
  · change K.curry 0 0 ∈ F₀; rw [hK0]; exact hb.1
  · change K.curry 0 1 ∈ F₀; rw [hK0]; exact hb.2.1
  · refine (hK s).interior hd (hF ▸ subset_union_right) fun x hx => ?_
    obtain ⟨H', h1, rfl⟩ := List.mem_map.1 hx
    exact hP H' h1 s

/-- Homotopies keep the ends in the piece of the holes where they start. -/
lemma Hom.stay {J F₀ : Set S} (hJ : IsClosed J) (hF₀ : IsClosed F₀) (hd : Disjoint J F₀) {a b : C(I, S)}
    (h : Hom (J ∪ F₀) a b) : (a 0 ∈ F₀ → b 0 ∈ F₀) ∧ (a 1 ∈ F₀ → b 1 ∈ F₀) ∧
      (a 0 ∈ F₀ → a 1 ∈ F₀ → Hom F₀ a b) := by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 h
  have hstay : ∀ g : C(I, S), (∀ s, g s ∈ J ∪ F₀) → g 0 ∈ F₀ → ∀ s, g s ∈ F₀ := fun g hg h0 s =>
    GeneralMultibrot.PrimitiveKahnSource.stay hF₀ hJ hd.symm (range_pre g) (by rintro _ ⟨t, rfl⟩; exact (hg t).symm)
      ⟨g 0, ⟨0, rfl⟩, h0⟩ ⟨s, rfl⟩
  have e0 : a 0 ∈ F₀ → ∀ s, H (s, 0) ∈ F₀ := fun h =>
    hstay ⟨fun s => H (s, 0), by fun_prop⟩ (fun s => (h2 s).1) (by change H (0, 0) ∈ F₀; rwa [h0])
  have e1 : a 1 ∈ F₀ → ∀ s, H (s, 1) ∈ F₀ := fun h =>
    hstay ⟨fun s => H (s, 1), by fun_prop⟩ (fun s => (h2 s).2.1) (by change H (0, 1) ∈ F₀; rwa [h0])
  exact ⟨fun h => h1 0 ▸ e0 h 1, fun h => h1 1 ▸ e1 h 1, fun h h' => hom_iff.2 ⟨H, h0, h1, fun s =>
    ⟨e0 h s, e1 h' s, fun t ht ht' hm => (h2 s).2.2 t ht ht' (Or.inr hm)⟩⟩⟩

end Paths


end
end GeneralMultibrot.PrimitiveKahnSource
