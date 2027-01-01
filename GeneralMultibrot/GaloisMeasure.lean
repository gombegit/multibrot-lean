/-
Private general-degree Multibrot Galois covering area.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/Surface.lean §12
(exists_area), Apache-2.0.
The actual finite-cover law is applied to arbitrary-degree frame covers and
islands; we do not postulate pullback area multiplicity.
-/
module
public import GeneralMultibrot.GaloisFrameCover
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Classical

noncomputable section
namespace GeneralMultibrot.GaloisMeasure

section Area
variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

omit [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
/-- a countable measurable partition into pieces on which a locally injective map is injective -/
lemma exists_pieces {G : X → Y} (hG : ∀ x, ∃ V ∈ 𝓝 x, InjOn G V) :
    ∃ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ ⋃ i, A i = univ ∧ ∀ i, InjOn G (A i) := by
  choose V hV hi using hG
  obtain ⟨s, hs, h1⟩ := TopologicalSpace.countable_cover_nhds (f := fun x => interior (V x)) fun x => interior_mem_nhds.2 (hV x)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have h0 : (univ : Set X) = ∅ := by rw [← h1]; simp
    exact ⟨fun _ => ∅, fun _ => .empty, fun _ _ _ => disjoint_bot_left, by rw [iUnion_empty, h0], fun _ => injOn_empty _⟩
  obtain ⟨u, hu⟩ := hs.exists_eq_range hne
  refine ⟨disjointed fun i => interior (V (u i)), fun i => .disjointed (fun j => isOpen_interior.measurableSet) i, disjoint_disjointed _, ?_, fun i => ?_⟩
  · rw [iUnion_disjointed, ← h1, hu, biUnion_range]
  · exact (hi _).mono ((disjointed_subset _ i).trans interior_subset)

omit [SecondCountableTopology Y] [PolishSpace X] [BorelSpace Y] [MeasurableSpace Y] in
lemma encard_eq_tsum {G : X → Y} (hG : Continuous G) {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hU : ⋃ i, A i = univ) (hi : ∀ i, InjOn G (A i)) {S : Set X} (hS : MeasurableSet S) (y : Y) :
    ((S ∩ G ⁻¹' {y}).encard : ℝ≥0∞) = ∑' i, (G '' (S ∩ A i)).indicator 1 y := by
  have hy : MeasurableSet (G ⁻¹' {y}) := (isClosed_singleton.preimage hG).measurableSet
  have h1 : S ∩ G ⁻¹' {y} = ⋃ i, (S ∩ A i ∩ G ⁻¹' {y}) := by rw [← iUnion_inter, ← inter_iUnion, hU, inter_univ]
  rw [← Measure.count_apply (hS.inter hy), h1, measure_iUnion (fun i j hij => (hd hij).mono (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right))
    fun i => (hS.inter (hA i)).inter hy]
  refine tsum_congr fun i => ?_
  rw [Measure.count_apply ((hS.inter (hA i)).inter hy)]
  by_cases h : y ∈ G '' (S ∩ A i)
  · obtain ⟨x, hx, rfl⟩ := id h
    have h2 : S ∩ A i ∩ G ⁻¹' {G x} = {x} := by
      ext z; constructor
      · rintro ⟨h3, h4⟩; exact hi i h3.2 hx.2 h4
      · rintro rfl; exact ⟨hx, rfl⟩
    rw [h2, indicator_of_mem h]; simp
  · have h2 : S ∩ A i ∩ G ⁻¹' {y} = ∅ := eq_empty_of_forall_notMem fun z hz => h ⟨z, hz.1, hz.2⟩
    rw [h2, indicator_of_notMem h]; simp

omit [SecondCountableTopology Y] in
lemma measurable_encard {G : X → Y} (hG : Continuous G) (hl : ∀ x, ∃ V ∈ 𝓝 x, InjOn G V) {S : Set X} (hS : MeasurableSet S) :
    Measurable fun y => ((S ∩ G ⁻¹' {y}).encard : ℝ≥0∞) := by
  obtain ⟨A, hA, hd, hU, hi⟩ := exists_pieces hl
  simp only [encard_eq_tsum hG hA hd hU hi hS]
  refine Measurable.tsum fun i => measurable_one.indicator ?_
  exact (hS.inter (hA i)).image_of_continuousOn_injOn hG.continuousOn ((hi i).mono inter_subset_right)

omit [SecondCountableTopology Y] in
/-- The area pulled back by a locally injective continuous map. -/
theorem exists_area {G : X → Y} (hG : Continuous G) (hl : ∀ x, ∃ V ∈ 𝓝 x, InjOn G V) (ν : Measure Y) :
    ∃ m : Measure X, ∀ S, MeasurableSet S → m S = ∫⁻ y, ((S ∩ G ⁻¹' {y}).encard : ℝ≥0∞) ∂ν := by
  refine ⟨Measure.ofMeasurable (fun S _ => ∫⁻ y, ((S ∩ G ⁻¹' {y}).encard : ℝ≥0∞) ∂ν) (by simp) fun f hf hd => ?_, fun S hS =>
    Measure.ofMeasurable_apply S hS⟩
  rw [← lintegral_tsum fun i => (measurable_encard hG hl (hf i)).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : MeasurableSet (G ⁻¹' {y}) := (isClosed_singleton.preimage hG).measurableSet
  rw [← Measure.count_apply ((MeasurableSet.iUnion hf).inter hy), iUnion_inter,
    measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left) fun i => (hf i).inter hy]
  exact tsum_congr fun i => Measure.count_apply ((hf i).inter hy)

end Area

section CoverArea

variable {A B : Type*} [TopologicalSpace A] [PolishSpace A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] {p : A → B}

/-- The actual area measure of a covering, pulled back sheet by sheet. -/
noncomputable def coverArea (hp : IsCoveringMap p) (ν : Measure B) : Measure A :=
  (exists_area hp.continuous (fun x => by
    obtain ⟨U,hU,hx,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective x
    exact ⟨U,hU.mem_nhds hx,hi⟩) ν).choose

theorem coverArea_apply (hp : IsCoveringMap p) (ν : Measure B) {S : Set A}
    (hS : MeasurableSet S) :
    coverArea hp ν S = ∫⁻ y, ((S ∩ p ⁻¹' {y}).encard : ℝ≥0∞) ∂ν :=
  (exists_area hp.continuous (fun x => by
    obtain ⟨U,hU,hx,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective x
    exact ⟨U,hU.mem_nhds hx,hi⟩) ν).choose_spec S hS

omit [PolishSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space B] [MeasurableSpace B] [BorelSpace B] in
/-- Exact cardinality is preserved across actual connected base paths. -/
theorem constant_fiber_degree [PathConnectedSpace B] (hp : IsCoveringMap p)
    (b₀ : B) [Finite (p ⁻¹' {b₀})] (b : B) :
    (p ⁻¹' {b}).encard = (Nat.card (p ⁻¹' {b₀}) : ℕ∞) := by
  let e := GeneralMultibrot.ActualMonodromyQA.fiberTransport hp
    ⟦PathConnectedSpace.somePath b₀ b⟧
  rw [← Set.encard_congr e, Set.encard, ENat.card_eq_coe_natCard]

/-- Pushforward of actual sheet-by-sheet pullback area is exactly L times
base area. The integer L is the true fiber cardinality, not a bound on a
global iterate or a hypothesized measure identity. -/
theorem map_coverArea_eq_degree [PathConnectedSpace B] (hp : IsCoveringMap p)
    (ν : Measure B) (b₀ : B) [Finite (p ⁻¹' {b₀})] :
    Measure.map p (coverArea hp ν) =
      (Nat.card (p ⁻¹' {b₀}) : ℝ≥0∞) • ν := by
  ext S hS
  rw [Measure.map_apply hp.continuous.measurable hS,
    coverArea_apply hp ν (hS.preimage hp.continuous.measurable), smul_apply]
  have h : (fun y => ((p ⁻¹' S ∩ p ⁻¹' {y}).encard : ℝ≥0∞)) =
      S.indicator (fun _ => (Nat.card (p ⁻¹' {b₀}) : ℝ≥0∞)) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, inter_eq_right.mpr (preimage_mono (singleton_subset_iff.mpr hy)),
        constant_fiber_degree hp b₀ y]
      simp only [ENat.toENNReal_coe]
    · rw [indicator_of_notMem hy]
      have H : p ⁻¹' S ∩ p ⁻¹' {y} = (∅ : Set A) := by
        rw [← preimage_inter, disjoint_singleton_right.mpr hy |>.inter_eq, preimage_empty]
      simp [H]
  rw [h, lintegral_indicator_const hS]
  rfl

/-- The L²-energy of every actual pulled-back base density has exact
multiplicity L. This is the area identity before taking any extremum over
path metrics. -/
theorem pulled_density_area [PathConnectedSpace B] (hp : IsCoveringMap p)
    (ν : Measure B) (b₀ : B) [Finite (p ⁻¹' {b₀})]
    {ρ : B → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ x, (ρ (p x))^2 ∂coverArea hp ν =
      (Nat.card (p ⁻¹' {b₀}) : ℝ≥0∞) * ∫⁻ y, (ρ y)^2 ∂ν := by
  rw [← lintegral_map (hρ.pow_const 2) hp.continuous.measurable,
    map_coverArea_eq_degree hp ν b₀, lintegral_smul_measure]
  rfl

/-- Pullback area of an actual local inverse island with a given constant
sheet cardinality over its base region, derived by the measured fiber
formula. This handles individual peripheral components. -/
theorem component_area_eq (hp : IsCoveringMap p) (ν : Measure B)
    {S : Set A} {C : Set B} (hS : MeasurableSet S) (hC : MeasurableSet C)
    (hSC : MapsTo p S C) {k : ℕ}
    (hcard : ∀ y ∈ C, (S ∩ p ⁻¹' {y}).encard = (k : ℕ∞)) :
    coverArea hp ν S = (k : ℝ≥0∞) * ν C := by
  rw [coverArea_apply hp ν hS]
  have he : (fun y => ((S ∩ p ⁻¹' {y}).encard : ℝ≥0∞)) =
    C.indicator (fun _ => (k : ℝ≥0∞)) := by
    funext y
    by_cases hy : y ∈ C
    · rw [indicator_of_mem hy,hcard y hy]
      simp
    · rw [indicator_of_notMem hy]
      have hh : S ∩ p ⁻¹' {y} = (∅ : Set A) := eq_empty_of_forall_notMem fun x hx =>
        hy (show y ∈ C by rw [← hx.2]; exact hSC hx.1)
      simp [hh]
  rw [he, lintegral_indicator_const hC]

end CoverArea

section ActualFrameArea

open GeneralMultibrot.GaloisFrameCover

variable {E X : Type*} [TopologicalSpace E] [PolishSpace E]
    [TopologicalSpace X] [T2Space X] {p : E → X}

/-- The actual distinct-frame space is Polish: same-fiber equations are
closed and distinct-coordinate conditions are open in the finite product. -/
theorem frame_polish (hp : Continuous p) (n : ℕ) : PolishSpace (Frame p n) := by
  have hs : IsClosed {u : Fin (n+1) → E | ∀ i, p (u i) = p (u 0)} := by
    convert isClosed_iInter (fun i : Fin (n + 1) =>
      isClosed_eq (hp.comp (continuous_apply i)) (hp.comp (continuous_apply (0 : Fin (n+1))))) using 1
    ext u
    simp
  have ho : IsOpen {u : Fin (n+1) → E | Function.Injective u} := by
    let A (i j : Fin (n+1)) : Set (Fin (n+1) → E) := {u | i = j ∨ u i ≠ u j}
    have hEq : {u : Fin (n+1) → E | Function.Injective u} = ⋂ i, ⋂ j, A i j := by
      ext u
      simp only [mem_ofPred_eq, mem_iInter, A]
      constructor
      · intro h i j
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr fun h' => hij (h h')
      · intro h i j he
        exact (h i j).resolve_right (not_not_intro he)
    rw [hEq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · have hA : A i j = univ := by ext u; simp [A,hij]
      rw [hA]
      exact isOpen_univ
    · have hA : A i j = {u | u i = u j}ᶜ := by ext u; simp [A,hij]
      rw [hA]
      exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
  exact (ho.isGδ.inter hs.isGδ).polishSpace

/-- Path components of arbitrary actual covers over a locally path-connected
base are open, using a path-connected neighborhood inside a local inverse
chart. This proof does not rely on the compactification at branch points. -/
theorem cover_pathComponent_open {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [LocallyPathConnectedSpace B] {q : A → B}
    (hq : IsCoveringMap q) (a : A) : IsOpen (pathComponent a) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨H,hyH,hH⟩ := hq.isLocalHomeomorph y
  let V := pathComponentIn H.target (H y)
  have hV : IsOpen V := H.open_target.pathComponentIn _
  have hyV : H y ∈ V := mem_pathComponentIn_self (H.map_source hyH)
  have hsub : V ⊆ H.target := pathComponentIn_subset
  have hu : IsOpen (H.symm '' V) := H.symm.isOpen_image_of_subset_source hV hsub
  have hyu : y ∈ H.symm '' V := ⟨H y,hyV,H.left_inv hyH⟩
  have hconn : IsPathConnected (H.symm '' V) :=
    (isPathConnected_pathComponentIn (H.map_source hyH)).image' (H.continuousOn_symm.mono hsub)
  apply mem_of_superset (hu.mem_nhds hyu)
  intro z hz
  exact hy.trans (hconn.joinedIn y hyu z hz).joined

/-- The actual regular frame component is Polish, giving the measurable
structure needed for the unbranched Galois-cover area. -/
theorem regular_frame_component_polish [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) {n : ℕ} (a : Frame p n) :
    PolishSpace (pathComponent a) := by
  have : PolishSpace (Frame p n) := frame_polish hp.continuous n
  exact (cover_pathComponent_open (frame_isCoveringMap hp n) a).polishSpace

/-- Actual regular Galois cover degree times base area, with the true
monodromy cardinality as scalar. The frame-component topology and its
Polish property are derived; the Borel structures are explicit local
ones and no auxiliary measure on the frame space is assumed. -/
theorem actual_regular_frame_area [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (hp : IsCoveringMap p)
    {n : ℕ} {x : X} (a : frameProjection p n ⁻¹' {x})
    [Finite (p ⁻¹' {x})] (hc : Nat.card (p ⁻¹' {x}) = n+1) (ν : Measure X) :
    let G : pathComponent (a : Frame p n) → X := fun z => frameProjection p n z
    letI : PolishSpace (pathComponent (a : Frame p n)) := regular_frame_component_polish hp (a : Frame p n)
    letI : MeasurableSpace (pathComponent (a : Frame p n)) := borel _
    letI : BorelSpace (pathComponent (a : Frame p n)) := ⟨rfl⟩
    Measure.map G (coverArea (regular_frame_component_cover hp (a : Frame p n)) ν) =
      (Nat.card (GeneralMultibrot.ActualMonodromyQA.monodromyGroup hp x) : ℝ≥0∞) • ν := by
  let G : pathComponent (a : Frame p n) → X := fun z => frameProjection p n z
  let : PolishSpace (pathComponent (a : Frame p n)) := regular_frame_component_polish hp (a : Frame p n)
  let : MeasurableSpace (pathComponent (a : Frame p n)) := borel _
  let : BorelSpace (pathComponent (a : Frame p n)) := ⟨rfl⟩
  have : Finite (frameProjection p n ⁻¹' {x}) := Finite.of_equiv _ (frameFiberEquiv x).symm
  have : Finite (G ⁻¹' {x}) := Finite.of_equiv _ (regularComponentFiberEquiv a).symm
  have hdeg := (regular_component_projection_degree hp a hc).1
  exact hdeg ▸ map_coverArea_eq_degree (regular_frame_component_cover hp (a : Frame p n)) ν x

end ActualFrameArea

section ActualIslandArea

open GeneralMultibrot.GaloisFrameCover

variable {E X : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : E → X} {C : Set X}

/-- The physical island is the image in E of the actual path component
over the open base C. -/
def island (a : p ⁻¹' C) : Set E := Subtype.val '' pathComponent a

/-- Actual restriction of the covering projection to its island. -/
abbrev islandProjection (a : p ⁻¹' C) : pathComponent a → C :=
  fun z => ⟨p (z.1 : E),z.1.2⟩

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- Actual open island, not a formal sheet label. -/
theorem island_open (hp : IsCoveringMap p) (hC : IsOpen C) (a : p ⁻¹' C) :
    IsOpen (island a) := by
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  exact ((hC.preimage hp.continuous).isOpenEmbedding_subtypeVal.isOpenMap _)
    (cover_pathComponent_open (hp.restrictPreimage C) a)

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem island_cover (hp : IsCoveringMap p) (hC : IsOpen C) (a : p ⁻¹' C) :
    IsCoveringMap (islandProjection a) := by
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  exact component_isCoveringMap (hp.restrictPreimage C) a

/-- Physical points of an island over y are exactly the actual restricted
cover's fiber over y (subtype correspondence, not counting an image with
possible multiplicities). -/
def islandFiberEquiv (a : p ⁻¹' C) (y : C) :
    ↥(island a ∩ p ⁻¹' {(y : X)}) ≃ ↥(islandProjection a ⁻¹' {y}) where
  toFun z := by
    have hz : (z : E) ∈ p ⁻¹' C := by
      obtain ⟨w,hw,he⟩ := z.2.1
      exact he ▸ w.2
    let z' : p ⁻¹' C := ⟨z,hz⟩
    have hz' : z' ∈ pathComponent a := by
      obtain ⟨w,hw,he⟩ := z.2.1
      have hwz : z' = w := Subtype.ext he.symm
      rw [hwz]
      exact hw
    exact ⟨⟨z',hz'⟩,Subtype.ext z.2.2⟩
  invFun w := ⟨w.1.1,⟨⟨w.1.1,w.1.2,rfl⟩,congrArg Subtype.val w.2⟩⟩
  left_inv z := Subtype.ext rfl
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Derive a physical island's exact sheet-by-sheet mass solely from
connectedness of the base region and actual covering theory. -/
theorem actual_island_area (hp : IsCoveringMap p) (ν : Measure X)
    (hC : IsOpen C) (hpath : IsPathConnected C) (a : p ⁻¹' C)
    (y₀ : C) [Finite (p ⁻¹' {(y₀ : X)})] :
    coverArea hp ν (island a) =
      (Nat.card ↥(island a ∩ p ⁻¹' {(y₀ : X)}) : ℝ≥0∞) * ν C := by
  have : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.mp hpath
  have : Finite ↥(island a ∩ p ⁻¹' {(y₀ : X)}) := Finite.of_injective
    (fun z => (⟨(z : E),z.2.2⟩ : p ⁻¹' {(y₀ : X)}))
    (fun _ _ h => Subtype.ext (congrArg (fun w : p ⁻¹' {(y₀ : X)} => (w : E)) h))
  have : Finite (islandProjection a ⁻¹' {y₀}) :=
    Finite.of_equiv _ (islandFiberEquiv a y₀)
  have hmaps : MapsTo p (island a) C := by
    rintro z ⟨w,hw,rfl⟩
    exact w.2
  apply component_area_eq hp ν (island_open hp hC a).measurableSet hC.measurableSet hmaps
  intro y hy
  rw [Set.encard_congr (islandFiberEquiv a ⟨y,hy⟩), constant_fiber_degree (island_cover hp hC a) y₀,
    Nat.card_congr (islandFiberEquiv a y₀)]

end ActualIslandArea

end GeneralMultibrot.GaloisMeasure
