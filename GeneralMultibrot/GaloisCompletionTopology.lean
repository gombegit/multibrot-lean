/-
Private general-degree Multibrot actual Galois completion.
The local connected cyclic power chart is derived in CyclicPunctureFilling.
This file attaches one point at each disjoint physical punctured-disk
collar and constructs the actual topology by its open-coordinate sets.
The filled projection is continuous and the glued space Hausdorff when
the covering projection and collar power models are given.
-/
module
public import GeneralMultibrot.CyclicPunctureFilling

@[expose] public section

open Set Filter Topology Complex

noncomputable section
namespace GeneralMultibrot.GaloisCompletionTopology
open GeneralMultibrot.CyclicPunctureFilling

variable {E J : Type*} [TopologicalSpace E]

/-- Actual disjoint open punctured-disk components of an unbranched
covering. Their local power charts can be produced by the checked cyclic
puncture theorem. -/
structure PunctureCollars (E J : Type*) [TopologicalSpace E] where
  U : J → Set E
  opened : ∀ i, IsOpen (U i)
  disjoint : Pairwise (fun i j => Disjoint (U i) (U j))
  chart : ∀ i, punctDisk ≃ₜ U i

/-- One new point at each collar end; the type remembers the chosen
physical collar data. Its topology is not the original sum topology. -/
structure Filled (D : PunctureCollars E J) where
  val : E ⊕ J

variable (D : PunctureCollars E J)

def old (e : E) : Filled D := ⟨Sum.inl e⟩

def added (i : J) : Filled D := ⟨Sum.inr i⟩

lemma old_injective : Function.Injective (old D) := fun _ _ h =>
  Sum.inl.inj (congrArg Filled.val h)

lemma added_injective : Function.Injective (added D) := fun _ _ h =>
  Sum.inr.inj (congrArg Filled.val h)

lemma old_ne_added (e : E) (i : J) : old D e ≠ added D i := by
  intro h
  have he : (Sum.inl e : E ⊕ J) = Sum.inr i := congrArg Filled.val h
  cases he

/-- The actual full disk parametrization after adjoining the center. -/
def attachChart (i : J) (z : unitDisk) : Filled D :=
  if hz : (z : ℂ) = 0 then added D i else
    old D ((D.chart i ⟨z,norm_pos_iff.mpr hz,z.2⟩) : E)

@[simp] theorem attachChart_zero (i : J) : attachChart D i diskZero = added D i := by
  simp [attachChart,diskZero]

lemma attachChart_punct (i : J) (z : punctDisk) :
    attachChart D i (punctInclusion z) = old D (D.chart i z) := by
  have hz : (z : ℂ) ≠ 0 := norm_pos_iff.mp z.2.1
  simp [attachChart,punctInclusion,hz]

lemma attachChart_of_ne_zero (i : J) (z : unitDisk) (hz : (z : ℂ) ≠ 0) :
    attachChart D i z = old D ((D.chart i ⟨z,norm_pos_iff.mpr hz,z.2⟩) : E) := by
  simp [attachChart,hz]

theorem attachChart_injective (i : J) : Function.Injective (attachChart D i) := by
  intro x y h
  by_cases hx : (x : ℂ) = 0 <;> by_cases hy : (y : ℂ) = 0
  · exact Subtype.ext (hx.trans hy.symm)
  · simp only [attachChart,hx,hy,dite_true,dite_false] at h
    exact False.elim (old_ne_added D _ _ h.symm)
  · simp only [attachChart,hx,hy,dite_true,dite_false] at h
    exact False.elim (old_ne_added D _ _ h)
  · simp only [attachChart,hx,hy,dite_false] at h
    exact Subtype.ext (congrArg (fun z : punctDisk => (z : ℂ)) ((D.chart i).injective
      (Subtype.ext (old_injective D h))))

theorem attachChart_range (i : J) :
    Set.range (attachChart D i) = old D '' D.U i ∪ {added D i} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : (x : ℂ) = 0
    · exact Or.inr (by simp [attachChart,hx])
    · rw [attachChart_of_ne_zero D i x hx]
      exact Or.inl ⟨_,(D.chart i ⟨x,norm_pos_iff.mpr hx,x.2⟩).2,rfl⟩
  · rintro (⟨e,he,rfl⟩ | hz)
    · obtain ⟨x,hx⟩ := (D.chart i).surjective ⟨e,he⟩
      exact ⟨punctInclusion x,(attachChart_punct D i x).trans (congrArg (fun u : D.U i => old D u) hx)⟩
    · exact ⟨diskZero,(attachChart_zero D i).trans (mem_singleton_iff.mp hz).symm⟩

theorem attachChart_range_disjoint {i j : J} (hij : i ≠ j) :
    Disjoint (Set.range (attachChart D i)) (Set.range (attachChart D j)) := by
  rw [attachChart_range,attachChart_range]
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  rcases hz with ⟨e,he,rfl⟩ | rfl
  · rcases hz' with ⟨e',he',heq⟩ | heq
    · exact (Set.disjoint_left.mp (D.disjoint hij)) he (old_injective D heq ▸ he')
    · exact old_ne_added D e j heq
  · rcases hz' with ⟨e',he',heq⟩ | heq
    · exact old_ne_added D e' i heq
    · exact hij (added_injective D heq)

instance filledTopology : TopologicalSpace (Filled D) where
  IsOpen s := IsOpen (old D ⁻¹' s) ∧ ∀ i, IsOpen (attachChart D i ⁻¹' s)
  isOpen_univ := by simp
  isOpen_inter := by
    intro s t hs ht
    exact ⟨hs.1.inter ht.1,fun i => (hs.2 i).inter (ht.2 i)⟩
  isOpen_sUnion := by
    intro s hs
    refine ⟨?_,fun i => ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun t ht => (hs t ht).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun t ht => (hs t ht).2 i

lemma filled_open_iff (S : Set (Filled D)) :
    IsOpen S ↔ IsOpen (old D ⁻¹' S) ∧ ∀ i, IsOpen (attachChart D i ⁻¹' S) := Iff.rfl

theorem old_continuous : Continuous (old D) :=
  continuous_def.mpr fun _ hS => hS.1

theorem attachChart_continuous (i : J) : Continuous (attachChart D i) :=
  continuous_def.mpr fun _ hS => hS.2 i

theorem old_isOpenMap : IsOpenMap (old D) := by
  intro S hS
  refine (filled_open_iff D _).mpr ⟨?_,fun i => ?_⟩
  · rw [preimage_image_eq _ (old_injective D)]
    exact hS
  · let T : Set punctDisk := (D.chart i) ⁻¹' (Subtype.val ⁻¹' S)
    have hT : IsOpen T := (hS.preimage continuous_subtype_val).preimage (D.chart i).continuous
    have hEq : attachChart D i ⁻¹' (old D '' S) = punctInclusion '' T := by
      ext z
      constructor
      · rintro ⟨e,he,heq⟩
        by_cases hz : (z : ℂ) = 0
        · exact False.elim (old_ne_added D e i (by simpa [attachChart,hz] using heq))
        · have h' := old_injective D (heq.trans (attachChart_of_ne_zero D i z hz))
          refine ⟨⟨z,norm_pos_iff.mpr hz,z.2⟩, ?_, Subtype.ext rfl⟩
          change (D.chart i ⟨z,norm_pos_iff.mpr hz,z.2⟩ : E) ∈ S
          rwa [← h']
      · rintro ⟨x,hx,rfl⟩
        exact ⟨D.chart i x,hx,(attachChart_punct D i x).symm⟩
    rw [hEq]
    exact punctInclusion_openEmbedding.isOpenMap _ hT

theorem old_openEmbedding : IsOpenEmbedding (old D) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (old_continuous D) (old_injective D) (old_isOpenMap D)

theorem attachChart_isOpenMap (i : J) : IsOpenMap (attachChart D i) := by
  intro S hS
  refine (filled_open_iff D _).mpr ⟨?_,fun j => ?_⟩
  · let T : Set punctDisk := punctInclusion ⁻¹' S
    have hT : IsOpen T := hS.preimage punctInclusion_openEmbedding.continuous
    have hEq : old D ⁻¹' (attachChart D i '' S) =
        Subtype.val '' ((D.chart i) '' T) := by
      ext e
      constructor
      · rintro ⟨z,hz,heq⟩
        by_cases hz0 : (z : ℂ) = 0
        · exact False.elim (old_ne_added D e i (by simpa [attachChart,hz0] using heq.symm))
        · let x : punctDisk := ⟨z,norm_pos_iff.mpr hz0,z.2⟩
          have e' : e = (D.chart i x : E) :=
            (old_injective D (heq.symm.trans (attachChart_of_ne_zero D i z hz0)))
          exact ⟨D.chart i x,⟨x,hz,rfl⟩,e'.symm⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨punctInclusion x,hx,attachChart_punct D i x⟩
    rw [hEq]
    exact (D.opened i).isOpenEmbedding_subtypeVal.isOpenMap _
      ((D.chart i).isOpenMap _ hT)
  · by_cases hij : j = i
    · subst j
      rw [preimage_image_eq _ (attachChart_injective D i)]
      exact hS
    · have hEq : attachChart D j ⁻¹' (attachChart D i '' S) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro z ⟨x,hx,heq⟩
        exact (Set.disjoint_left.mp (attachChart_range_disjoint D hij)) ⟨z,rfl⟩ ⟨x,heq⟩
      rw [hEq]
      exact isOpen_empty

theorem attachChart_openEmbedding (i : J) : IsOpenEmbedding (attachChart D i) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (attachChart_continuous D i) (attachChart_injective D i) (attachChart_isOpenMap D i)

theorem covered_by_old_and_charts :
    Set.range (old D) ∪ ⋃ i, Set.range (attachChart D i) = univ := by
  apply subset_antisymm (subset_univ _)
  intro z _
  rcases z with ⟨e | i⟩
  · exact Or.inl ⟨e,rfl⟩
  · exact Or.inr (mem_iUnion.mpr ⟨i,⟨diskZero,attachChart_zero D i⟩⟩)

/-- The glued surface is second countable when the old one is and only
countably many punctures are filled (in particular for a finite cover
over finitely many branch values). This follows from the actual open
quotient of the disjoint union of our charts. -/
theorem filled_secondCountable [SecondCountableTopology E] [Countable J] :
    SecondCountableTopology (Filled D) := by
  let F : E ⊕ (Σ _ : J, unitDisk) → Filled D :=
    Sum.elim (old D) (fun a => attachChart D a.1 a.2)
  have hc : Continuous F := continuous_sum_dom.mpr ⟨old_continuous D,
    continuous_sigma fun i => attachChart_continuous D i⟩
  have ho : IsOpenMap F := isOpenMap_sumElim.mpr ⟨old_isOpenMap D,
    isOpenMap_sigma.mpr fun i => attachChart_isOpenMap D i⟩
  have hs : Function.Surjective F := by
    intro z
    rcases z with ⟨e | i⟩
    · exact ⟨Sum.inl e,rfl⟩
    · exact ⟨Sum.inr ⟨i,diskZero⟩, attachChart_zero D i⟩
  exact (⟨hs,hc,ho⟩ : IsOpenQuotientMap F).secondCountableTopology

/-- Actual local projection power law on each punctured collar. Different
ends can lie over the same branch value, as in a regular Galois cover.
The old domain contains no branch values. -/
structure PowerProjection (D : PunctureCollars E J) where
  p : E → ℂ
  cont : Continuous p
  b : J → ℂ
  R : J → ℝ
  Rpos : ∀ i, 0 < R i
  order : J → ℕ
  order_pos : ∀ i, 0 < order i
  avoids : ∀ e i, p e ≠ b i
  local_power : ∀ i (z : punctDisk), p (D.chart i z) =
    b i + (R i : ℂ) * (z : ℂ)^(order i)

variable (P : PowerProjection D)

/-- The global filled map agrees with the old projection and maps each
new center to the corresponding actual branch value. -/
def filledProjection (z : Filled D) : ℂ := Sum.elim P.p P.b z.val

@[simp] lemma filledProjection_old (e : E) : filledProjection D P (old D e) = P.p e := rfl

@[simp] lemma filledProjection_added (i : J) : filledProjection D P (added D i) = P.b i := rfl

/-- Actual full disk chart has the holomorphic degree-r power formula. -/
theorem filledProjection_chart (i : J) (z : unitDisk) :
    filledProjection D P (attachChart D i z) =
      P.b i + (P.R i : ℂ) * (z : ℂ)^(P.order i) := by
  by_cases hz : (z : ℂ) = 0
  · simp [attachChart,hz,zero_pow (P.order_pos i).ne']
  · rw [attachChart_of_ne_zero D i z hz,filledProjection_old]
    exact P.local_power i ⟨z,norm_pos_iff.mpr hz,z.2⟩

/-- Continuity of the globally glued projection, using its exact local
power formula at every center rather than an extension assumption. -/
theorem filledProjection_continuous : Continuous (filledProjection D P) := by
  apply continuous_def.mpr
  intro S hS
  refine (filled_open_iff D _).mpr ⟨hS.preimage P.cont,fun i => ?_⟩
  have hEq : filledProjection D P ∘ attachChart D i = fun z : unitDisk =>
    P.b i + (P.R i : ℂ) * (z : ℂ)^(P.order i) := funext (filledProjection_chart D P i)
  rw [← preimage_comp, hEq]
  exact hS.preimage (by fun_prop)

include P in
/-- The actual glued surface is Hausdorff. Old/new separation uses their
different actual projected values; new/new separation uses disjoint real
collars even if two ends have the same branch value. -/
theorem filled_t2 [T2Space E] : T2Space (Filled D) := by
  refine ⟨?_⟩
  intro x y hxy
  rcases x with ⟨e | i⟩ <;> rcases y with ⟨e' | j⟩
  · have hh : e ≠ e' := fun h => hxy (congrArg (old D) h)
    obtain ⟨U,V,hU,hV,he,he',hdis⟩ := t2_separation hh
    refine ⟨old D '' U,old D '' V,old_isOpenMap D _ hU,old_isOpenMap D _ hV,
      ⟨e,he,rfl⟩,⟨e',he',rfl⟩,?_⟩
    exact disjoint_image_iff (old_injective D) |>.2 hdis
  · obtain ⟨U,V,hU,hV,he,he',hdis⟩ := t2_separation (P.avoids e j)
    have hc := filledProjection_continuous D P
    refine ⟨filledProjection D P ⁻¹' U,filledProjection D P ⁻¹' V,
      hU.preimage hc,hV.preimage hc,he,he',?_⟩
    exact hdis.preimage _
  · obtain ⟨U,V,hU,hV,he,he',hdis⟩ := t2_separation (P.avoids e' i).symm
    have hc := filledProjection_continuous D P
    refine ⟨filledProjection D P ⁻¹' U,filledProjection D P ⁻¹' V,
      hU.preimage hc,hV.preimage hc,he,he',?_⟩
    exact hdis.preimage _
  · have hij : i ≠ j := fun h => hxy (congrArg (added D) h)
    refine ⟨Set.range (attachChart D i),Set.range (attachChart D j),
      (attachChart_openEmbedding D i).isOpen_range,(attachChart_openEmbedding D j).isOpen_range,
      ⟨diskZero,attachChart_zero D i⟩,⟨diskZero,attachChart_zero D j⟩,
      attachChart_range_disjoint D hij⟩

end GeneralMultibrot.GaloisCompletionTopology
