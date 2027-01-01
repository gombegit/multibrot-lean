/-
Private general-degree Multibrot actual puncture component selection.
Every connected component of an actual finite cover of a punctured disk
is indexed by the path-connectedness quotient of its single physical
fiber. No end is omitted. Its power chart and ramification degree come
from CyclicPunctureFilling; then all such ends fit the checked actual
global gluing and atlas construction.
-/
module
public import GeneralMultibrot.GaloisCompletionAtlas
public import GeneralMultibrot.GaloisMeasure

@[expose] public section

open Set Filter Topology Complex Function
open scoped BigOperators

noncomputable section
namespace GeneralMultibrot.PunctureComponentSelection
open GeneralMultibrot.CyclicPunctureFilling
open GeneralMultibrot.GaloisCompletionTopology
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.GaloisMeasure

variable {E : Type*} [TopologicalSpace E] {g : E → punctDisk}

/-- A punctured disk is path connected because its normalized universal
half-plane cover is surjective. -/
lemma punctDisk_pathConnected : PathConnectedSpace punctDisk := by
  have hne : leftHalf.Nonempty := ⟨-1,by norm_num [leftHalf]⟩
  have : PathConnectedSpace leftHalf :=
    isPathConnected_iff_pathConnectedSpace.mp (leftHalf_convex.isPathConnected hne)
  exact halfExp_surjective.pathConnectedSpace halfExp_cover.continuous

lemma punctDisk_open : IsOpen punctDisk :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Each end is a class of actual physical sheets joined in the source
punctured covering, not an arbitrary label. -/
def endSetoid (g : E → punctDisk) (z₀ : leftHalf) :
    Setoid (g ⁻¹' {halfExp z₀}) where
  r a b := Joined (a : E) (b : E)
  iseqv := ⟨fun _ => Joined.refl _,fun h => h.symm,fun h k => h.trans k⟩

abbrev EndIndex (g : E → punctDisk) (z₀ : leftHalf) :=
  Quotient (endSetoid g z₀)

variable (g) (z₀ : leftHalf)

def endComponent (i : EndIndex g z₀) : Set E := pathComponent (i.out : E)

lemma endComponent_nonempty (i : EndIndex g z₀) : (endComponent g z₀ i).Nonempty :=
  ⟨i.out, mem_pathComponent_self _⟩

/-- Distinct physical end classes give disjoint source components. -/
theorem endComponent_disjoint : Pairwise (fun i j : EndIndex g z₀ =>
    Disjoint (endComponent g z₀ i) (endComponent g z₀ j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have H : Joined (i.out : E) (j.out : E) := hx.trans hy.symm
  exact hij (Quotient.out_equiv_out.mp H)

/-- All points of the old cover belong to one of these components.
This is derived by lifting a path to the specified physical base fiber. -/
theorem endComponent_cover (hg : IsCoveringMap g) :
    ⋃ i : EndIndex g z₀, endComponent g z₀ i = univ := by
  have : PathConnectedSpace punctDisk := punctDisk_pathConnected
  apply subset_antisymm (subset_univ _)
  intro e _
  let γ := PathConnectedSpace.somePath (g e) (halfExp z₀)
  let η := hg.liftPath γ.toContinuousMap e γ.source
  have hη0 : η 0 = e := hg.liftPath_zero γ.toContinuousMap e γ.source
  have hη1 : g (η 1) = halfExp z₀ := by
    simpa using congrFun (hg.liftPath_lifts γ.toContinuousMap e γ.source) 1
  let a : g ⁻¹' {halfExp z₀} := ⟨η 1,hη1⟩
  let i : EndIndex g z₀ := ⟦a⟧
  have hjoin : Joined e (a : E) := ⟨⟨η,hη0,rfl⟩⟩
  have H : (endSetoid g z₀).r i.out a := Quotient.exact (show
    Quotient.mk (endSetoid g z₀) i.out = Quotient.mk (endSetoid g z₀) a from Quotient.out_eq i)
  exact mem_iUnion.mpr ⟨i,H.trans hjoin.symm⟩

lemma endComponent_open (hg : IsCoveringMap g) (i : EndIndex g z₀) :
    IsOpen (endComponent g z₀ i) := by
  have : LocallyPathConnectedSpace punctDisk := punctDisk_open.locallyPathConnectedSpace
  exact cover_pathComponent_open hg _

/-- The actual covering restricted to an individual physical end
component. -/
abbrev endProjection (i : EndIndex g z₀) : endComponent g z₀ i → punctDisk :=
  fun x => g x

lemma endProjection_cover (hg : IsCoveringMap g) (i : EndIndex g z₀) :
    IsCoveringMap (endProjection g z₀ i) := by
  have : LocallyPathConnectedSpace punctDisk := punctDisk_open.locallyPathConnectedSpace
  exact component_isCoveringMap hg _

/-- The local cyclic model is derived separately for every actual end.
Its ramification degree is the true restricted fiber cardinality. -/
theorem end_power_chart (hg : IsCoveringMap g)
    [Finite (g ⁻¹' {halfExp z₀})] (i : EndIndex g z₀) :
    ∃ r : ℕ, 0 < r ∧ Nat.card (endProjection g z₀ i ⁻¹' {halfExp z₀}) = r ∧
      ∃ ψ : punctDisk ≃ₜ endComponent g z₀ i,
      ∀ w : punctDisk, (g (ψ w) : ℂ) = (w : ℂ)^r := by
  have : PathConnectedSpace (endComponent g z₀ i) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  have : Finite (endProjection g z₀ i ⁻¹' {halfExp z₀}) := Finite.of_injective
    (fun x => (⟨(x.1 : E),x.2⟩ : g ⁻¹' {halfExp z₀}))
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun a : g ⁻¹' {halfExp z₀} => (a : E)) h)))
  let e₀ : endComponent g z₀ i := ⟨i.out,mem_pathComponent_self _⟩
  exact connected_puncture_power_model (endProjection_cover g z₀ hg i) z₀ e₀ i.out.2

/-- Complete disjoint finite end collection and every actual power chart.
This instantiates PunctureCollars, not merely existence of one local end
chart. -/
theorem all_end_charts (hg : IsCoveringMap g)
    [Finite (g ⁻¹' {halfExp z₀})] :
    ∃ D : PunctureCollars E (EndIndex g z₀),
      (∀ i, D.U i = endComponent g z₀ i) ∧
      (⋃ i, D.U i) = univ ∧
      ∃ P : PowerProjection D, (∀ e, P.p e = g e) ∧
        (∀ i, P.b i = 0) ∧
        (∀ i, P.order i = Nat.card (endProjection g z₀ i ⁻¹' {halfExp z₀})) := by
  classical
  choose r hr hc ψ hψ using (fun i => end_power_chart g z₀ hg i)
  let D : PunctureCollars E (EndIndex g z₀) :=
    ⟨endComponent g z₀,endComponent_open g z₀ hg,endComponent_disjoint g z₀,ψ⟩
  refine ⟨D,fun _ => rfl,endComponent_cover g z₀ hg,?_⟩
  let P : PowerProjection D := {
    p := fun e => g e
    cont := continuous_subtype_val.comp hg.continuous
    b := fun _ => 0
    R := fun _ => 1
    Rpos := fun _ => zero_lt_one
    order := r
    order_pos := hr
    avoids := fun e _ => norm_pos_iff.mp (g e).2.1
    local_power := by intro i w; simpa [D] using hψ i w
  }
  exact ⟨P,fun _ => rfl,fun _ => rfl,fun i => (hc i).symm⟩

/-- Finitely many ends: the indexing quotient is a quotient of the actual
finite fiber. -/
theorem endIndex_finite [Finite (g ⁻¹' {halfExp z₀})] :
    Finite (EndIndex g z₀) :=
  Finite.of_surjective (Quotient.mk (endSetoid g z₀)) Quotient.mk_surjective

/-- True local end fiber identified with its exact quotient class. -/
def endFiberEquiv (i : EndIndex g z₀) :
    (endProjection g z₀ i ⁻¹' {halfExp z₀}) ≃
      {a : g ⁻¹' {halfExp z₀} // Quotient.mk (endSetoid g z₀) a = i} where
  toFun x := by
    let a : g ⁻¹' {halfExp z₀} := ⟨x.1,x.2⟩
    have H : (endSetoid g z₀).r a i.out := x.1.2.symm
    exact ⟨a,(Quotient.sound H).trans (Quotient.out_eq i)⟩
  invFun a := by
    have h : Quotient.mk (endSetoid g z₀) i.out = Quotient.mk (endSetoid g z₀) a.1 :=
      (Quotient.out_eq i).trans a.2.symm
    have H : (endSetoid g z₀).r i.out a.1 := Quotient.exact h
    exact ⟨⟨a.1,H⟩,a.1.2⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv a := Subtype.ext (Subtype.ext rfl)

/-- Actual sheet partition: summing the end ramification degrees gives
the entire original covering degree, with no missing or duplicated
puncture ends. -/
theorem end_degrees_sum [Finite (g ⁻¹' {halfExp z₀})] :
    letI : Finite (EndIndex g z₀) := endIndex_finite g z₀
    letI := Fintype.ofFinite (EndIndex g z₀)
    ∑ i : EndIndex g z₀, Nat.card (endProjection g z₀ i ⁻¹' {halfExp z₀}) =
      Nat.card (g ⁻¹' {halfExp z₀}) := by
  classical
  have : Finite (EndIndex g z₀) := endIndex_finite g z₀
  let : Fintype (EndIndex g z₀) := Fintype.ofFinite _
  let : Fintype (g ⁻¹' {halfExp z₀}) := Fintype.ofFinite _
  let : ∀ i : EndIndex g z₀, Fintype {a : g ⁻¹' {halfExp z₀} //
      Quotient.mk (endSetoid g z₀) a = i} := fun _ => Fintype.ofFinite _
  let e : (Σ i : EndIndex g z₀, {a : g ⁻¹' {halfExp z₀} //
      Quotient.mk (endSetoid g z₀) a = i}) ≃ (g ⁻¹' {halfExp z₀}) := {
    toFun a := a.2.1
    invFun a := ⟨Quotient.mk (endSetoid g z₀) a,⟨a,rfl⟩⟩
    left_inv a := by rcases a with ⟨i,⟨a,ha⟩⟩; subst i; rfl
    right_inv _ := rfl }
  calc
    _ = ∑ i : EndIndex g z₀, Fintype.card {a : g ⁻¹' {halfExp z₀} //
        Quotient.mk (endSetoid g z₀) a = i} := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.card_congr (endFiberEquiv g z₀ i),Nat.card_eq_fintype_card]
    _ = _ := by rw [← Fintype.card_sigma,Fintype.card_congr e,← Nat.card_eq_fintype_card]

end GeneralMultibrot.PunctureComponentSelection
