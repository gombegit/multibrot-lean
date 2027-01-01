/-
Ordinary full parameter fibers of the Multibrot set. Definitions follow
Schleicher, On Fibers and Local Connectivity of Mandelbrot and Multibrot
Sets (1999), §3, Definitions 3.1–3.2, using the actual physical exterior
chart and roots of unity as rational external phases. Both common-landing
ray pairs and interior-component crosscuts are included.

The present module proves definitional/topological facts only. In
particular it does not identify this fiber with the stronger all-finite-
physical-cut equivalence used by the existing LC dispatcher, and does
not assert global singleton fibers.
-/
module
public import GeneralMultibrot.PreperiodicParameterLanding

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.CutTopology

namespace GeneralMultibrot.FullParameterFiber

/-- A rational external phase is a unit complex root of unity. -/
def RationalLanded {d : ℕ} (E : ExteriorData d) (u z : ℂ) : Prop :=
  (∃ q : ℕ, 0 < q ∧ u ^ q = 1) ∧ ‖u‖ = 1 ∧
    Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 z)

/-- A simple arc between distinct boundary points of one true connected
component of the interior, with its open arc inside that component. -/
def InteriorCrosscut (d : ℕ) (r s : ℂ) (A : Set ℂ) : Prop :=
  ∃ U : Set ℂ, (∃ w∈interior (multibrotSet d),
    U = connectedComponentIn (interior (multibrotSet d)) w) ∧
    r ∈ frontier U ∧ s ∈ frontier U ∧ r ≠ s ∧
    ∃ γ : ℝ → ℂ,
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ 0 = r ∧ γ 1 = s ∧ MapsTo γ (Ioo 0 1) U ∧
      A = γ '' Icc 0 1

/-- Ordinary full separation lines: two distinct rational rays which
land together, or land at two ends of an interior-component crosscut. -/
def SeparationLine {d : ℕ} (E : ExteriorData d) (L : Set ℂ) : Prop :=
  ∃ u v r s : ℂ, u ≠ v ∧ RationalLanded E u r ∧ RationalLanded E v s ∧
    ((r = s ∧ L = closedRay E u r ∪ closedRay E v s) ∨
      ∃ A : Set ℂ, InteriorCrosscut d r s A ∧
        L = (closedRay E u r ∪ closedRay E v s) ∪ A)

/-- The ordinary separation-line relation uses components of the
physical complement, requiring the line to avoid both parameters. -/
def Separated {d : ℕ} (E : ExteriorData d) (c c' : ℂ) : Prop :=
  ∃ L : Set ℂ, SeparationLine E L ∧ c ∉ L ∧ c' ∉ L ∧
    c' ∉ connectedComponentIn Lᶜ c

/-- Actual full parameter fiber, not merely the common-landing-ray-pair
fiber. The exterior chart will be chosen canonically in global statements. -/
def fullFiber {d : ℕ} (E : ExteriorData d) (c : ℂ) : Set ℂ :=
  {c' | c' ∈ multibrotSet d ∧ ¬ Separated E c c'}

/-- Canonical physical full fiber in degree at least two. -/
def canonicalFullFiber (d : ℕ) (hd : 2 ≤ d) (c : ℂ) : Set ℂ :=
  fullFiber (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData d hd) c

theorem interiorCrosscut_compact {d : ℕ} {r s : ℂ} {A : Set ℂ}
    (h : InteriorCrosscut d r s A) : IsCompact A := by
  obtain ⟨_, _, _, _, _, γ, hγ, _, _, _, _, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn hγ

theorem interiorCrosscut_subset_multibrot {d : ℕ} {r s : ℂ} {A : Set ℂ}
    (h : InteriorCrosscut d r s A) : A ⊆ multibrotSet d := by
  obtain ⟨U,hU,hr,hs,_,γ,_,_,h0,h1,hMap,rfl⟩ := h
  have hSub : U⊆multibrotSet d := by
    obtain ⟨w,_,rfl⟩ := hU
    exact (connectedComponentIn_subset _ _).trans interior_subset
  have hcl : closure U ⊆ multibrotSet d :=
    closure_minimal hSub (isClosed_multibrotSet d)
  rintro z ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with ht0|ht0
  · rw [← ht0, h0]
    exact hcl (frontier_subset_closure hr)
  · rcases ht.2.eq_or_lt with ht1|ht1
    · rw [ht1, h1]
      exact hcl (frontier_subset_closure hs)
    · exact hSub (hMap ⟨ht0,ht1⟩)

theorem separationLine_closed {d : ℕ} (hd : 2 ≤ d)
    {E : ExteriorData d} {L : Set ℂ} (h : SeparationLine E L) : IsClosed L := by
  obtain ⟨u,v,r,s,_,hu,hv,h⟩ := h
  have hR := (isClosed_closedRay hd E hu.2.1 hu.2.2).union
    (isClosed_closedRay hd E hv.2.1 hv.2.2)
  rcases h with ⟨_,rfl⟩|⟨A,hA,rfl⟩
  · exact hR
  · exact hR.union (interiorCrosscut_compact hA).isClosed

theorem separationLine_rationalPair {d : ℕ} {E : ExteriorData d}
    {u v r : ℂ} (hne : u ≠ v) (hu : RationalLanded E u r)
    (hv : RationalLanded E v r) :
    SeparationLine E (closedRay E u r ∪ closedRay E v r) :=
  ⟨u,v,r,r,hne,hu,hv,Or.inl ⟨rfl,rfl⟩⟩

theorem separationLine_crosscut {d : ℕ} {E : ExteriorData d}
    {u v r s : ℂ} {A : Set ℂ} (hne : u ≠ v)
    (hu : RationalLanded E u r) (hv : RationalLanded E v s)
    (hA : InteriorCrosscut d r s A) :
    SeparationLine E ((closedRay E u r ∪ closedRay E v s) ∪ A) :=
  ⟨u,v,r,s,hne,hu,hv,Or.inr ⟨A,hA,rfl⟩⟩

theorem separated_symm {d : ℕ} {E : ExteriorData d} {c c' : ℂ}
    (h : Separated E c c') : Separated E c' c := by
  obtain ⟨L,hL,hc,hc',h⟩ := h
  refine ⟨L,hL,hc',hc,?_⟩
  intro h'
  apply h
  rw [← connectedComponentIn_eq h']
  exact mem_connectedComponentIn hc'

theorem not_separated_self {d : ℕ} (E : ExteriorData d) (c : ℂ) :
    ¬ Separated E c c := by
  rintro ⟨L,_,hc,_,h⟩
  exact h (mem_connectedComponentIn hc)

theorem mem_fullFiber_self {d : ℕ} {E : ExteriorData d} {c : ℂ}
    (hc : c ∈ multibrotSet d) : c ∈ fullFiber E c :=
  ⟨hc,not_separated_self E c⟩

theorem fullFiber_mem_symm {d : ℕ} {E : ExteriorData d} {c c' : ℂ}
    (hc : c ∈ multibrotSet d) (h : c' ∈ fullFiber E c) :
    c ∈ fullFiber E c' :=
  ⟨hc,fun hs => h.2 (separated_symm hs)⟩

/-- Every genuine full fiber equals the intersection of the closed sides
of all actual separation lines avoiding the base point. -/
theorem fullFiber_eq_closedCutFiber {d : ℕ} (E : ExteriorData d) (c : ℂ) :
    fullFiber E c =
      closedCutFiber (multibrotSet d) {L | SeparationLine E L ∧ c ∉ L} c := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,mem_iInter₂.2 fun L hL => ?_⟩
    by_cases hxL : x ∈ L
    · exact Or.inr hxL
    · exact Or.inl (by
        by_contra h
        exact hx.2 ⟨L,hL.1,hL.2,hxL,h⟩)
  · rintro ⟨hx,hSide⟩
    refine ⟨hx,?_⟩
    rintro ⟨L,hL,hcL,hxL,hComp⟩
    rcases mem_iInter₂.1 hSide L ⟨hL,hcL⟩ with h|h
    · exact hComp h
    · exact hxL h

theorem fullFiber_closed {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d) (c : ℂ) :
    IsClosed (fullFiber E c) := by
  rw [fullFiber_eq_closedCutFiber]
  exact (isClosed_multibrotSet d).inter (isClosed_biInter fun L hL =>
    isClosed_side (separationLine_closed hd hL.1) c)

theorem fullFiber_compact {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d) (c : ℂ) :
    IsCompact (fullFiber E c) :=
  (isCompact_multibrotSet_of_two_le hd).of_isClosed_subset
    (fullFiber_closed hd E c) (fun _ hx => hx.1)

/-- Comparison with the same-landing cuts of the existing rational
fiber, for genuine ray pairs (two different phases). No reverse
inclusion is claimed; it would fail in the interior. -/
theorem fullFiber_mem_distinct_rational_side {d : ℕ}
    {E : ExteriorData d} {c x u v r : ℂ}
    (hx : x ∈ fullFiber E c) (hne : u ≠ v)
    (hu : RationalLanded E u r) (hv : RationalLanded E v r)
    (hc : c ∉ closedRay E u r ∪ closedRay E v r) :
    x ∈ side (closedRay E u r ∪ closedRay E v r) c := by
  rw [fullFiber_eq_closedCutFiber] at hx
  exact mem_iInter₂.1 hx.2 _ ⟨separationLine_rationalPair hne hu hv,hc⟩

theorem fullFiber_eq_singleton_iff {d : ℕ} (E : ExteriorData d)
    {c : ℂ} (hc : c ∈ multibrotSet d) :
    fullFiber E c = {c} ↔
      ∀ x ∈ multibrotSet d, x ≠ c → Separated E c x := by
  classical
  constructor
  · intro h x hx hne
    by_contra hNot
    exact hne (mem_singleton_iff.1 (h ▸ (show x ∈ fullFiber E c from ⟨hx,hNot⟩)))
  · intro h
    apply subset_antisymm
    · intro x hx
      apply mem_singleton_iff.2
      by_contra hne
      exact hx.2 (h x hx.1 hne)
    · exact singleton_subset_iff.2 (mem_fullFiber_self hc)

end GeneralMultibrot.FullParameterFiber
