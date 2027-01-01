module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Degree-independent final topological reductions

These lemmas do **not** assert local connectivity of the Multibrot set.
They make the precise topology and census hypotheses explicit. In particular,
the existence of actual tuning copies, the dynamical census, their diameter
estimates, fiber inclusion, and the connected finite-cut neighborhoods must
be proved for the actual family in other modules.
-/

open Set Filter Topology

namespace GeneralMultibrot

section LocalTopology

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise connected neighborhood condition, in the topology on X. -/
def ConnectedNeighborhoods (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U

theorem locallyConnectedSpace_iff_connectedNeighborhoods :
    LocallyConnectedSpace X ↔ ∀ x : X, ConnectedNeighborhoods x :=
  locallyConnectedSpace_iff_connected_subsets

theorem locallyConnectedSpace_of_connectedNeighborhoods
    (h : ∀ x : X, ConnectedNeighborhoods x) : LocallyConnectedSpace X :=
  locallyConnectedSpace_iff_connectedNeighborhoods.mpr h

/-- Topological finite-cut lemma. The closed side fiber is the intersection
of the C i. The O i are their open sides containing x. The crucial assertion
that every finite intersection of these open sides is preconnected is an
explicit input; it is not deduced merely from the singleton fiber. -/
theorem connectedNeighborhoods_of_closed_cut_fiber [CompactSpace X]
    {ι : Type*} {x : X} (C O : ι → Set X)
    (hC : ∀ i, IsClosed (C i))
    (hO : ∀ i, IsOpen (O i))
    (hxO : ∀ i, x ∈ O i)
    (hOC : ∀ i, O i ⊆ C i)
    (hconn : ∀ s : Finset ι, IsPreconnected (⋂ i ∈ s, O i))
    (hfiber : (⋂ i, C i) ⊆ {x}) :
    ConnectedNeighborhoods x := by
  classical
  intro U hU
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.mp hU
  have hd : Disjoint (univ \ W) (⋂ i, C i) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyC
    have hyx : y = x := mem_singleton_iff.mp (hfiber hyC)
    exact hy.2 (hyx.symm ▸ hxW)
  obtain ⟨s, hs⟩ := (isCompact_univ.diff hW).elim_finite_subfamily_closed C hC hd
  have hVopen : IsOpen (⋂ i ∈ s, O i) :=
    isOpen_biInter_finset fun i _ => hO i
  have hxV : x ∈ ⋂ i ∈ s, O i :=
    mem_iInter₂.mpr fun i _ => hxO i
  refine ⟨⋂ i ∈ s, O i, hVopen.mem_nhds hxV, hconn s, ?_⟩
  intro y hyV
  apply hWU
  by_contra hyW
  exact Set.disjoint_left.mp hs ⟨mem_univ y, hyW⟩
    (mem_iInter₂.mpr fun i hi => hOC i (mem_iInter₂.mp hyV i hi))

/-- Version of the finite-cut lemma on a compact parameter subtype, where
the fiber is expressed in the ambient space. The comparison hCF is the
required direction: the closed-cut intersection is contained in the
actual ambient fiber whose equality with a singleton has been proved. -/
theorem relative_connectedNeighborhoods_of_closed_cut_fiber
    {M : Set X} (hM : IsCompact M) {x : M}
    {ι : Type*} (C O : ι → Set M) (F : Set X)
    (hC : ∀ i, IsClosed (C i))
    (hO : ∀ i, IsOpen (O i))
    (hxO : ∀ i, x ∈ O i)
    (hOC : ∀ i, O i ⊆ C i)
    (hconn : ∀ s : Finset ι, IsPreconnected (⋂ i ∈ s, O i))
    (hCF : ∀ y : M, y ∈ (⋂ i, C i) → (y : X) ∈ F)
    (hfiber : F = {(x : X)}) :
    ConnectedNeighborhoods x := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp hM
  apply connectedNeighborhoods_of_closed_cut_fiber C O hC hO hxO hOC hconn
  intro y hy
  apply mem_singleton_iff.mpr
  apply Subtype.ext
  have hyF := hCF y hy
  rw [hfiber, mem_singleton_iff] at hyF
  exact hyF

end LocalTopology

section MetricTopology

variable {X : Type*} [MetricSpace X]

/-- A pointwise connected-neighborhood condition can be checked on metric
balls, including when X itself is the subtype of a parameter set. -/
theorem connectedNeighborhoods_of_metric
    {x : X}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ V : Set X, V ∈ 𝓝 x ∧ IsPreconnected V ∧ V ⊆ Metric.ball x ε) :
    ConnectedNeighborhoods x := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨V, hV, hc, hVS⟩ := h ε hε
  exact ⟨V, hV, hc, hVS.trans hsub⟩

/-- An ambient open neighborhood whose intersection with M is preconnected
gives the required connected neighborhood in the relative topology.
Preconnectedness is transported via the inducing subtype map, not by
intersecting arbitrary connected sets. -/
theorem connectedNeighborhoods_of_relative_metric {M : Set X} {x : M}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
        IsPreconnected (M ∩ U) ∧ M ∩ U ⊆ Metric.ball (x : X) ε) :
    ConnectedNeighborhoods x := by
  apply connectedNeighborhoods_of_metric
  intro ε hε
  obtain ⟨U, hU, hxU, hconn, hsub⟩ := h ε hε
  let V : Set M := (Subtype.val : M → X) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hxV : x ∈ V := hxU
  have himage : (Subtype.val : M → X) '' V = M ∩ U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hyM, hyU⟩
      exact ⟨⟨y, hyM⟩, hyU, rfl⟩
  rw [← himage] at hconn
  refine ⟨V, hV.mem_nhds hxV,
    IsInducing.subtypeVal.isPreconnected_image.mp hconn, ?_⟩
  intro y hy
  change dist (y : X) (x : X) < ε
  exact hsub ⟨y.property, hy⟩

/-- The intersection of a decreasing sequence of nonempty compact sets
with diameter tending to zero consists of exactly one point. -/
theorem exists_iInter_eq_singleton_of_nested_compact
    (T : ℕ → Set X)
    (hnested : ∀ n, T (n + 1) ⊆ T n)
    (hnonempty : ∀ n, (T n).Nonempty)
    (hcompact : ∀ n, IsCompact (T n))
    (hdiam : Tendsto (fun n => Metric.diam (T n)) atTop (𝓝 (0 : ℝ))) :
    ∃ x : X, (⋂ n, T n) = {x} := by
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hnested
      hnonempty (hcompact 0) (fun n => (hcompact n).isClosed)
  refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
  intro y hy
  apply mem_singleton_iff.mpr
  by_contra hne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiam (dist y x) (dist_pos.mpr hne)
  have hsmall := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hsmall
  have hle := Metric.dist_le_diam_of_mem (hcompact N).isBounded
    (mem_iInter.mp hy N) (mem_iInter.mp hx N)
  exact (not_lt_of_ge hle) hsmall

/-- Every neighborhood of the unique common point of a decreasing compact
nest contains every sufficiently deep member of the nest. -/
theorem nested_compact_eventually_subset_of_singleton
    (T : ℕ → Set X)
    (hnested : ∀ n, T (n + 1) ⊆ T n)
    (hcompact : ∀ n, IsCompact (T n))
    {x : X} (hinter : (⋂ n, T n) = {x})
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ N : ℕ, ∀ n ≥ N, T n ⊆ U := by
  have hanti : Antitone T := antitone_nat_of_succ_le hnested
  have hdis : Disjoint (T 0 \ U) (⋂ n, T n) := by
    rw [hinter]
    refine Set.disjoint_left.mpr ?_
    intro y hy hyx
    exact hy.2 ((mem_singleton_iff.mp hyx).symm ▸ hxU)
  obtain ⟨N, hN⟩ := ((hcompact 0).diff hU).elim_directed_family_closed T
    (fun n => (hcompact n).isClosed) hdis hanti.directed_ge
  refine ⟨N, ?_⟩
  intro n hn y hy
  by_contra hyU
  exact Set.disjoint_left.mp hN ⟨hanti (Nat.zero_le n) hy, hyU⟩ (hanti hn hy)

/-- Conversely, a singleton intersection of a decreasing compact nest
implies diameter tends to zero. This direction is useful for the bounded
satellite rigidity route, which first identifies the common intersection. -/
theorem diam_tendsto_zero_of_nested_compact_singleton
    (T : ℕ → Set X)
    (hnested : ∀ n, T (n + 1) ⊆ T n)
    (hcompact : ∀ n, IsCompact (T n))
    {x : X} (hinter : (⋂ n, T n) = {x}) :
    Tendsto (fun n => Metric.diam (T n)) atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N, hN⟩ := nested_compact_eventually_subset_of_singleton T hnested hcompact
    hinter Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine ⟨N, ?_⟩
  intro n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  have hle : Metric.diam (T n) ≤ 2 * (ε / 3) :=
    Metric.diam_le_of_subset_closedBall hr.le
      ((hN n hn).trans Metric.ball_subset_closedBall)
  exact hle.trans_lt (by linarith)

omit [MetricSpace X] in
/-- Fiber inclusion in every member of a nest whose intersection is a
singleton suffices: no equality between a fiber and a tuning copy is used. -/
theorem fiber_eq_singleton_of_copy_intersection {ι : Type*}
    {F : Set X} {x : X} (hx : x ∈ F) (T : ι → Set X)
    (hsub : ∀ i, F ⊆ T i) (hinter : (⋂ i, T i) = {x}) :
    F = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
  intro y hy
  rw [← hinter]
  exact mem_iInter.mpr fun i => hsub i hy

/-- The shrinking subsequence of copies used by primitive and unbounded
satellite stages need not be a nest. Arbitrarily small bounded enclosures
of a fixed fiber suffice. Boundedness is included because real-valued
Metric.diam is zero for unbounded sets. -/
theorem fiber_eq_singleton_of_small_enclosures {F : Set X} {x : X}
    (hx : x ∈ F)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, Bornology.IsBounded K ∧ F ⊆ K ∧ Metric.diam K < ε) :
    F = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
  intro y hy
  apply mem_singleton_iff.mpr
  by_contra hne
  obtain ⟨K, hb, hsub, hd⟩ := h (dist y x) (dist_pos.mpr hne)
  exact (not_lt_of_ge (Metric.dist_le_diam_of_mem hb (hsub hy) (hsub hx))) hd

/-- Compact actual copies are a special case of bounded enclosures. -/
theorem fiber_eq_singleton_of_small_compact_enclosures {F : Set X} {x : X}
    (hx : x ∈ F)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ F ⊆ K ∧ Metric.diam K < ε) :
    F = {x} := by
  apply fiber_eq_singleton_of_small_enclosures hx
  intro ε hε
  obtain ⟨K, hc, hsub, hd⟩ := h ε hε
  exact ⟨K, hc.isBounded, hsub, hd⟩

/-- A sequence of compact enclosures with diameter tending to zero is
sufficient for uniqueness of the enclosed fiber. Monotonicity of the
sequence is not necessary for this implication. -/
theorem fiber_eq_singleton_of_compact_enclosures_tendsto
    {F : Set X} {x : X} (hx : x ∈ F) (T : ℕ → Set X)
    (hcompact : ∀ n, IsCompact (T n))
    (hsub : ∀ n, F ⊆ T n)
    (hdiam : Tendsto (fun n => Metric.diam (T n)) atTop (𝓝 (0 : ℝ))) :
    F = {x} := by
  apply fiber_eq_singleton_of_small_compact_enclosures hx
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiam ε hε
  have hsmall := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hsmall
  exact ⟨T N, hcompact N, hsub N, hsmall⟩

/-- Conditional final census composition on a parameter set M. The
five cases are abstract predicates, not asserted properties of Multibrot
parameters. The hypothesis hcase must classify every actual parameter.
For primitive and unbounded satellite cases we use actual shrinking compact
copies containing the fiber; the bounded satellite case uses actual copy
intersection rigidity. The hloc hypothesis is the separate dynamical
singleton-fiber-to-relative-neighborhood implication. -/
theorem locallyConnectedSpace_of_fiber_census
    (M : Set X) (F : M → Set X)
    (nonRep finiteRen infinitePrim boundedSat unboundedSat : M → Prop)
    (hcase : ∀ x : M,
      nonRep x ∨ finiteRen x ∨ infinitePrim x ∨ boundedSat x ∨ unboundedSat x)
    (hself : ∀ x : M, (x : X) ∈ F x)
    (hloc : ∀ x : M, F x = {(x : X)} → ConnectedNeighborhoods x)
    (hnonRep : ∀ x : M, nonRep x → ConnectedNeighborhoods x)
    (hfiniteRen : ∀ x : M, finiteRen x → ConnectedNeighborhoods x)
    (hprim : ∀ x : M, infinitePrim x → ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ F x ⊆ K ∧ Metric.diam K < ε)
    (hbounded : ∀ x : M, boundedSat x →
      ∃ T : ℕ → Set X, (∀ n, F x ⊆ T n) ∧ (⋂ n, T n) = {(x : X)})
    (hunbounded : ∀ x : M, unboundedSat x → ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ F x ⊆ K ∧ Metric.diam K < ε) :
    LocallyConnectedSpace M := by
  apply locallyConnectedSpace_of_connectedNeighborhoods
  intro x
  rcases hcase x with h | h | h | h | h
  · exact hnonRep x h
  · exact hfiniteRen x h
  · exact hloc x (fiber_eq_singleton_of_small_compact_enclosures (hself x) (hprim x h))
  · obtain ⟨T, hsub, hinter⟩ := hbounded x h
    exact hloc x (fiber_eq_singleton_of_copy_intersection (hself x) T hsub hinter)
  · exact hloc x (fiber_eq_singleton_of_small_compact_enclosures (hself x) (hunbounded x h))

end MetricTopology

end GeneralMultibrot
