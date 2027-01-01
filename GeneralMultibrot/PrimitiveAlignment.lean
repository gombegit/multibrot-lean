/-
SPDX-License-Identifier: Apache-2.0.
Finite rotated hull obstruction for the general-degree primitive model.
The proof uses finite free group actions and the Euler count for a genuine
acyclic connected graph. Invariant edge arcs have actual fixed points
by the interval intermediate value theorem.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Set Function
open scoped Sym2

namespace GeneralMultibrot.PrimitiveAlignment

noncomputable section

/-- Every continuous self-map of the actual closed unit interval has a
fixed point. No graph-theoretic fixed-point claim is used. -/
theorem interval_fixed_point (F : unitInterval → unitInterval) (hF : Continuous F) :
    ∃ t, F t = t := by
  have h1 : ((F 1 : unitInterval) : ℝ) ≤ ((1 : unitInterval) : ℝ) :=
    unitInterval.le_one _
  have h0 : ((0 : unitInterval) : ℝ) ≤ ((F 0 : unitInterval) : ℝ) :=
    unitInterval.nonneg _
  obtain ⟨t,ht⟩ := intermediate_value_univ₂ hF.subtype_val continuous_subtype_val h1 h0
  exact ⟨t, Subtype.ext ht⟩

/-- A nonidentity scalar rotation that maps a compact arc into itself
forces the arc to contain zero. The arc is an actual subset of ℂ,
parametrized homeomorphically by the closed interval. -/
theorem zero_mem_invariant_arc {ζ : ℂ} (hζ : ζ ≠ 1) (A : Set ℂ)
    (param : unitInterval ≃ₜ A)
    (hmap : MapsTo (fun z => ζ*z) A A) :
    0 ∈ A := by
  let F : A → A := fun z => ⟨ζ*(z:ℂ), hmap z.property⟩
  have hF : Continuous F := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let T : unitInterval → unitInterval := param.symm ∘ F ∘ param
  have hT : Continuous T := param.symm.continuous.comp (hF.comp param.continuous)
  obtain ⟨t,ht⟩ := interval_fixed_point T hT
  have hfixed : F (param t) = param t := by
    have h := congrArg param ht
    simpa [T, Function.comp_def] using h
  have hscalar : ζ*(param t : ℂ) = (param t : ℂ) := congrArg Subtype.val hfixed
  have hz : (param t : ℂ) = 0 := by
    by_contra hne
    exact hζ ((mul_eq_right₀ hne).mp hscalar)
  exact hz ▸ (param t).property

/-- For a free group action each orbit is equivalent to the entire
acting group, so decomposition into orbits yields a divisibility
of finite cardinalities. This is proved, not assumed. -/
theorem card_dvd_card_of_free_action (Γ V : Type*) [Group Γ] [MulAction Γ V]
    (hfree : ∀ g : Γ, ∀ v : V, g • v = v → g = 1) :
    Nat.card Γ ∣ Nat.card V := by
  classical
  let Q := MulAction.orbitRel.Quotient Γ V
  let equivOrbit (v : V) : Γ ≃ MulAction.orbit Γ v :=
    Equiv.ofBijective (fun g => ⟨g • v, MulAction.mem_orbit v g⟩) (by
      constructor
      · intro g h he
        have he' : g • v = h • v := congrArg Subtype.val he
        have hfix : (h⁻¹*g) • v = v := by
          rw [mul_smul, he', inv_smul_smul]
        exact (inv_mul_eq_one.mp (hfree _ _ hfix)).symm
      · rintro ⟨x,hx⟩
        obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp hx
        exact ⟨g,Subtype.ext hg⟩)
  let e : V ≃ Q × Γ :=
    (MulAction.selfEquivSigmaOrbits Γ V).trans
      ((Equiv.sigmaCongrRight fun q => (equivOrbit (Quotient.out q)).symm).trans
        (Equiv.sigmaEquivProd Q Γ))
  exact ⟨Nat.card Q, by rw [Nat.card_congr e, Nat.card_prod, Nat.mul_comm]⟩

/-- A group action preserving adjacency acts on the actual unordered
edges of the graph. -/
def edgeMove {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V)
    (hAdj : ∀ g : Γ, ∀ v w : V, G.Adj v w → G.Adj (g • v) (g • w))
    (g : Γ) (e : G.edgeSet) : G.edgeSet :=
  (show G →g G from ⟨fun v => g • v, fun {_ _} h => hAdj g _ _ h⟩).mapEdgeSet e

theorem edgeMove_val {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V)
    (hAdj : ∀ g : Γ, ∀ v w : V, G.Adj v w → G.Adj (g • v) (g • w))
    (g : Γ) (e : G.edgeSet) :
    (edgeMove G hAdj g e : Sym2 V) = Sym2.map (fun v => g • v) (e : Sym2 V) := rfl

/-- The induced action is constructed from the vertex action and
adjacency preservation; no independent edge permutation is assumed. -/
@[instance_reducible] def inducedEdgeAction {Γ V : Type*} [Group Γ] [MulAction Γ V] (G : SimpleGraph V)
    (hAdj : ∀ g : Γ, ∀ v w : V, G.Adj v w → G.Adj (g • v) (g • w)) :
    MulAction Γ G.edgeSet where
  smul := edgeMove G hAdj
  one_smul e := by
    change edgeMove G hAdj 1 e = e
    apply Subtype.ext
    rw [edgeMove_val]
    simp only [one_smul]
    exact congrFun Sym2.map_id _
  mul_smul g h e := by
    change edgeMove G hAdj (g*h) e = edgeMove G hAdj g (edgeMove G hAdj h e)
    apply Subtype.ext
    rw [edgeMove_val, edgeMove_val, edgeMove_val, Sym2.map_map]
    congr 1
    funext v
    exact mul_smul g h v

/-- A scalar-stabilized vertex must be the origin unless the group
element is the identity, for a faithful scalar representation. -/
theorem scalar_eq_one_of_fix_nonzero {Γ : Type*} [Group Γ]
    (ρ : Γ →* ℂˣ) (hρ : Injective ρ) {g : Γ} {z : ℂ} (hz : z ≠ 0)
    (hf : ((ρ g : ℂˣ) : ℂ)*z = z) : g = 1 := by
  apply hρ
  apply Units.val_injective
  rw [map_one, Units.val_one]
  exact (mul_eq_right₀ hz).mp hf

/-- Rotation obstruction for a genuinely connected acyclic finite
graph whose embedded vertices and compact arc edges are equivariant
under a nontrivial finite group of scalar rotations. The graph's edge
action is induced by its combinatorics, and every arc's fixed point
comes from IVT; the Euler identity is mathlib's IsTree theorem.

In the intended regulated-hull use, the finite subdivision has vertices
at arc ends/intersections and edges homeomorphic to [0,1]. One supplies
that actual subdivision, its preserved adjacency, and equivariance
rather than assuming it contains the origin. -/
theorem finite_rotation_tree_contains_zero
    {Γ V : Type*} [Group Γ] [Finite Γ] [Nontrivial Γ]
    [Finite V] [MulAction Γ V]
    (ρ : Γ →* ℂˣ) (hρ : Injective ρ)
    (G : SimpleGraph V) (hTree : G.IsTree)
    (point : V → ℂ) (arc : G.edgeSet → Set ℂ)
    (hpoint : ∀ g : Γ, ∀ v : V,
      point (g • v) = ((ρ g : ℂˣ) : ℂ)*point v)
    (hAdj : ∀ g : Γ, ∀ v w : V, G.Adj v w → G.Adj (g • v) (g • w))
    (hArc : ∀ e : G.edgeSet, Nonempty (unitInterval ≃ₜ arc e))
    (hArcEq : ∀ g : Γ, ∀ e : G.edgeSet,
      arc (edgeMove G hAdj g e) = (fun z => ((ρ g : ℂˣ) : ℂ)*z) '' arc e) :
    0 ∈ Set.range point ∪ ⋃ e, arc e := by
  classical
  let : MulAction Γ G.edgeSet := inducedEdgeAction G hAdj
  by_contra hzero
  have hv0 : ∀ v, point v ≠ 0 := by
    intro v hv
    exact hzero (Or.inl ⟨v,hv⟩)
  have he0 : ∀ e, 0 ∉ arc e := by
    intro e he
    exact hzero (Or.inr (Set.mem_iUnion.mpr ⟨e,he⟩))
  have hvfree : ∀ g : Γ, ∀ v : V, g • v = v → g = 1 := by
    intro g v h
    exact scalar_eq_one_of_fix_nonzero ρ hρ (hv0 v) (by rw [← hpoint, h])
  have hefree : ∀ g : Γ, ∀ e : G.edgeSet, g • e = e → g = 1 := by
    intro g e h
    by_contra hne
    have hscalar : ((ρ g : ℂˣ) : ℂ) ≠ 1 := by
      intro he
      exact hne (hρ (Units.val_injective (by simpa using he)))
    change edgeMove G hAdj g e = e at h
    have hm : MapsTo (fun z => ((ρ g : ℂˣ) : ℂ)*z) (arc e) (arc e) := by
      intro z hz
      have hi := mem_image_of_mem (fun z => ((ρ g : ℂˣ) : ℂ)*z) hz
      rwa [← hArcEq g e, h] at hi
    exact he0 e (zero_mem_invariant_arc hscalar (arc e) (hArc e).some hm)
  have hvd := card_dvd_card_of_free_action Γ V hvfree
  have hed := card_dvd_card_of_free_action Γ G.edgeSet hefree
  have hEuler : Nat.card G.edgeSet + 1 = Nat.card V := hTree.ncard_edgeSet_add_one
  have h1 : Nat.card Γ ∣ 1 := by
    have hdif := Nat.dvd_sub hvd hed
    rwa [← hEuler, Nat.add_sub_cancel_left] at hdif
  exact (Nat.ne_of_gt (Finite.one_lt_card (α := Γ))) (Nat.dvd_one.mp h1)


/-- A finite vertex set closed under actual scalar rotations of its
embedded points supplies the vertex move by unique point coordinates.
We construct the group action, rather than presuppose one. -/
def rotationVertexMove {Γ V : Type*} [Group Γ] (ρ : Γ →* ℂˣ)
    (point : V → ℂ)
    (hClosed : ∀ g : Γ, ∀ v : V, ∃ w : V,
      point w = ((ρ g : ℂˣ) : ℂ)*point v) (g : Γ) (v : V) : V :=
  (hClosed g v).choose

theorem rotationVertexMove_coord {Γ V : Type*} [Group Γ] (ρ : Γ →* ℂˣ)
    (point : V → ℂ)
    (hClosed : ∀ g : Γ, ∀ v : V, ∃ w : V,
      point w = ((ρ g : ℂˣ) : ℂ)*point v) (g : Γ) (v : V) :
    point (rotationVertexMove ρ point hClosed g v) =
      ((ρ g : ℂˣ) : ℂ)*point v :=
  (hClosed g v).choose_spec

@[instance_reducible] def rotationVertexAction {Γ V : Type*} [Group Γ]
    (ρ : Γ →* ℂˣ) (point : V → ℂ) (hpointInj : Injective point)
    (hClosed : ∀ g : Γ, ∀ v : V, ∃ w : V,
      point w = ((ρ g : ℂˣ) : ℂ)*point v) : MulAction Γ V where
  smul := rotationVertexMove ρ point hClosed
  one_smul v := by
    change rotationVertexMove ρ point hClosed 1 v = v
    apply hpointInj
    simp [rotationVertexMove_coord]
  mul_smul g h v := by
    change rotationVertexMove ρ point hClosed (g*h) v =
      rotationVertexMove ρ point hClosed g (rotationVertexMove ρ point hClosed h v)
    apply hpointInj
    simp [rotationVertexMove_coord, mul_assoc]

/-- If arcs record their actual incident vertices and the vertices
rotate equivariantly, a rotated arc's two endpoints force its label to
be the induced unordered pair. No adjacency hypothesis is used here. -/
theorem rotated_arc_edge_labels {Γ V : Type*} [Group Γ] [MulAction Γ V]
    (ρ : Γ →* ℂˣ) (G : SimpleGraph V) (point : V → ℂ)
    (arc : G.edgeSet → Set ℂ)
    (hpoint : ∀ g : Γ, ∀ v : V,
      point (g • v) = ((ρ g : ℂˣ) : ℂ)*point v)
    (hEndpoints : ∀ e : G.edgeSet, ∀ v : V,
      point v ∈ arc e ↔ v ∈ (e : Sym2 V))
    (g : Γ) (e e' : G.edgeSet)
    (he' : arc e' = (fun z => ((ρ g : ℂˣ) : ℂ)*z) '' arc e) :
    (e' : Sym2 V) = Sym2.map (fun v => g • v) (e : Sym2 V) := by
  obtain ⟨v,w,he⟩ : ∃ v w : V, (e : Sym2 V) = s(v,w) :=
    Sym2.ind (fun v w => ⟨v,w,rfl⟩) (e : Sym2 V)
  have hadj : G.Adj v w := (G.mem_edgeSet).mp (he ▸ e.property)
  have hv : point v ∈ arc e := (hEndpoints e v).2 (by rw [he]; exact Sym2.mem_mk_left _ _)
  have hw : point w ∈ arc e := (hEndpoints e w).2 (by rw [he]; exact Sym2.mem_mk_right _ _)
  have hv' : g • v ∈ (e' : Sym2 V) := (hEndpoints e' (g • v)).1 (by
    rw [he', hpoint]
    exact mem_image_of_mem _ hv)
  have hw' : g • w ∈ (e' : Sym2 V) := (hEndpoints e' (g • w)).1 (by
    rw [he', hpoint]
    exact mem_image_of_mem _ hw)
  have hne : g • v ≠ g • w := by
    intro h
    exact hadj.ne ((smul_left_cancel_iff g).mp h)
  rw [he, Sym2.map_mk]
  exact (Sym2.mem_and_mem_iff hne).mp ⟨hv',hw'⟩

/-- Rotational closure of an ACTUAL embedded finite subdivision
implies the rotation-tree obstruction without assuming a vertex group
action or adjacency preservation. Each graph arc is a compact genuine
interval, and its incident vertices are exactly the embedded vertices
on that arc. The vertex and arc collections must be closed under scalar
rotation; the moves, adjacency and edge compatibility are derived. -/
theorem rotation_closed_subdivision_contains_zero
    {Γ V : Type*} [Group Γ] [Finite Γ] [Nontrivial Γ] [Finite V]
    (ρ : Γ →* ℂˣ) (hρ : Injective ρ)
    (G : SimpleGraph V) (hTree : G.IsTree)
    (point : V → ℂ) (hpointInj : Injective point)
    (arc : G.edgeSet → Set ℂ)
    (hEndpoints : ∀ e : G.edgeSet, ∀ v : V,
      point v ∈ arc e ↔ v ∈ (e : Sym2 V))
    (hArc : ∀ e : G.edgeSet, Nonempty (unitInterval ≃ₜ arc e))
    (hVertexClosed : ∀ g : Γ, ∀ v : V, ∃ w : V,
      point w = ((ρ g : ℂˣ) : ℂ)*point v)
    (hArcClosed : ∀ g : Γ, ∀ e : G.edgeSet, ∃ e' : G.edgeSet,
      arc e' = (fun z => ((ρ g : ℂˣ) : ℂ)*z) '' arc e) :
    0 ∈ Set.range point ∪ ⋃ e, arc e := by
  let : MulAction Γ V := rotationVertexAction ρ point hpointInj hVertexClosed
  have hpoint : ∀ g : Γ, ∀ v : V, point (g • v) = ((ρ g : ℂˣ) : ℂ)*point v :=
    rotationVertexMove_coord ρ point hVertexClosed
  have hLabels := rotated_arc_edge_labels ρ G point arc hpoint hEndpoints
  have hAdj : ∀ g : Γ, ∀ v w : V, G.Adj v w → G.Adj (g • v) (g • w) := by
    intro g v w hadj
    let e : G.edgeSet := ⟨s(v,w), G.mem_edgeSet.mpr hadj⟩
    obtain ⟨e', he'⟩ := hArcClosed g e
    have hl := hLabels g e e' he'
    change (e' : Sym2 V) = Sym2.map (fun v => g • v) s(v,w) at hl
    rw [Sym2.map_mk] at hl
    exact G.mem_edgeSet.mp (hl ▸ e'.property)
  have hArcEq : ∀ g : Γ, ∀ e : G.edgeSet,
      arc (edgeMove G hAdj g e) = (fun z => ((ρ g : ℂˣ) : ℂ)*z) '' arc e := by
    intro g e
    obtain ⟨e',he'⟩ := hArcClosed g e
    have hl := hLabels g e e' he'
    have heq : e' = edgeMove G hAdj g e := Subtype.ext (hl.trans (edgeMove_val G hAdj g e).symm)
    exact heq ▸ he'
  exact finite_rotation_tree_contains_zero ρ hρ G hTree point arc hpoint hAdj hArc hArcEq

/-- In the finite-order cyclic case, invariance under a SINGLE nontrivial
root-of-unity generator suffices. Closure under every group element is
derived by successive application of the generator and finite order.
This is the useful formulation for a regulated hull of a rotated orbit. -/
theorem cyclic_rotation_closed_subdivision_contains_zero
    {V : Type*} [Finite V]
    (ξ : ℂˣ) (hξ : ξ ≠ 1) (hfin : IsOfFinOrder ξ)
    (G : SimpleGraph V) (hTree : G.IsTree)
    (point : V → ℂ) (hpointInj : Injective point)
    (arc : G.edgeSet → Set ℂ)
    (hEndpoints : ∀ e : G.edgeSet, ∀ v : V,
      point v ∈ arc e ↔ v ∈ (e : Sym2 V))
    (hArc : ∀ e : G.edgeSet, Nonempty (unitInterval ≃ₜ arc e))
    (hVertexGen : ∀ v : V, ∃ w : V, point w = (ξ : ℂ)*point v)
    (hArcGen : ∀ e : G.edgeSet, ∃ e' : G.edgeSet,
      arc e' = (fun z => (ξ : ℂ)*z) '' arc e) :
    0 ∈ Set.range point ∪ ⋃ e, arc e := by
  let Γ := Subgroup.zpowers ξ
  let : Finite Γ := by
    let enum : Fin (orderOf ξ) → Γ := fun n => ⟨ξ^n.val, Subgroup.npow_mem_zpowers ξ n.val⟩
    apply Finite.of_surjective enum
    intro γ
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp
      (hfin.mem_zpowers_iff_mem_range_orderOf.mp γ.property)
    exact ⟨⟨k,Finset.mem_range.mp hk⟩,Subtype.ext he⟩
  let : Nontrivial Γ := (Subgroup.nontrivial_iff_exists_ne_one _).mpr
    ⟨ξ,Subgroup.mem_zpowers ξ,hξ⟩
  have hVertexPow : ∀ (n : ℕ) (v : V), ∃ w : V,
      point w = ((ξ:ℂ)^n)*point v := by
    intro n
    induction n with
    | zero => intro v; exact ⟨v,by simp⟩
    | succ n ih =>
      intro v
      obtain ⟨w,hw⟩ := ih v
      obtain ⟨z,hz⟩ := hVertexGen w
      exact ⟨z,by rw [hz,hw,pow_succ',mul_assoc]⟩
  have hArcPow : ∀ (n : ℕ) (e : G.edgeSet), ∃ e' : G.edgeSet,
      arc e' = (fun z => ((ξ:ℂ)^n)*z) '' arc e := by
    intro n
    induction n with
    | zero => intro e; exact ⟨e,by simp⟩
    | succ n ih =>
      intro e
      obtain ⟨e',he'⟩ := ih e
      obtain ⟨e'',he''⟩ := hArcGen e'
      refine ⟨e'',?_⟩
      rw [he'',he',Set.image_image]
      congr 1
      funext z
      rw [pow_succ',mul_assoc]
  have hpow (g : Γ) : ∃ n : ℕ, ξ^n = (g : ℂˣ) :=
    (Submonoid.mem_powers_iff _ _).mp (hfin.mem_powers_iff_mem_zpowers.mpr g.property)
  exact rotation_closed_subdivision_contains_zero Γ.subtype Γ.subtype_injective
    G hTree point hpointInj arc hEndpoints hArc (by
      intro g v
      obtain ⟨n,hn⟩ := hpow g
      obtain ⟨w,hw⟩ := hVertexPow n v
      exact ⟨w,by rw [hw, ← Units.val_pow_eq_pow_val, hn]; rfl⟩) (by
      intro g e
      obtain ⟨n,hn⟩ := hpow g
      obtain ⟨e',he'⟩ := hArcPow n e
      exact ⟨e',by rw [he', ← Units.val_pow_eq_pow_val, hn]; rfl⟩)


/-- The same finite-subdivision result for a complex d-th root of unity,
without making units or finite group actions inputs. -/
theorem root_rotation_closed_subdivision_contains_zero {V : Type*} [Finite V]
    (ζ : ℂ) {d : ℕ} (hd : 0 < d) (hζ : ζ ≠ 1) (hpow : ζ^d = 1)
    (G : SimpleGraph V) (hTree : G.IsTree)
    (point : V → ℂ) (hpointInj : Injective point)
    (arc : G.edgeSet → Set ℂ)
    (hEndpoints : ∀ e : G.edgeSet, ∀ v : V,
      point v ∈ arc e ↔ v ∈ (e : Sym2 V))
    (hArc : ∀ e : G.edgeSet, Nonempty (unitInterval ≃ₜ arc e))
    (hVertexGen : ∀ v : V, ∃ w : V, point w = ζ*point v)
    (hArcGen : ∀ e : G.edgeSet, ∃ e' : G.edgeSet,
      arc e' = (fun z => ζ*z) '' arc e) :
    0 ∈ Set.range point ∪ ⋃ e, arc e := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne'] at hpow
    exact zero_ne_one hpow
  let ξ : ℂˣ := Units.mk0 ζ hζ0
  have hξ : ξ ≠ 1 := by
    intro he
    exact hζ (congrArg Units.val he)
  have hξpow : ξ^d = 1 := by
    apply Units.val_injective
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hpow
  have hfin : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,hξpow⟩
  exact cyclic_rotation_closed_subdivision_contains_zero ξ hξ hfin
    G hTree point hpointInj arc hEndpoints hArc hVertexGen hArcGen

/-- The actual finite rotational hull of a set under successive powers
of ζ. In the collision argument the set is the regulated subarc. -/
def rotatedHull (ζ : ℂ) (A : Set ℂ) (d : ℕ) : Set ℂ :=
  ⋃ k ∈ Finset.range d, (fun z => ζ^k*z) '' A

@[simp] theorem rotatedHull_one (ζ : ℂ) (A : Set ℂ) : rotatedHull ζ A 1 = A := by
  simp [rotatedHull]

theorem rotatedHull_succ (ζ : ℂ) (A : Set ℂ) (n : ℕ) :
    rotatedHull ζ A (n+1) = rotatedHull ζ A n ∪ (fun z => ζ^n*z) '' A := by
  simp [rotatedHull, Finset.range_add_one, Set.union_comm]

/-- The actual rotated union is connected: consecutive rotated copies of
a connected arc meet at ζ^k z when z and ζ z belong to the original.
No graph subdivision or root-of-unity hypothesis is needed here. -/
theorem rotatedHull_connected (ζ : ℂ) (A : Set ℂ)
    (hA : IsConnected A) {z : ℂ} (hz : z ∈ A) (hz' : ζ*z ∈ A) :
    ∀ n : ℕ, 0 < n → IsConnected (rotatedHull ζ A n) := by
  intro n
  induction n with
  | zero => intro hn; exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    intro _
    by_cases hn : n = 0
    · subst n
      simpa using hA
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hprev : IsConnected (rotatedHull ζ A n) := ih hnpos
      have hThis : IsConnected ((fun z => ζ^n*z) '' A) :=
        hA.image _ ((continuous_const.mul continuous_id).continuousOn)
      rw [rotatedHull_succ]
      apply IsConnected.union _ hprev hThis
      refine ⟨ζ^n*z, ?_, mem_image_of_mem _ hz⟩
      refine Set.mem_iUnion₂.mpr ⟨n-1, Finset.mem_range.mpr (by omega), ζ*z,hz',?_⟩
      change ζ^(n-1)*(ζ*z) = ζ^n*z
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]

/-- The rotational hull is genuinely invariant under the generator once
ζ^d=1 and d>0. This uses explicit wrap-around, not an abstract rotation
graph hypothesis. -/
theorem rotatedHull_generator_invariant (ζ : ℂ) (A : Set ℂ) {d : ℕ}
    (hd : 0 < d) (hpow : ζ^d = 1) :
    (fun z => ζ*z) '' rotatedHull ζ A d = rotatedHull ζ A d := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨k,hk,w,hw,rfl⟩ := Set.mem_iUnion₂.mp hy
    have hk' := Finset.mem_range.mp hk
    by_cases hs : k+1 < d
    · refine Set.mem_iUnion₂.mpr ⟨k+1,Finset.mem_range.mpr hs,w,hw,?_⟩
      change ζ^(k+1)*w = ζ*(ζ^k*w)
      rw [pow_succ', mul_assoc]
    · have he : k+1 = d := by omega
      refine Set.mem_iUnion₂.mpr ⟨0,Finset.mem_range.mpr hd,w,hw,?_⟩
      change ζ^0*w = ζ*(ζ^k*w)
      rw [← mul_assoc, ← pow_succ', he, hpow, pow_zero]
  · intro hx
    obtain ⟨k,hk,w,hw,rfl⟩ := Set.mem_iUnion₂.mp hx
    have hk' := Finset.mem_range.mp hk
    by_cases hz : k = 0
    · subst k
      refine ⟨ζ^(d-1)*w, ?_, ?_⟩
      · exact Set.mem_iUnion₂.mpr ⟨d-1,Finset.mem_range.mpr (by omega),w,hw,rfl⟩
      · change ζ*(ζ^(d-1)*w) = ζ^0*w
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), hpow, pow_zero]
    · refine ⟨ζ^(k-1)*w, ?_, ?_⟩
      · exact Set.mem_iUnion₂.mpr ⟨k-1,Finset.mem_range.mpr (by omega),w,hw,rfl⟩
      · change ζ*(ζ^(k-1)*w) = ζ^k*w
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- Nonzero scalar powers preserve the actual property of avoiding
zero, so the rotated hull contains zero iff its original arc does. -/
theorem zero_mem_rotatedHull_iff {ζ : ℂ} (hζ : ζ ≠ 0) (A : Set ℂ)
    {d : ℕ} (hd : 0 < d) : 0 ∈ rotatedHull ζ A d ↔ 0 ∈ A := by
  constructor
  · intro h
    obtain ⟨k,_,z,hz,he⟩ := Set.mem_iUnion₂.mp h
    have hzero := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hζ)
    exact hzero ▸ hz
  · intro h
    exact Set.mem_iUnion₂.mpr ⟨0,Finset.mem_range.mpr hd,0,h,by simp⟩

/-- If the actual rotated hull admits the indicated genuine invariant
finite arc subdivision, the original subarc contains zero. This is the
regulated collision obstruction, with exact remaining subdivision
hypotheses exposed. -/
theorem original_arc_contains_zero_of_rotated_subdivision
    {V : Type*} [Finite V]
    (ζ : ℂ) {d : ℕ} (hd : 0 < d) (hζ : ζ ≠ 1) (hpow : ζ^d = 1)
    (A : Set ℂ) (G : SimpleGraph V) (hTree : G.IsTree)
    (point : V → ℂ) (hpointInj : Injective point)
    (arc : G.edgeSet → Set ℂ)
    (hHull : rotatedHull ζ A d = Set.range point ∪ ⋃ e, arc e)
    (hEndpoints : ∀ e : G.edgeSet, ∀ v : V,
      point v ∈ arc e ↔ v ∈ (e : Sym2 V))
    (hArc : ∀ e : G.edgeSet, Nonempty (unitInterval ≃ₜ arc e))
    (hVertexGen : ∀ v : V, ∃ w : V, point w = ζ*point v)
    (hArcGen : ∀ e : G.edgeSet, ∃ e' : G.edgeSet,
      arc e' = (fun z => ζ*z) '' arc e) :
    0 ∈ A := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne'] at hpow
    exact zero_ne_one hpow
  have h := root_rotation_closed_subdivision_contains_zero ζ hd hζ hpow
    G hTree point hpointInj arc hEndpoints hArc hVertexGen hArcGen
  exact (zero_mem_rotatedHull_iff hζ0 A hd).mp (hHull.symm ▸ h)


/-- A collision of two distinct points under z↦z^d+c gives a genuine
nonidentity d-th root of unity, namely the ratio of the points, and the
ratio rotates the first endpoint to the second. -/
theorem unicritical_collision_rotation {d : ℕ} (hd : 0 < d) {a b c : ℂ}
    (hne : a ≠ b) (hcollision : a^d+c = b^d+c) :
    a ≠ 0 ∧ (b/a) ≠ 1 ∧ (b/a)^d = 1 ∧ (b/a)*a = b := by
  have hp : a^d = b^d := add_right_cancel hcollision
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at hp
    have hb : b = 0 := by
      by_contra hb
      exact (pow_ne_zero d hb) hp.symm
    exact hne (h.trans hb.symm)
  have hζ : b/a ≠ 1 := by
    intro he
    have hb := (div_eq_iff ha).mp he
    exact hne (by simpa using hb.symm)
  have hpow : (b/a)^d = 1 := by
    rw [div_pow, ← hp, div_self (pow_ne_zero d ha)]
  exact ⟨ha, hζ, hpow, div_mul_cancel₀ b ha⟩

/-- The exact regulated subarc collision mechanism for the degree-d
polynomial: if the endpoints collide and the cyclically rotated actual
subarc has a genuine invariant finite arc subdivision, the original
subarc passes through 0. This is the desired non-injectivity obstruction
without assuming the conclusion about rotated hulls. -/
theorem unicritical_collision_subarc_contains_zero {V : Type*} [Finite V]
    {d : ℕ} (hd : 0 < d) {a b c : ℂ}
    (hne : a ≠ b) (hcollision : a^d+c = b^d+c)
    (A : Set ℂ) (G : SimpleGraph V) (hTree : G.IsTree)
    (point : V → ℂ) (hpointInj : Injective point)
    (arc : G.edgeSet → Set ℂ)
    (hHull : rotatedHull (b/a) A d = Set.range point ∪ ⋃ e, arc e)
    (hEndpoints : ∀ e : G.edgeSet, ∀ v : V,
      point v ∈ arc e ↔ v ∈ (e : Sym2 V))
    (hArc : ∀ e : G.edgeSet, Nonempty (unitInterval ≃ₜ arc e))
    (hVertexGen : ∀ v : V, ∃ w : V, point w = (b/a)*point v)
    (hArcGen : ∀ e : G.edgeSet, ∃ e' : G.edgeSet,
      arc e' = (fun z => (b/a)*z) '' arc e) :
    0 ∈ A := by
  obtain ⟨_,hζ,hpow,_⟩ := unicritical_collision_rotation hd hne hcollision
  exact original_arc_contains_zero_of_rotated_subdivision (b/a) hd hζ hpow
    A G hTree point hpointInj arc hHull hEndpoints hArc hVertexGen hArcGen

/-- The rotated subarc union of distinct colliding endpoints is both
connected and invariant under their literal scalar ratio. This part
requires only connectedness and the endpoints, not a subdivision. -/
theorem unicritical_collision_rotatedHull_connected_invariant
    {d : ℕ} (hd : 0 < d) {a b c : ℂ}
    (hne : a ≠ b) (hcollision : a^d+c = b^d+c)
    {A : Set ℂ} (hConn : IsConnected A) (ha : a ∈ A) (hb : b ∈ A) :
    IsConnected (rotatedHull (b/a) A d) ∧
      (fun z => (b/a)*z) '' rotatedHull (b/a) A d = rotatedHull (b/a) A d := by
  obtain ⟨_,_,hpow,hrotate⟩ := unicritical_collision_rotation hd hne hcollision
  exact ⟨rotatedHull_connected (b/a) A hConn ha (hrotate.symm ▸ hb) d hd,
    rotatedHull_generator_invariant (b/a) A hd hpow⟩

end
end GeneralMultibrot.PrimitiveAlignment
