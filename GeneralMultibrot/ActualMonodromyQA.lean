/-
Private general-degree Galois quasi-additivity geometry.
Reference: Kahn–Lyubich, quasi-additivity §3.1 and Appendix 4.6–4.7;
Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/SurfaceCover*.lean; Apache-2.0 for adapted reference conventions.
The monodromy is the actual Mathlib covering path-lift permutation, not a
stipulated combinatorial action. Local degrees are identified with physical
path-component intersections, and the regular sheet partition is derived
from actual local subgroup cosets. The branched holomorphic completion of
the regular cover and the analytic QA theorem are separate inputs.
-/
module
public import GeneralMultibrot.BoundedCoverWidth
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Finite.Perm

@[expose] public section

open Set Filter Topology Function
open unitInterval
open GeneralMultibrot.BoundedCoverWidth

namespace GeneralMultibrot.ActualMonodromyQA

section ActualMonodromy
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
variable (hp : IsCoveringMap p)

/-- The actual global group of monodromy permutations of the fiber. -/
noncomputable def monodromyGroup (x : X) : Subgroup (Equiv.Perm (p ⁻¹' {x})) :=
  (hp.monodromyPerm x).range

/-- The monodromy group induced by actual loops in C based at its physical
    point x. It is a subgroup of the ambient permutation group. -/
noncomputable def localMonodromy {C : Set X} (x : C) : Subgroup (Equiv.Perm (p ⁻¹' {(x : X)})) :=
  ((hp.monodromyPerm (x : X)).comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ x)).range

/-- Local monodromy embeds into the actual global monodromy group. -/
theorem localMonodromy_le_global {C : Set X} (x : C) : localMonodromy hp x ≤ monodromyGroup hp x := by
  rintro g ⟨γ, rfl⟩
  exact ⟨FundamentalGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ x γ, rfl⟩

/-- Actual closed-loop lifting characterizes the intersection of a physical
    path-component of p⁻¹ C with the original fiber. It uses both directions
    of the real covering-space path-lift theorem. -/
theorem actual_local_loop_iff_joinedIn {C : Set X} {x : X} {a b : p ⁻¹' {x}} :
    (∃ γ : Path x x, (∀ t, γ t ∈ C) ∧ hp.monodromy (.mk γ) a = b) ↔
    JoinedIn (p ⁻¹' C) (a : E) (b : E) := by
  constructor
  · rintro ⟨γ, hγ, hEq⟩
    let u := hp.liftPath γ.toContinuousMap (a : E) (γ.source.trans a.2.symm)
    have hz : u 0 = (a : E) := hp.liftPath_zero _ _ _
    have ho : u 1 = (b : E) := (hp.coe_monodromy_mk γ a).symm.trans (congrArg Subtype.val hEq)
    refine ⟨⟨u, hz, ho⟩, fun t => ?_⟩
    have he : p (u t) = γ t := congrFun (hp.liftPath_lifts γ.toContinuousMap (a : E) (γ.source.trans a.2.symm)) t
    change p (u t) ∈ C
    rw [he]
    exact hγ t
  · rintro ⟨Γ, hΓ⟩
    let γ : Path x x := (Γ.map hp.continuous).cast a.2.symm b.2.symm
    refine ⟨γ, fun t => hΓ t, ?_⟩
    have he := hp.monodromy_eq_apply_one (γ := γ) (e := a) (Γ := Γ.toContinuousMap) rfl Γ.source
    exact Subtype.ext (he.trans Γ.target)

/-- The actual local monodromy orbit is the physical component-fiber, i.e.
    the set of sheets connected by a path in the actual preimage region.
    This identifies local degree with a geometric fiber count, rather than
    imposing an arbitrary permutation orbit model. -/
theorem local_orbit_iff_joinedIn {C : Set X} (x : C) {a b : p ⁻¹' {(x : X)}} :
    b ∈ MulAction.orbit (localMonodromy hp x) a ↔
      JoinedIn (p ⁻¹' C) (a : E) (b : E) := by
  rw [← actual_local_loop_iff_joinedIn hp]
  let ι : C(C, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let hom := (hp.monodromyPerm (x : X)).comp (FundamentalGroup.map ι x)
  change b ∈ MulAction.orbit hom.range a ↔ _
  constructor
  · intro hb
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hb
    obtain ⟨α, hα⟩ := g.property
    let γ : Path x x := Quotient.out α.toPath
    have hrep : Path.Homotopic.Quotient.mk γ = α.toPath := Quotient.out_eq _
    have ha : α = FundamentalGroup.fromPath (.mk γ) := by rw [hrep]
    have hα' : hom α a = b := by rw [hα]; exact hg
    refine ⟨γ.map continuous_subtypeVal, fun t => (γ t).2, ?_⟩
    rw [ha] at hα'
    exact hα'
  · rintro ⟨γ, hγ, hmon⟩
    let Γ : Path x x := ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
    let α := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ)
    let g : hom.range := ⟨hom α, ⟨α, rfl⟩⟩
    refine MulAction.mem_orbit_iff.mpr ⟨g, ?_⟩
    have he : Γ.map continuous_subtypeVal = γ := by ext t; rfl
    change hp.monodromy (.mk (Γ.map continuous_subtypeVal)) a = b
    rwa [he]

/-- A local physical fiber component, defined by actual joinedness within
    the inverse image of the target region. -/
def componentFiber {C : Set X} (x : C) (a : p ⁻¹' {(x : X)}) : Set (p ⁻¹' {(x : X)}) :=
  {b | JoinedIn (p ⁻¹' C) (a : E) (b : E)}

lemma componentFiber_eq_orbit {C : Set X} (x : C) (a : p ⁻¹' {(x : X)}) :
    componentFiber x a = MulAction.orbit (localMonodromy hp x) a := by
  ext b
  exact (local_orbit_iff_joinedIn hp x).symm

/-- Actual finite monodromy group degree at most D factorial. The cardinal D
    is that of the actual covering fiber. -/
theorem monodromy_degree_le_factorial (x : X) [Finite (p ⁻¹' {x})] :
    Nat.card (monodromyGroup hp x) ≤ (Nat.card (p ⁻¹' {x})).factorial := by
  rw [← Nat.card_perm]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Actual orbit-stabilizer in a physical local island: the physical selected
    component degree e times the order m of its local stabilizer is exactly
    the order of the local monodromy group. It is not an unverified equality
    of selected Galois island multiplicities. -/
theorem local_physical_orbit_stabilizer {C : Set X} (x : C) (a : p ⁻¹' {(x : X)}) :
    Nat.card (componentFiber x a) * Nat.card (MulAction.stabilizer (localMonodromy hp x) a) =
      Nat.card (localMonodromy hp x) := by
  rw [componentFiber_eq_orbit hp x a, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (localMonodromy hp x) a)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- The regular global sheet group, partitioned by the genuine local
    subgroup, has coset count times selected degree times stabilizer order
    exactly equal to the global regular degree. -/
theorem actual_galois_coset_degree {C : Set X} (x : C) (a : p ⁻¹' {(x : X)}) :
    Nat.card (monodromyGroup hp x) =
      Nat.card ((monodromyGroup hp x) ⧸ (localMonodromy hp x).subgroupOf (monodromyGroup hp x)) *
        (Nat.card (componentFiber x a) * Nat.card (MulAction.stabilizer (localMonodromy hp x) a)) := by
  rw [local_physical_orbit_stabilizer hp x a,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (localMonodromy_le_global hp x)).toEquiv]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup _

end ActualMonodromy


/-- For actual open planar/Riemann correspondence regions, local path
    components coincide with connected components. This identifies the
    local orbit with the full physical connected component fiber, not a
    potentially smaller path-connected fragment. -/
theorem local_orbit_iff_connectedComponentIn {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    {C : Set X} (hC : IsOpen C) (x : C) {a b : p ⁻¹' {(x : X)}} :
    b ∈ MulAction.orbit (localMonodromy hp x) a ↔
      (b : E) ∈ connectedComponentIn (p ⁻¹' C) (a : E) := by
  have ha : (a : E) ∈ p ⁻¹' C := by change p a ∈ C; rw [a.2]; exact x.2
  rw [local_orbit_iff_joinedIn hp x]
  constructor
  · intro hpath
    exact ((isPathConnected_pathComponentIn ha).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self ha) pathComponentIn_subset) hpath
  · intro hb
    have hO : IsOpen (connectedComponentIn (p ⁻¹' C) (a : E)) := (hC.preimage hp.continuous).connectedComponentIn
    have hP := hO.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr ha)
    exact (hP.joinedIn _ (mem_connectedComponentIn ha) _ hb).mono (connectedComponentIn_subset _ _)

section RegularPartition
variable {G : Type*} [Group G]

/-- Left monodromy orbits of H on the regular sheet group G are right cosets.
    Writing the partition as the left coset of g⁻¹ preserves the orientation
    explicitly, instead of using an incorrect left/right convention. -/
def regularPartition (H : Subgroup G) (g : G) : G ⧸ H := QuotientGroup.mk g⁻¹

lemma regularPartition_eq_iff_left_translate (H : Subgroup G) (a b : G) :
    regularPartition H a = regularPartition H b ↔ ∃ h : H, b = (h : G) * a := by
  constructor
  · intro he
    have he' := QuotientGroup.eq.mp he
    change a⁻¹⁻¹ * b⁻¹ ∈ H at he'
    have hh := H.inv_mem he'
    simp only [inv_inv, mul_inv_rev] at hh
    exact ⟨⟨_, hh⟩, by simp⟩
  · rintro ⟨h, rfl⟩
    unfold regularPartition
    rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.2)]

/-- Every actual regular-sheet coset has cardinal exactly the local subgroup
    order, obtained from explicit coset equivalence. -/
theorem regular_fiber_natCard (H : Subgroup G) (a : G ⧸ H) :
    Nat.card {g : G // regularPartition H g = a} = Nat.card H := by
  let e₁ : {g : G // regularPartition H g = a} ≃ (QuotientGroup.mk ⁻¹' ({a} : Set (G ⧸ H))) :=
    Equiv.subtypeEquiv (Equiv.inv G) (fun g => by rfl)
  let e₂ := QuotientGroup.preimageMkEquivSubgroupProdSet H ({a} : Set (G ⧸ H))
  have hs : Nat.card (↑({a} : Set (G ⧸ H))) = 1 := Nat.card_unique
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_prod, hs, mul_one]

/-- Exact finite partition degree in the form consumed by the checked
    peripheral quasi-additivity sum theorem. -/
theorem localDegree_regularPartition [Fintype G] (H : Subgroup G) (a : G ⧸ H) :
    localDegree (regularPartition H) a = Nat.card H := by
  classical
  rw [localDegree, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact regular_fiber_natCard H a

end RegularPartition

/-- Derive the exact local partition degree e·m used by Galois QA from the
    real monodromy of a covering. Here `e` is the actual selected physical
    component fiber count, `m` its stabilizer order, and one part is one
    local right coset in the actual global permutation group. -/
theorem local_galois_partition_degree {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {C : Set X} (x : C)
    [Fintype (monodromyGroup hp x)] (a : p ⁻¹' {(x : X)})
    (v : (monodromyGroup hp x) ⧸ (localMonodromy hp x).subgroupOf (monodromyGroup hp x)) :
    localDegree (regularPartition ((localMonodromy hp x).subgroupOf (monodromyGroup hp x))) v =
      Nat.card (componentFiber x a) * Nat.card (MulAction.stabilizer (localMonodromy hp x) a) := by
  rw [localDegree_regularPartition,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (localMonodromy_le_global hp x)).toEquiv,
    local_physical_orbit_stabilizer hp x a]

/-- Relabeling the local cosets by Fin N gives exactly the finite partition
    consumed by `galois_selected_width_lower`. In particular its common
    degree product is not introduced as a free scalar parameter. -/
theorem actual_uniform_galois_partition {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {C : Set X} (x : C)
    [Fintype (monodromyGroup hp x)] (a : p ⁻¹' {(x : X)}) :
    ∃ (N : ℕ) (part : monodromyGroup hp x → Fin N),
      Function.Surjective part ∧
        ∀ v, localDegree part v = Nat.card (componentFiber x a) *
          Nat.card (MulAction.stabilizer (localMonodromy hp x) a) := by
  classical
  let H := (localMonodromy hp x).subgroupOf (monodromyGroup hp x)
  let N := Fintype.card ((monodromyGroup hp x) ⧸ H)
  let e : (monodromyGroup hp x) ⧸ H ≃ Fin N := Fintype.equivFin _
  let part := e ∘ regularPartition H
  have hsurj : Function.Surjective (regularPartition H) := fun v =>
    ⟨(Quotient.out v)⁻¹, by simp [regularPartition, Quotient.out_eq]⟩
  refine ⟨N, part, e.surjective.comp hsurj, fun v => ?_⟩
  have he : localDegree part v = localDegree (regularPartition H) (e.symm v) := by
    unfold localDegree
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact e.eq_symm_apply.symm
  rw [he]
  exact local_galois_partition_degree hp x a (e.symm v)


section Transport
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
variable (hp : IsCoveringMap p)

/-- Actual path-lift transport equivalence between two physical fibers. -/
noncomputable def fiberTransport {x y : X} (γ : Path.Homotopic.Quotient x y) :
    (p ⁻¹' {x}) ≃ (p ⁻¹' {y}) := Equiv.ofBijective (hp.monodromy γ) (hp.monodromy_bijective γ)

lemma fiberTransport_symm_apply {x y : X} (γ : Path.Homotopic.Quotient x y) (b : p ⁻¹' {y}) :
    (fiberTransport hp γ).symm b = hp.monodromy γ.symm b := by
  apply (fiberTransport hp γ).injective
  rw [Equiv.apply_symm_apply]
  change b = hp.monodromy γ (hp.monodromy γ.symm b)
  rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl]
  rfl

/-- Transporting the actual global monodromy group along a path gives exactly
    the actual group at the other base point. Loops are conjugated by that
    physical path; the proof uses actual monodromy composition. -/
theorem monodromy_transport_eq {x y : X} (γ : Path.Homotopic.Quotient x y) :
    (monodromyGroup hp x).map (fiberTransport hp γ).permCongrHom.toMonoidHom = monodromyGroup hp y := by
  let e := fiberTransport hp γ
  ext g
  change g ∈ (monodromyGroup hp x).map e.permCongrHom.toMonoidHom ↔ g ∈ monodromyGroup hp y
  constructor
  · rintro ⟨f, ⟨α, rfl⟩, rfl⟩
    refine ⟨FundamentalGroup.fromPath ((γ.symm.trans α.toPath).trans γ), ?_⟩
    apply Equiv.ext
    intro b
    change hp.monodromy ((γ.symm.trans α.toPath).trans γ) b =
      e (hp.monodromy α.toPath (e.symm b))
    rw [hp.monodromy_trans_apply, hp.monodromy_trans_apply, fiberTransport_symm_apply]
    rfl
  · rintro ⟨β, rfl⟩
    let α := FundamentalGroup.fromPath ((γ.trans β.toPath).trans γ.symm)
    refine ⟨hp.monodromyPerm x α, ⟨α, rfl⟩, ?_⟩
    apply Equiv.ext
    intro b
    change e (hp.monodromy ((γ.trans β.toPath).trans γ.symm) (e.symm b)) = hp.monodromy β.toPath b
    have hcancel (z : p ⁻¹' {y}) : hp.monodromy γ (hp.monodromy γ.symm z) = z := by
      rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl]
      rfl
    rw [fiberTransport_symm_apply]
    simp only [hp.monodromy_trans_apply, hcancel]
    exact hcancel _

/-- Canonical actual group transport, used to compare local Galois
    multiplicities over many target islands on one common regular fiber. -/
noncomputable def regularSheetTransport {x y : X} (γ : Path.Homotopic.Quotient x y) :
    monodromyGroup hp x ≃* monodromyGroup hp y :=
  ((fiberTransport hp γ).permCongrHom.subgroupMap (monodromyGroup hp x)).trans
    (MulEquiv.subgroupCongr (monodromy_transport_eq hp γ))

/-- The selected local actual partition can be represented on the one
    common regular sheet type at any chosen global base point. -/
theorem actual_uniform_partition_common_base {x₀ : X} {C : Set X} (x : C)
    (γ : Path.Homotopic.Quotient x₀ (x : X)) [Fintype (monodromyGroup hp x₀)]
    (a : p ⁻¹' {(x : X)}) :
    ∃ (N : ℕ) (part : monodromyGroup hp x₀ → Fin N), Function.Surjective part ∧
      ∀ v, localDegree part v = Nat.card (componentFiber x a) *
        Nat.card (MulAction.stabilizer (localMonodromy hp x) a) := by
  classical
  let e := (regularSheetTransport hp γ).toEquiv
  let : Fintype (monodromyGroup hp x) := Fintype.ofEquiv _ e
  obtain ⟨N, part, hs, hdeg⟩ := actual_uniform_galois_partition hp x a
  refine ⟨N, part ∘ e, hs.comp e.surjective, fun v => ?_⟩
  have hcard : localDegree (part ∘ e) v = localDegree part v := by
    rw [localDegree, localDegree, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  rw [hcard, hdeg]

/-- Simultaneous lawful local sheet partitions on ONE real global monodromy
    fiber, matching the input type of the peripheral Galois QA theorem.
    Each chosen local component has its actual physical degree and actual
    local stabilizer order; the conjugating paths are explicit. -/
theorem actual_uniform_partitions_common_base {J : Type*} {x₀ : X}
    [Fintype (monodromyGroup hp x₀)] (C : J → Set X) (x : ∀ i, C i)
    (γ : ∀ i, Path.Homotopic.Quotient x₀ (x i : X))
    (a : ∀ i, p ⁻¹' {(x i : X)}) :
    ∃ (N : J → ℕ) (part : ∀ i, monodromyGroup hp x₀ → Fin (N i)),
      (∀ i, Function.Surjective (part i)) ∧
      ∀ i v, localDegree (part i) v = Nat.card (componentFiber (x i) (a i)) *
        Nat.card (MulAction.stabilizer (localMonodromy hp (x i)) (a i)) := by
  classical
  choose N part hsurj hdeg using fun i => actual_uniform_partition_common_base hp (x i) (γ i) (a i)
  exact ⟨N, part, hsurj, hdeg⟩

end Transport

end GeneralMultibrot.ActualMonodromyQA


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
