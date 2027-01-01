/-
SPDX-License-Identifier: Apache-2.0
Finite genuine local monodromy generators, common-base transport and
global transitivity for actual regular covers. For the relaxed
PrimitiveWalkLoss.Base.MonGroup interface, local loops only have to
generate their actual local subgroup, not the full global subgroup.
-/
module
public import GeneralMultibrot.ActualMonodromyQA
public import GeneralMultibrot.RoutePunctB

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualLocalMonodromy
noncomputable section

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E→X} (hp : IsCoveringMap p)

/-- Generators of the actual local monodromy subgroup are images of
genuine local homotopy loops, so their count is at most the topologically
proved rank of the punctured local domain. -/
theorem local_generators_of_actual_rank {C : Set X} {q : ℕ} (hC : Gen q C) (x : C) :
    ∃ L : Finset (Equiv.Perm (p ⁻¹' {(x:X)})),L.card≤q ∧
      Subgroup.closure (↑L : Set (Equiv.Perm (p ⁻¹' {(x:X)})))=localMonodromy hp x := by
  obtain ⟨s,hs,hgen⟩ := gen_at hC x
  let φ := (hp.monodromyPerm (x:X)).comp (FundamentalGroup.map ⟨Subtype.val,continuous_subtype_val⟩ x)
  refine ⟨s.image φ,Finset.card_image_le.trans hs,?_⟩
  change Subgroup.closure (↑(s.image φ) : Set (Equiv.Perm (p ⁻¹' {(x:X)})))=φ.range
  rw [Finset.coe_image,←MonoidHom.map_closure,hgen,←MonoidHom.range_eq_map]

/-- Actual local subgroup transported to one shared regular sheet
fiber. The actual covering path lift supplies the transport itself. -/
def commonLocal {x₀ : X} {C : Set X} (x : C) (γ : Path.Homotopic.Quotient x₀ (x:X)) :
    Subgroup (Equiv.Perm (p ⁻¹' {x₀})) :=
  (localMonodromy hp x).map (fiberTransport hp γ.symm).permCongrHom

theorem commonLocal_le_global {x₀ : X} {C : Set X} (x : C)
    (γ : Path.Homotopic.Quotient x₀ (x:X)) :
    commonLocal hp x γ≤monodromyGroup hp x₀ := by
  unfold commonLocal
  exact (Subgroup.map_mono (localMonodromy_le_global hp x)).trans
    (le_of_eq (monodromy_transport_eq hp γ.symm))

/-- Exact bound on the number of actual local-loop permutations after
transport to the common physical basepoint. -/
theorem common_generators_of_actual_rank {x₀ : X} {C : Set X} {q : ℕ}
    (hC : Gen q C) (x : C) (γ : Path.Homotopic.Quotient x₀ (x:X)) :
    ∃ L : Finset (Equiv.Perm (p ⁻¹' {x₀})),L.card≤q ∧
      Subgroup.closure (↑L : Set (Equiv.Perm (p ⁻¹' {x₀})))=commonLocal hp x γ ∧
      ∀ g∈L,g∈monodromyGroup hp x₀ := by
  obtain ⟨L,hL,hgen⟩ := local_generators_of_actual_rank hp hC x
  let ψ := (fiberTransport hp γ.symm).permCongrHom
  have hgen' : Subgroup.closure (↑(L.image ψ) : Set (Equiv.Perm (p ⁻¹' {x₀})))=commonLocal hp x γ := by
    rw [Finset.coe_image]
    change Subgroup.closure ((ψ.toMonoidHom : _) '' (↑L : Set _)) = commonLocal hp x γ
    rw [←MonoidHom.map_closure,hgen]
    rfl
  refine ⟨L.image ψ,Finset.card_image_le.trans hL,hgen',fun g hg=>?_⟩
  apply commonLocal_le_global hp x γ
  rw [←hgen']
  exact Subgroup.subset_closure hg

/-- Transported actual local orbits on the common sheet fiber are
exactly the actual regular connected component fibers. -/
theorem commonLocal_orbit_iff_component [LocallyPathConnectedSpace E]
    {x₀ : X} {C : Set X} (hC : IsOpen C) (x : C)
    (γ : Path.Homotopic.Quotient x₀ (x:X)) (a b : p ⁻¹' {x₀}) :
    b∈MulAction.orbit (commonLocal hp x γ) a ↔
      ((fiberTransport hp γ.symm).symm b:E)∈
        connectedComponentIn (p ⁻¹' C) ((fiberTransport hp γ.symm).symm a:E) := by
  let e := fiberTransport hp γ.symm
  have ht : b∈MulAction.orbit (commonLocal hp x γ) a ↔
      e.symm b∈MulAction.orbit (localMonodromy hp x) (e.symm a) := by
    constructor
    · intro hb
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.1 hb
      obtain ⟨k,hk,heq⟩ := g.property
      refine MulAction.mem_orbit_iff.2 ⟨⟨k,hk⟩,?_⟩
      change k (e.symm a)=e.symm b
      apply e.injective
      rw [e.apply_symm_apply]
      change e (k (e.symm a))=b
      have h : (e.permCongrHom k) a=b := by
        change g.val a=b at hg
        rw [←heq] at hg
        exact hg
      exact h
    · intro hb
      obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.1 hb
      let g : commonLocal hp x γ := ⟨e.permCongrHom k.val,⟨k.val,k.property,rfl⟩⟩
      refine MulAction.mem_orbit_iff.2 ⟨g,?_⟩
      change e (k.val (e.symm a))=b
      change k.val (e.symm a)=e.symm b at hk
      rw [hk,e.apply_symm_apply]
  exact ht.trans (local_orbit_iff_connectedComponentIn hp hC x)

/-- Actual local disk label on the common sheet fiber: a genuine path
component of the inverse image of C, evaluated on the transported sheet. -/
def commonDisk {x₀ : X} {C : Set X} (x : C)
    (γ : Path.Homotopic.Quotient x₀ (x:X)) (a : p ⁻¹' {x₀}) : Set E :=
  connectedComponentIn (p ⁻¹' C) ((fiberTransport hp γ.symm).symm a:E)

theorem commonDisk_eq_iff_orbit [LocallyPathConnectedSpace E]
    {x₀ : X} {C : Set X} (hC : IsOpen C) (x : C)
    (γ : Path.Homotopic.Quotient x₀ (x:X)) (a b : p ⁻¹' {x₀}) :
    commonDisk hp x γ a=commonDisk hp x γ b ↔ b∈MulAction.orbit (commonLocal hp x γ) a := by
  rw [commonLocal_orbit_iff_component hp hC x γ]
  change commonDisk hp x γ a=commonDisk hp x γ b ↔
    ((fiberTransport hp γ.symm).symm b:E)∈commonDisk hp x γ a
  constructor
  · intro h
    rw [h]
    exact mem_connectedComponentIn (by
      change p ((fiberTransport hp γ.symm).symm b:E)∈C
      rw [((fiberTransport hp γ.symm).symm b).2]
      exact x.2)
  · exact connectedComponentIn_eq


/-- Full real global group transitivity on a connected regular cover,
without assuming it is generated by preselected localized loops. -/
theorem actual_global_transitive [PathConnectedSpace E] (x : X)
    (a b : p ⁻¹' {x}) : ∃ g∈monodromyGroup hp x,g a=b := by
  let J := PathConnectedSpace.joined (a:E) (b:E)
  have hj : JoinedIn (p ⁻¹' (univ : Set X)) (a:E) (b:E) :=
    ⟨J.somePath,fun _=>mem_univ _⟩
  obtain ⟨γ,-,hγ⟩ := (actual_local_loop_iff_joinedIn hp).2 hj
  let h := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  refine ⟨hp.monodromyPerm x h,⟨h,rfl⟩,?_⟩
  exact hγ

end
end GeneralMultibrot.PrimitiveActualLocalMonodromy
