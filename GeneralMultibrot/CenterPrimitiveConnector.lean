/-
SPDX-License-Identifier: Apache-2.0
Actual finite regulated primitive-center connector geometry.
Instantiates Kurik's degree-independent finite Dk/Ed hull geometry
using the genuine orbit phases and arbitrary-degree regulated arcs.
-/
module
public import GeneralMultibrot.CenterPrimitiveHull
public import GeneralMultibrot.PrimitiveFiniteRegulatedHull

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveConnector
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

def phaseDisks (d p : ℕ) (c : ℂ) : Set ℂ := ⋃ i : Fin p,closure (U d c i)
def orbitVertices (d p : ℕ) (c : ℂ) : Set ℂ := Z d c '' Iio p

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "E" => phaseDisks d p c
local notation "Y" => orbitVertices d p c
local notation "Q" => hull K M.φ 0 Y
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

include hd hc M

theorem actual_orbit_fin : Fin' K M.φ 0 Y :=
  ⟨M.cont,jordanFact,arcFact,zeroFill hd hc,⟨0,hc.periodic.1,rfl⟩,
    fun w ⟨i,_,he⟩=>he ▸ zFill hd hc i,(finite_Iio p).image _⟩

theorem phaseDisksClosed : IsClosed E :=
  isClosed_iUnion_of_finite fun i=>isClosed_closure

theorem phaseDisksFill : E⊆K := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.1 hz
  exact Vfill hd hc M hi

theorem phaseDiskInUnion (i : Fin p) : closure (U d c i)⊆E := by
  intro z hz
  exact mem_iUnion.2 ⟨i,hz⟩

theorem phaseCenterInHull (i : Fin p) : Z d c i∈Q :=
  (actual_orbit_fin hd hc M).Y_sub ⟨i,i.isLt,rfl⟩

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

/-- The genuine connected components of the union of actual primitive
closed orbit disks are exactly those disks. -/
theorem phaseDisk_component (i : Fin p) {w : ℂ} (hw : w∈closure (U d c i)) :
    connectedComponentIn E w=closure (U d c i) := by
  let A := closure (U d c i)
  let B : Set ℂ := ⋃ j : Fin p,⋃ _ : j≠i,closure (U d c j)
  have hAc : IsClosed A := isClosed_closure
  have hBc : IsClosed B := (toFinite {j : Fin p | j≠i}).isClosed_biUnion fun j _=>isClosed_closure
  have hSplit : E=A∪B := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.1 hz
      by_cases hji : j=i
      · subst j;exact Or.inl hj
      · exact Or.inr (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hji,hj⟩⟩)
    · rintro (hz|hz)
      · exact mem_iUnion.2 ⟨i,hz⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.1 hz
        obtain ⟨_,hz⟩ := mem_iUnion.1 hj
        exact mem_iUnion.2 ⟨j,hz⟩
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨j,hj⟩ := mem_iUnion.1 hz'
    obtain ⟨hne,hj⟩ := mem_iUnion.1 hj
    exact Set.disjoint_left.mp (hDisj i i.isLt j j.isLt (fun he=>hne (Fin.ext he.symm))) hz hj
  have hApre : IsPreconnected A := (compU hd hc i).conn.closure
  apply Subset.antisymm _ (hApre.subset_connectedComponentIn hw (phaseDiskInUnion hd hc M i))
  intro z hz
  by_contra hnot
  have hzE := connectedComponentIn_subset E w hz
  rw [hSplit] at hzE
  have hzB := hzE.resolve_left hnot
  have hC : IsPreconnected (connectedComponentIn E w) := isPreconnected_connectedComponentIn
  obtain ⟨v,hv,hvA,hvB⟩ := isPreconnected_closed_iff.1 hC A B hAc hBc
    ((connectedComponentIn_subset _ _).trans hSplit.le)
    ⟨w,mem_connectedComponentIn (phaseDiskInUnion hd hc M i hw),hw⟩ ⟨z,hz,hzB⟩
  exact Set.disjoint_left.mp hAB hvA hvB

/-- The genuine phase disks and rooted regulated orbit hull satisfy
the exact finite connector hypotheses. Convexity and local
separation are verified, not assumed. -/
theorem actual_primitive_connector_data : Dk K M.φ 0 Y E := by
  refine ⟨actual_orbit_fin hd hc M,phaseDisksClosed hd hc M,phaseDisksFill hd hc M,?_,?_⟩
  · intro u hu v hv
    obtain ⟨i,hi⟩ := mem_iUnion.1 hu
    rw [phaseDisk_component hd hc M hDisj i hi] at hv
    exact fun w hw=>phaseDiskInUnion hd hc M i (segV M (compU hd hc i) hi hv hw)
  · intro u hu
    obtain ⟨i,hi⟩ := mem_iUnion.1 hu
    let B : Set ℂ := ⋃ j : Fin p,⋃ _ : j≠i,closure (U d c j)
    have hBc : IsClosed B := (toFinite {j : Fin p | j≠i}).isClosed_biUnion fun j _=>isClosed_closure
    have huB : u∉B := by
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.1 h
      obtain ⟨hne,hu'⟩ := mem_iUnion.1 hj
      exact Set.disjoint_left.mp (hDisj i i.isLt j j.isLt (fun he=>hne (Fin.ext he.symm))) hi hu'
    refine ⟨Bᶜ,hBc.isOpen_compl.mem_nhds huB,?_⟩
    intro w hw
    rw [phaseDisk_component hd hc M hDisj i hi]
    obtain ⟨j,hj⟩ := mem_iUnion.1 hw.2
    by_cases he : j=i
    · subst j;exact hj
    · exact False.elim (hw.1 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨he,hj⟩⟩))

/-- Between two distinct actual primitive phase centers there is a
true closed physical connector arc with different phase endpoints
and no intervening phase disk in its open interior. -/
theorem actual_primitive_connector_between (i j : Fin p) (hij : i≠j) :
    ∃ x∈⟦Z d c i,Z d c j⟧,∃ y∈⟦Z d c i,Z d c j⟧,
      Ed K M.φ 0 Y E x y := by
  have hiE := phaseDiskInUnion hd hc M i (zV hd hc i)
  have hjE := phaseDiskInUnion hd hc M j (zV hd hc j)
  have hNo : Z d c j∉connectedComponentIn E (Z d c i) := by
    rw [phaseDisk_component hd hc M hDisj i (zV hd hc i)]
    exact fun h=>Set.disjoint_left.mp (hDisj i i.isLt j j.isLt (fun he=>hij (Fin.ext he))) h (zV hd hc j)
  exact (actual_primitive_connector_data hd hc M hDisj).find
    (phaseCenterInHull hd hc M i) (phaseCenterInHull hd hc M j) hiE hjE hNo

end
end GeneralMultibrot.CenterPrimitiveConnector
