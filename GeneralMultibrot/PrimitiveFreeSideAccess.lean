/-
SPDX-License-Identifier: Apache-2.0
A true cut-free component meeting a connected lifted collar region can be
continued along one entire adjacent side of a genuinely encountered proper
line. This removes any need to assume transverse crossing representatives
or a finite choice of preassigned corner paths.
-/
module
public import GeneralMultibrot.PrimitiveLineSimultaneous

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveLineSimultaneous

namespace GeneralMultibrot.PrimitiveFreeSideAccess
noncomputable section
set_option maxHeartbeats 5000000

variable {ι : Type*} (e : ι→(ℂ≃ₜℂ))

def Free : Set ℂ := (⋃ i,line e i)ᶜ

theorem free_open (hLF : LocallyFinite (line e)) : IsOpen (Free e) :=
  (hLF.isClosed_iUnion (line_closed e)).isOpen_compl

theorem closure_component_inside {O : Set ℂ} (hO : IsOpen O) {a z : ℂ}
    (hzO : z∈O) (hz : z∈closure (connectedComponentIn O a)) : z∈connectedComponentIn O a := by
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.1 hz _ hO.connectedComponentIn (mem_connectedComponentIn hzO)
  rw [connectedComponentIn_eq hw',←connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hzO

/-- If a genuinely connected endpoint collar region meets a free component
and contains any cut point, the component's closure meets a specific true
cut line inside that same collar region. -/
theorem free_component_contact (hLF : LocallyFinite (line e)) {A : Set ℂ} (hAc : IsPreconnected A)
    {x : ℂ} (hMeet : (A∩connectedComponentIn (Free e) x).Nonempty)
    (hCut : ∃ i,(A∩line e i).Nonempty) :
    ∃ i z,z∈A∧z∈line e i∧z∈closure (connectedComponentIn (Free e) x) := by
  let C := connectedComponentIn (Free e) x
  have hCo : IsOpen C := (free_open e hLF).connectedComponentIn
  have hNot : ¬A⊆C := by
    intro h
    obtain ⟨i,z,hz,hzi⟩ := hCut
    exact (connectedComponentIn_subset _ _ (h hz)) (mem_iUnion.2 ⟨i,hzi⟩)
  have hN : ¬closure C∩A⊆C := fun h=>hNot (hAc.subset_of_closure_inter_subset hCo hMeet h)
  obtain ⟨z,⟨hz,hzA⟩,hzC⟩ := not_subset.1 hN
  have hzF : z∉Free e := fun h=>hzC (closure_component_inside (free_open e hLF) h hz)
  obtain ⟨i,hi⟩ := mem_iUnion.1 (not_not.1 hzF)
  exact ⟨i,z,hzA,hi,hz⟩

/-- Any cut-free component approaching a real proper line contains an entire
open half-collar along the line, avoiding all other lifted lines. This
allows one to reach its genuine lower tail even if the original contact was
not near a particular preassigned foot. -/
theorem actual_full_side_access (hLF : LocallyFinite (line e))
    (hDisj : ∀ i j,i≠j→Disjoint (line e i) (line e j))
    {x z : ℂ} {i : ι} (hzi : z∈line e i)
    (hz : z∈closure (connectedComponentIn (Free e) x)) :
    ∃ W : Set ℂ,IsOpen W∧IsPreconnected W∧line e i⊆W∧W⊆Clear e {i} ∧
      ((W∩positive e i⊆connectedComponentIn (Free e) x)∨
       (W∩negative e i⊆connectedComponentIn (Free e) x)) := by
  let C := connectedComponentIn (Free e) x
  have hCsub : C⊆Free e := connectedComponentIn_subset _ _
  have hL : line e i⊆Clear e {i} := by
    intro q hq
    apply (mem_clear e).2
    intro j hj
    by_cases he : i=j
    · simp [he]
    · exact False.elim (disjoint_left.1 (hDisj i j he) hq hj)
  let W := connectedComponentIn (Clear e {i}) z
  have hLW : line e i⊆W := (line_preconnected e i).subset_connectedComponentIn hzi hL
  have hWo : IsOpen W := (clear_open e hLF _).connectedComponentIn
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hWS : W⊆Clear e {i} := connectedComponentIn_subset _ _
  obtain ⟨w,hwW,hwC⟩ := mem_closure_iff.1 hz W hWo (hLW hzi)
  have hwSide : w∈positive e i∪negative e i := by
    rw [side_cover]
    exact fun h=>hCsub hwC (mem_iUnion.2 ⟨i,h⟩)
  obtain ⟨hWP,hWN⟩ := sides_preconnected e hWo hWc i hLW
  have hWFree {V : Set ℂ} (hVW : V⊆W) (hVi : Disjoint V (line e i)) : V⊆Free e := by
    intro q hq hh
    obtain ⟨j,hj⟩ := mem_iUnion.1 hh
    have hj' : j∈({i}:Finset ι) := (mem_clear e).1 (hWS (hVW hq)) j hj
    have he : j=i := Finset.mem_singleton.1 hj'
    exact disjoint_left.1 hVi hq (he ▸ hj)
  have hWPf : W∩positive e i⊆Free e := hWFree inter_subset_left (disjoint_left.2 fun q hq hi=>ne_of_gt hq.2 hi)
  have hWNf : W∩negative e i⊆Free e := hWFree inter_subset_left (disjoint_left.2 fun q hq hi=>ne_of_lt hq.2 hi)
  refine ⟨W,hWo,hWc,hLW,hWS,?_⟩
  rcases hwSide with hwP|hwN
  · have hsub := hWP.subset_connectedComponentIn ⟨hwW,hwP⟩ hWPf
    exact Or.inl ((connectedComponentIn_eq hwC).symm ▸ hsub)
  · have hsub := hWN.subset_connectedComponentIn ⟨hwW,hwN⟩ hWNf
    exact Or.inr ((connectedComponentIn_eq hwC).symm ▸ hsub)

end
end GeneralMultibrot.PrimitiveFreeSideAccess
