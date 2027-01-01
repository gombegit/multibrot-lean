/- Exact raw free-gap target identity and two-way contour set.
The outer island includes the whole complement of the physical trim,
so the ambient Arch complement does not enlarge the raw punctured
surface. -/
module
public import GeneralMultibrot.ActualALTrimCoverBundle
@[expose] public section
noncomputable section
open Set Complex
open GeneralMultibrot.RouteOrder GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths (endBoundary)
namespace GeneralMultibrot.ActualALExactArchDomain
theorem actual_arch_forbidden_compl_eq {m:ℕ}{U D:Set ℂ}{K:Fin m→Set ℂ}
    (A:Arch ℂ (Option (Fin m)))(hW:A.W=D)(hUD:U⊆D)
    (hIsle:∀i,A.isle i=endBoundary U K i):
    (A.Wᶜ∪⋃i,A.isle i)ᶜ=physicalDomain U K:=by
  ext z
  constructor
  · intro hz
    have hNo:∀i,z∉A.isle i:=fun i hi=>hz (Or.inr (mem_iUnion.2 ⟨i,hi⟩))
    refine ⟨?_,?_⟩
    · have h:=hNo none
      rw [hIsle none] at h
      exact not_not.mp h
    · intro hK
      obtain ⟨i,hi⟩:=mem_iUnion.1 hK
      exact hNo (some i) (by rw[hIsle];exact hi)
  · intro hz
    intro hF
    rcases hF with hD|hIsl
    · exact hD (hW.symm ▸ hUD hz.1)
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hIsl
      cases i with
      | none =>
        rw [hIsle none] at hi
        exact hi hz.1
      | some i =>
        apply hz.2
        exact mem_iUnion.2 ⟨i,by rw [hIsle] at hi;exact hi⟩
theorem actual_arch_bidirectional_boundary {ι:Type}{A:Arch ℂ ι}{n:ℕ}
    (Γ:Fin n→ℝ→ℂ)
    (hForward:∀z∈A.W,(∃I,z∈A.isle I∧z∉A.intr I)→∃j,z∈Γ j '' Icc 0 1)
    (hReverse:∀j x,Γ j x∈A.W∧∃I,Γ j x∈A.isle I∧Γ j x∉A.intr I):
    ∀z∈A.W,(∃j,z∈Γ j '' Icc 0 1)↔∃I,z∈A.isle I\A.intr I:=by
  intro z hz
  constructor
  · rintro ⟨j,x,hx,rfl⟩
    exact (hReverse j x).2
  · exact hForward z hz
end GeneralMultibrot.ActualALExactArchDomain
