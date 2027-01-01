/-
Topological reduction of little-set characteristic side incidence to
the true marked vertex being noncut in the little set. This does not
claim noncut from a sole ray landing; that is a separate dynamical
input requiring proof.
-/
module
public import GeneralMultibrot.ActualCharacteristicPath
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicPath
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualLittleSectorIncidence

/-- A connected noncut little set sits on the actual characteristic
side: the true external cut meets the large filled Julia only at the
same marked vertex, and the noncut remainder contains c. -/
theorem actual_little_sector_incidence_of_noncut {d : ℕ} (hd : 2≤d)
    {c q : ℂ} (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B)
    (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hcU : c∈connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    {K : Set ℂ} (hcK : c∈K) (hKK : K⊆filledJuliaSet d c)
    (hNoncut : IsPreconnected (K \ {q})) :
    K⊆closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))) := by
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hcG : c∉G := connectedComponentIn_subset _ _ hcU
  have hqG : q∈G := (hLine.2.symm ▸ (mem_singleton q) : q∈filledJuliaSet d c∩G).2
  have hcne : c≠q := fun he=>hcG (he.symm ▸ hqG)
  have hcK' : c∈K \ {q} := ⟨hcK,hcne⟩
  have hSub : K \ {q}⊆Gᶜ := by
    rintro z ⟨hzK,hzne⟩ hzG
    have hs : z∈({q}:Set ℂ) := hLine.2 ▸ (⟨hKK hzK,hzG⟩ : z∈filledJuliaSet d c∩G)
    exact hzne hs
  have hR := hNoncut.subset_connectedComponentIn hcK' hSub
  rw [← connectedComponentIn_eq hcU] at hR
  have hqU : q∈closure U :=
    closure_mono inter_subset_left (actual_raw_sector_boundary_closure hd hc hAB hB1 one_pos hlandA hlandB).1
  intro z hz
  by_cases h : z=q
  · exact h.symm ▸ hqU
  · exact subset_closure (hR ⟨hz,h⟩)

end GeneralMultibrot.ActualLittleSectorIncidence
