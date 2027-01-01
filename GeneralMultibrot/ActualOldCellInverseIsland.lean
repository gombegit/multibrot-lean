/-
Private GeneralMultibrot research development.
Actual proper inverse cell geometry. A compact connected marked bush
lifts to exactly one full island in every noncritical inverse cell,
or to one connected degree-d critical island in the critical cell.
-/
module
public import GeneralMultibrot.ActualOldStarCells

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualOldCellInverseIsland
set_option maxHeartbeats 1800000

theorem compact_inverse_cell_bush {d : ℕ} (hd : 2≤d) (c : ℂ)
    {V B : Set ℂ} (hV : IsOpen V) (hB : IsCompact B) (hBV : B⊆V) (a : ℂ) :
    IsCompact (connectedComponentIn ((criticalIter d c) ⁻¹' V) a ∩
      (criticalIter d c) ⁻¹' B) := by
  let F := criticalIter d c
  let U := connectedComponentIn (F ⁻¹' V) a
  let P := U∩F ⁻¹' B
  have hF : Continuous F := by unfold F criticalIter;fun_prop
  have hR : IsBounded (F ⁻¹' B) := by simpa using iterate_preimage_bounded hd c 1 hB.isBounded
  have hUcl : closure U ⊆ U∪(F ⁻¹' V)ᶜ := by
    simpa only [compl_compl] using CutTopology.closure_comp (hV.preimage hF).isClosed_compl a
  have hPc : IsClosed P := by
    refine isClosed_of_closure_subset ?_
    intro z hz
    have hzU := closure_mono (show P⊆U from inter_subset_left) hz
    have hzB := closure_minimal (show P⊆F ⁻¹' B from inter_subset_right)
      (hB.isClosed.preimage hF) hz
    exact ⟨(hUcl hzU).resolve_right (fun h=>h (hBV hzB)),hzB⟩
  exact isCompact_of_isClosed_isBounded hPc (hR.subset inter_subset_right)

theorem proper_inverse_island_component {d : ℕ} (hd : 2≤d) (c : ℂ)
    {V B : Set ℂ} (hV : IsOpen V) (hB : IsCompact B) (hBV : B⊆V)
    (hBc : IsPreconnected B) {a w : ℂ}
    (hw : w∈connectedComponentIn ((criticalIter d c) ⁻¹' V) a∩
      (criticalIter d c) ⁻¹' B)
    (hUnique : ∀ z∈connectedComponentIn ((criticalIter d c) ⁻¹' V) a,
      criticalIter d c z=criticalIter d c w→z=w) :
    let U := connectedComponentIn ((criticalIter d c) ⁻¹' V) a
    let P := U∩(criticalIter d c) ⁻¹' B
    IsCompact P ∧ IsConnected P ∧ P=connectedComponentIn ((criticalIter d c) ⁻¹' B) w := by
  dsimp only
  let F := criticalIter d c
  let U := connectedComponentIn (F ⁻¹' V) a
  let P := U∩F ⁻¹' B
  have hF : Continuous F := by unfold F criticalIter;fun_prop
  have hP := compact_inverse_cell_bush hd c hV hB hBV a
  have hPc : IsPreconnected P := compact_preimage_connected_of_one_fiber
    hF (criticalIter_isOpenMap hd c) ((hV.preimage hF).connectedComponentIn)
    hBc hP hw.1 hw.2 hUnique
  refine ⟨hP,⟨⟨w,hw⟩,hPc⟩,?_⟩
  apply subset_antisymm (hPc.subset_connectedComponentIn hw inter_subset_right)
  intro z hz
  have hzB := connectedComponentIn_subset _ _ hz
  have hUV : connectedComponentIn (F ⁻¹' B) w⊆U := by
    change _⊆connectedComponentIn (F ⁻¹' V) a
    rw [connectedComponentIn_eq hw.1]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hw.2) ((connectedComponentIn_subset _ _).trans (preimage_mono hBV))
  exact ⟨hUV hz,hzB⟩

/-- Every unramified actual inverse cell of a full bounded target
contains exactly one connected compact full inverse island for B. -/
theorem noncritical_inverse_cell_island {d : ℕ} (hd : 2≤d) (c : ℂ)
    {V B : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : IsBounded V) (hVf : IsPreconnected Vᶜ) (hc : c∉V)
    (hB : IsCompact B) (hBc : IsConnected B) (hBV : B⊆V)
    {a : ℂ} (ha : criticalIter d c a∈V) :
    let U := connectedComponentIn ((criticalIter d c) ⁻¹' V) a
    let P := U∩(criticalIter d c) ⁻¹' B
    BijOn (criticalIter d c) U V ∧ ∃ w∈P,IsCompact P ∧ IsConnected P ∧
      P=connectedComponentIn ((criticalIter d c) ⁻¹' B) w := by
  dsimp only
  let F := criticalIter d c
  let U := connectedComponentIn (F ⁻¹' V) a
  let P := U∩F ⁻¹' B
  have hBij := noncritical_component_bijective hd c hVo hVc hVb hVf hc ha
  obtain ⟨b,hb⟩ := hBc.nonempty
  obtain ⟨w,hw,he⟩ := hBij.surjOn (hBV hb)
  have hwP : w∈P := ⟨hw,by change criticalIter d c w∈B;rw [he];exact hb⟩
  exact ⟨hBij,w,hwP,proper_inverse_island_component hd c hVo hB hBV hBc.isPreconnected hwP
    (fun z hz he=>hBij.injOn hz hw he)⟩

/-- The actual critical inverse cell is the entire inverse domain,
and its critical-containing marked compact bush has only one island. -/
theorem critical_inverse_cell_island {d : ℕ} (hd : 2≤d) (c : ℂ)
    {V B : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hB : IsCompact B) (hBc : IsPreconnected B) (hBV : B⊆V) (hcB : c∈B) :
    let U := connectedComponentIn ((criticalIter d c) ⁻¹' V) 0
    let P := (criticalIter d c) ⁻¹' B
    U=(criticalIter d c) ⁻¹' V ∧ IsCompact P ∧ IsConnected P ∧
      P=connectedComponentIn ((criticalIter d c) ⁻¹' B) 0 := by
  dsimp only
  let F := criticalIter d c
  have h0 : F 0=c := criticalIter_zero (by omega) c
  have h0B : (0:ℂ)∈F ⁻¹' B := by change F 0∈B;rw [h0];exact hcB
  have h0V : (0:ℂ)∈F ⁻¹' V := hBV h0B
  have hC := critical_preimage_connected hd c hVo hVc (hBV hcB)
  have hEq : connectedComponentIn (F ⁻¹' V) 0=F ⁻¹' V :=
    subset_antisymm (connectedComponentIn_subset _ _) (hC.subset_connectedComponentIn h0V subset_rfl)
  have hUnique : ∀ z∈connectedComponentIn (F ⁻¹' V) 0,F z=F 0→z=0 := by
    intro z _ hz
    rw [h0] at hz
    change z^d+c=c at hz
    have hn : z^d=0 := by linear_combination hz
    exact (pow_eq_zero_iff (show d≠0 by omega)).mp hn
  have hw : (0:ℂ)∈connectedComponentIn (F ⁻¹' V) 0∩F ⁻¹' B :=
    ⟨mem_connectedComponentIn h0V,h0B⟩
  have hI := proper_inverse_island_component hd c hVo hB hBV hBc hw hUnique
  have he : connectedComponentIn (F ⁻¹' V) 0∩F ⁻¹' B=F ⁻¹' B := by
    rw [hEq,inter_eq_right.2 (preimage_mono hBV)]
  change IsCompact (connectedComponentIn (F ⁻¹' V) 0∩F ⁻¹' B) ∧ IsConnected (connectedComponentIn (F ⁻¹' V) 0∩F ⁻¹' B) ∧
    connectedComponentIn (F ⁻¹' V) 0∩F ⁻¹' B=connectedComponentIn (F ⁻¹' B) 0 at hI
  rw [he] at hI
  exact ⟨hEq,hI⟩

end GeneralMultibrot.ActualOldCellInverseIsland
