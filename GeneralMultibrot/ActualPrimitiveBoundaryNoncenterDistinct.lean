/- Actual noncenter attracting model labels distinct from a boundary
label and nonzero, with their exact period/marked point. The only
density used is boundary-center density. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryNoncenterSequence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBoundaryNoncenterSequence
namespace GeneralMultibrot.ActualPrimitiveBoundaryNoncenterDistinct
set_option autoImplicit false

theorem actual_boundary_noncenter_distinct
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d)):
    y≠0∧∃labels:ℕ→ℂ,∃p:ℕ→ℕ,∃w:ℕ→ℂ,
      (∀j,labels j∈multibrotSet d)∧(∀j,labels j≠y)∧(∀j,labels j≠0)∧
      Tendsto labels atTop (𝓝 y)∧
      (∀j,ExactPeriodicPoint d (labels j) (w j) (p j))∧
      (∀j,‖cycleMultiplier d (labels j) (w j) (p j)‖<1)∧
      (∀j,cycleMultiplier d (labels j) (w j) (p j)≠0):=by
  have h0Att:HasAttractingCycle d 0:=by
    refine ⟨1,0,⟨by norm_num,?_⟩,?_⟩
    · simp[orbitPoint,criticalIter,zero_pow (by omega:d≠0)]
    · rw[cycleMultiplier_one,zero_pow (by omega:d-1≠0),mul_zero,norm_zero]
      norm_num
  have h0I:(0:ℂ)∈interior (multibrotSet d):=attracting_mem_interior_multibrotSet hd h0Att
  have hy0:y≠0:=fun he=>Set.disjoint_left.mp disjoint_interior_frontier h0I (he ▸ hy)
  obtain ⟨c,hNC,hc,hLim⟩:=actual_boundary_noncenter_sequence hd hy
  choose p w hPer hPos hAtt using hNC
  have hcNe(j:ℕ):c j≠y:=by
    intro he
    have hI:c j∈interior (multibrotSet d):=attracting_mem_interior_multibrotSet hd
      ⟨p j,w j,(hPer j).periodic,hAtt j⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier hI (he.symm ▸ hy)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hLim.eventually_ne hy0)
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun j k hjk=>by dsimp[η];omega
  exact ⟨hy0,c∘η,p∘η,w∘η,fun j=>hc (η j),fun j=>hcNe (η j),
    fun j=>hN _ (by dsimp[η];omega),hLim.comp hη.tendsto_atTop,
    fun j=>hPer (η j),fun j=>hAtt (η j),fun j=>norm_pos_iff.1 (hPos (η j))⟩
end GeneralMultibrot.ActualPrimitiveBoundaryNoncenterDistinct
