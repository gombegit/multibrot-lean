/-
Private general-degree Multibrot AL S4. Actual one physical unicritical
step on a genuine full compact inverse island has exactly degree d if
the target contains c, otherwise degree 1. This concerns exact local
component fiber cardinality, not the global d^t bound.
-/
module
public import GeneralMultibrot.ActualOldCellInverseIsland
public import GeneralMultibrot.CanonicalFanNeighborhood
public import GeneralMultibrot.CanonicalPhysicalDomainTopology

@[expose] public section
open Set Filter Topology Complex Function Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualOldCellInverseIsland GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualFineIslandLocalDegree
set_option maxHeartbeats 1300000

/-- Actual full open connected bounded collar-neighborhood of a full
compact continuum, inside any prescribed open neighborhood. -/
theorem actual_connected_full_neighborhood {K V:Set ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hV:IsOpen V)(hKV:K⊆V):
    ∃O:Set ℂ,IsOpen O∧IsPreconnected O∧IsBounded O∧IsPreconnected Oᶜ∧K⊆O∧O⊆V:=by
  obtain ⟨A,hAo,hAb,hAf,hKA,hAV⟩:=full_open_neighborhood hK hKc hKf hKn hV hKV
  obtain ⟨z,hz⟩:=hKn.nonempty
  let O:=connectedComponentIn A z
  have hOo:IsOpen O:=hAo.connectedComponentIn
  have hOb:IsBounded O:=hAb.subset (connectedComponentIn_subset _ _)
  have hOs:IsSimplyConnected O:=simply_connected_component_full_complement hAo hAb hAf (hKA hz)
  exact ⟨O,hOo,isPreconnected_connectedComponentIn,hOb,bounded_simplyConnected_full hOo hOs hOb,
    hKc.subset_connectedComponentIn hz hKA,(connectedComponentIn_subset _ _).trans hAV⟩

/-- Exact actual shape of the inverse component, before fiber counting.
Critical target: the full d-fold physical inverse is one compact island.
Noncritical target: precisely one actual inverse branch covers it. -/
theorem actual_one_step_fine_island_shape {d:ℕ}(hd:2≤d)(c:ℂ)
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    {x:ℂ}(hx:criticalIter d c x∈B):
    let A:=connectedComponentIn ((criticalIter d c) ⁻¹'B) x
    (c∈B→A=(criticalIter d c) ⁻¹'B)∧(c∉B→BijOn (criticalIter d c) A B):=by
  let F:=criticalIter d c
  let A:=connectedComponentIn (F ⁻¹'B) x
  constructor
  · intro hc
    obtain ⟨V,hVo,hVc,hVb,hVf,hBV,_⟩:=actual_connected_full_neighborhood hB hBc.isPreconnected hBf hBn isOpen_univ (subset_univ _)
    obtain ⟨_,_,_,hP⟩:=critical_inverse_cell_island hd c hVo hVc hB hBc.isPreconnected hBV hc
    exact (connectedComponentIn_eq (show x∈connectedComponentIn (F ⁻¹'B) 0 from hP ▸ hx)).symm.trans hP.symm
  · intro hc
    obtain ⟨V,hVo,hVc,hVb,hVf,hBV,hV⟩:=actual_connected_full_neighborhood hB hBc.isPreconnected hBf hBn
      isClosed_singleton.isOpen_compl (show B⊆({c}:Set ℂ)ᶜ from fun z hz h=>hc ((mem_singleton_iff.mp h) ▸ hz))
    have hnc:c∉V:=fun h=>hV h (mem_singleton c)
    let U:=connectedComponentIn (F ⁻¹'V) x
    obtain ⟨hBij,v,hv,_,_,hP⟩:=noncritical_inverse_cell_island hd c hVo hVc hVb hVf hnc hB hBc hBV (hBV hx)
    have hxP:x∈U∩F ⁻¹'B:=⟨mem_connectedComponentIn (hBV hx),hx⟩
    have hEq:A=U∩F ⁻¹'B:=by
      have he:connectedComponentIn (F ⁻¹'B) v=connectedComponentIn (F ⁻¹'B) x:=connectedComponentIn_eq (hP ▸ hxP)
      exact he.symm.trans hP.symm
    change BijOn F A B
    rw [hEq]
    refine ⟨inter_subset_right,hBij.injOn.mono inter_subset_left,?_⟩
    intro w hw
    obtain ⟨z,hz,he⟩:=hBij.surjOn (hBV hw)
    exact ⟨z,⟨hz,show F z∈B by change criticalIter d c z∈B;rw [he];exact hw⟩,he⟩

/-- Every actual regular fiber inside a single full compact inverse
component has cardinal d or 1, exactly according to the physical
critical-value membership of its target island. -/
theorem actual_one_step_fine_island_degree {d:ℕ}(hd:2≤d)(c:ℂ)
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    {x:ℂ}(hx:criticalIter d c x∈B){w:ℂ}(hw:w∈B)(hwc:w≠c):
    let A:=connectedComponentIn ((criticalIter d c) ⁻¹'B) x
    {z:ℂ|z∈A∧criticalIter d c z=w}.ncard=(if c∈B then d else 1):=by
  classical
  let F:=criticalIter d c
  let A:=connectedComponentIn (F ⁻¹'B) x
  change {z:ℂ|z∈A∧F z=w}.ncard=(if c∈B then d else 1)
  obtain ⟨hCrit,hReg⟩:=actual_one_step_fine_island_shape hd c hB hBc hBf hBn hx
  by_cases hc:c∈B
  · rw [if_pos hc]
    have hEq:A=F ⁻¹'B:=hCrit hc
    rw [show {z:ℂ|z∈A∧F z=w}={z:ℂ|F z=w} by
      ext z;constructor
      · exact And.right
      · intro hz;exact ⟨by rw [hEq];change F z∈B;rw [hz];exact hw,hz⟩]
    rw [Set.ncard_ofPred]
    exact criticalIter_fiber_natCard d (by omega) c w hwc
  · rw [if_neg hc]
    have hBij:=hReg hc
    obtain ⟨z,hz,hzF⟩:=hBij.surjOn hw
    rw [show {z':ℂ|z'∈A∧F z'=w}={z} by
      ext z';constructor
      · intro h
        exact mem_singleton_iff.mpr (hBij.injOn h.1 hz (h.2.trans hzF.symm))
      · intro h
        rw [mem_singleton_iff.mp h]
        exact ⟨hz,hzF⟩,ncard_singleton]

end GeneralMultibrot.ActualFineIslandLocalDegree
