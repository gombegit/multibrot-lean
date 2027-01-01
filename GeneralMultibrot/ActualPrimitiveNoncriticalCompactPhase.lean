/- Actual injectivity of polynomial on an arbitrary connected compact
inverse branch of a noncritical full compact target. No local
connectivity or polynomial-like source assumptions. -/
module
public import GeneralMultibrot.CanonicalFanNeighborhood
public import GeneralMultibrot.FatouComponentCover
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveNoncriticalCompactPhase
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_noncritical_compact_injective {d:ℕ}(hd:0<d)(c:ℂ)
    {B C:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hc:c∉B)(hC:IsPreconnected C)(hMap:MapsTo (criticalIter d c) C B):
    InjOn (criticalIter d c) C:=by
  obtain ⟨O,hO,hOb,hOf,hBO,hOc⟩:=full_open_neighborhood hB hBc hBf hBn
    isClosed_singleton.isOpen_compl (show B⊆({c}:Set ℂ)ᶜ from fun z hz he=>hc ((mem_singleton_iff.mp he) ▸ hz))
  have hcO:c∉O:=fun h=>hOc h (mem_singleton c)
  let F:=criticalIter d c
  have hFo:IsOpen (F⁻¹'O):=hO.preimage (by unfold F criticalIter;fun_prop)
  have hCO:C⊆F⁻¹'O:=fun z hz=>hBO (hMap hz)
  intro x hx y hy hEq
  let W:=connectedComponentIn (F⁻¹'O) x
  have hCW:C⊆W:=hC.subset_connectedComponentIn hx hCO
  have hPath:IsPathConnected W:=(hFo.connectedComponentIn).isConnected_iff_isPathConnected.mp
    ⟨⟨x,hCW hx⟩,isPreconnected_connectedComponentIn⟩
  let J:=hPath.joinedIn x (hCW hx) y (hCW hy)
  have hPow:x^d=y^d:=by change x^d+c=y^d+c at hEq;exact add_right_cancel hEq
  exact GeneralMultibrot.FatouComponentCover.power_lift_closed_of_full hd hOb hOf hcO
    J.somePath hPow (fun t=>show F (J.somePath t)∈O from connectedComponentIn_subset (F⁻¹'O) x (J.somePath_mem t))
end GeneralMultibrot.ActualPrimitiveNoncriticalCompactPhase
