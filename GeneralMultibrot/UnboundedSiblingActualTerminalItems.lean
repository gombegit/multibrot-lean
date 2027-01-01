/- Integrate the verified actual §21 record fields with the genuine
terminal-chain estimate; no synthetic ray profile or root-Julia model. -/
module
public import GeneralMultibrot.UnboundedSiblingActualItem
public import GeneralMultibrot.SatelliteActualTerminalChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks Entry InjDisks)
open ParamRays (Full coord)
open ActualSibling19 (CenterSeed)
open ActualParamRayExterior
open SatelliteChains (Consts)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2300000

theorem actual_terminal_items (hC:0<C)
    {𝓒:Set (Sat C Λ)}{D:∀ Z∈𝓒,Disks Z}
    (hSeed:CenterSeed D)(hI:InjDisks 𝓒 D)(hE:Entry 𝓒)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {θ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀:ℝ}
    (hθ:0<θ)(hθ1:θ<1)(hRT:0≤RT)(hC₀:0≤C₀)(hC₁₇:0≤C₁₇)(hC₈:1≤C₈)(hC₁':0<C₁'):
    ∃ p₀ k₀ N:ℕ,∀ i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀,
      p₀ ≤ i.W.p → k₀ ≤ i.X.k → N ≤ i.W.q →
      (∀ t:ℝ,(i.W.q:ℝ)-4≤t→∃ T:ℂ,RT<‖T‖∧i.c t=coord i.X.Y.ψ T∧
        ‖T-(i.W.q:ℂ)‖<(i.W.q:ℝ)^(1/4:ℝ)) := by
  obtain ⟨K,hKθ,hKRT,hKC₀,hKC₁₇,hKC₈,hKC₁',hKC₂₄,N,hRay⟩:=
    ray_items hC ElementarySchottkyConsequences.schottky hSeed hI hE hΦ hθ hθ1 hRT hC₀ hC₁₇ hC₈ hC₁'
  let ι:=Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀
  obtain ⟨p₀,k₀,hTerm⟩:=SatelliteActualTerminalChain.actual_terminal_chain_from_ray hC
    (fun i:ι=>i.X.Y) (fun i=>i.cycle) K
  refine ⟨p₀,k₀,N,fun i hp hk hq t ht=>?_⟩
  have hR:=hRay i hq
  obtain ⟨hAll,_⟩:=hTerm i hk i.W.p hp i.W.q _ _ _ _ _ _ _ hR
  obtain ⟨T,hT,hc,hTb⟩:=hAll t ht
  exact ⟨T,by rwa [←hKRT],hc,hTb⟩
end GeneralMultibrot.ActualSibling21
