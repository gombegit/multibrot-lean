/- Removing entire true rays whose landings lie outside the closure
of the selected finite puzzle component cannot enlarge that
component.  Used for a physical periodic endpoint that itself lies
on the old divider portrait. -/
module
public import GeneralMultibrot.ActualPuzzleClosureRay
public import GeneralMultibrot.ActualPuzzleDomainMapping

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualPuzzleClosureRay
namespace GeneralMultibrot.ActualPrimitivePuzzleDeleteUnseenRays

theorem actual_remove_unseen_landed_rays {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d)(hx:x∈filledJuliaSet d c)
    {A B:Set ℂ}(hB:B⊆A)(hA:A.Finite)(hUnit:∀u∈A,‖u‖=1)
    (hLand:∀u∈A,∃z:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z))
    {H:ℝ}(hH:0<H)
    (hX:x∈puzzleRegion hd c A H)
    (hRemove:∀u∈A\B,∃z:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z)∧
      z∉closure (connectedComponentIn (puzzleRegion hd c A H) x)):
    connectedComponentIn (puzzleRegion hd c A H) x=
      connectedComponentIn (puzzleRegion hd c B H) x:=by
  let P:=puzzleRegion hd c A H
  let Q:=puzzleRegion hd c B H
  let U:=connectedComponentIn P x
  let V:=connectedComponentIn Q x
  have hPQ:P⊆Q:=by
    intro z hz
    exact ⟨hz.1,fun h=>hz.2 (by obtain ⟨u,hu,h⟩:=h;exact ⟨u,hB hu,h⟩)⟩
  have hUV:U⊆V:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hX) ((connectedComponentIn_subset _ _).trans hPQ)
  have hPo:IsOpen P:=(actual_puzzle_region_open_bounded hd hc hA hUnit hLand H).1
  have hVC:V∩closure U⊆P:=by
    intro z hz
    have hzQ:z∈Q:=connectedComponentIn_subset _ _ hz.1
    refine ⟨hzQ.1,?_⟩
    rintro ⟨u,hu,hcut⟩
    have huB:u∉B:=fun huB=>hzQ.2 ⟨u,huB,hcut⟩
    obtain ⟨b,hb,hOut⟩:=hRemove u ⟨hu,huB⟩
    rcases hcut with ⟨s,hs,he⟩|hL
    · exact hOut (actual_puzzle_component_closure_ray_landing hd hc hUnit hH hx
        (hUnit u hu) hb hs (he.symm ▸ hz.2))
    · exact hOut ((tendsto_nhds_unique hL hb) ▸ hz.2)
  exact subset_antisymm hUV
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn_of_inter_closure_subset
      hPo (mem_connectedComponentIn (hPQ hX)) hX hVC)

end GeneralMultibrot.ActualPrimitivePuzzleDeleteUnseenRays
