/- Identify the literal complete finite old-star graph of a
normalized physical Phase-A tower with the true relative
slit puzzle region. Therefore its actual terminal flower
and its sole finite positive orbit mark lie in precisely
the component used by the original-plane dictionary.
No whole-circle or independently chosen cell is substituted. -/
module
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_complete_old_star_union_slit {d:ℕ}(hd:2≤d)(c:ℂ)(X:Set ℂ)(H:ℝ):
    puzzleRegion hd c (⋃x∈X,phases d hd c x) H=(truncatedCuts d hd c X H)ᶜ:=by
  have hCut:completeRaySet hd c (⋃x∈X,phases d hd c x)=oldCuts d hd c X:=by
    ext z
    constructor
    · rintro ⟨u,hu,hz⟩
      obtain ⟨x,hx,huX⟩:=mem_iUnion₂.1 hu
      refine mem_iUnion₂.2 ⟨x,hx,mem_iUnion₂.2 ⟨u,huX,?_⟩⟩
      rcases hz with ⟨t,ht,he⟩|hL
      · exact Or.inr ⟨t,ht,he⟩
      · exact Or.inl (tendsto_nhds_unique hL huX.2)
    · intro hz
      obtain ⟨x,hx,hz⟩:=mem_iUnion₂.1 hz
      obtain ⟨u,hu,hz⟩:=mem_iUnion₂.1 hz
      refine ⟨u,mem_iUnion₂.2 ⟨x,hx,hu⟩,?_⟩
      rcases hz with e|⟨t,ht,he⟩
      · exact Or.inr (e.symm ▸ hu.2)
      · exact Or.inl ⟨t,ht,he⟩
  rw[puzzleRegion,hCut,truncatedCuts]
  ext z
  simp[outer,not_le,and_comm]

theorem actual_tower_terminal_flower_subset_filled {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):
    T.K n i⊆filledJuliaSet d c:=by
  intro z hz
  obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
  have hwF:w∈filledJuliaSet d c:=littleCycle_subset_filled (T.p_pos (n+1)) _ 
    (mem_littleCycle.2 ⟨0,T.p_pos (n+1),w,hw,rfl⟩)
  have hf:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro w hw
    rwa[←preimage_filledJuliaSet hd c] at hw
  exact hf.iterate _ hwF

theorem actual_tower_terminal_model_slit {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n))
    {A:Set ℂ}(hA:A=⋃x∈marks d c T.p₀ T.q T.y T.X₀ n,phases d hd c x):
    let z:=criticalOrbit d c (i.val+1)
    let U:=puzzleRegion hd c A 1
    z∈U ∧ T.K n i⊆connectedComponentIn U z∧
      connectedComponentIn U z∩finitePostcritical d c (T.p n)={z}:=by
  intro z U
  let X:=marks d c T.p₀ T.q T.y T.X₀ n
  have hU:U=(truncatedCuts d hd c X 1)ᶜ:=by
    dsimp[U,X];rw[hA,actual_complete_old_star_union_slit]
  have hMark:z∈towerTerminalCell T n i:=
    actual_tower_terminal_flower_in_cell T hc n i (actual_tower_prefix_point_mem_own_flower T n i)
  have hz:z∈U:=by
    rw[hU]
    exact connectedComponentIn_subset _ _ hMark
  have hEq:connectedComponentIn U z=towerTerminalCell T n i:=by
    rw[hU]
    exact (connectedComponentIn_eq hMark).symm
  refine ⟨hz,?_,?_⟩
  · rw [hEq]
    exact actual_tower_terminal_flower_in_cell T hc n i
  · rw[hEq]
    exact actual_tower_terminal_cell_sole_prefix T hc n i

end GeneralMultibrot.ActualNormalizedFilledEnd
