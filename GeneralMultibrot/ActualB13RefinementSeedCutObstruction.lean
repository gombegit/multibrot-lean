/- SOURCE ONLY. At the later full old-mark refinement the
already fixed E divider is itself an actual cut vertex.
Every forward occurrence remains a true old mark at every
later level. Thus one cannot fix the larger puncture census
by requiring the already chosen connector on the entire
closed parameter interval to lie in an open refined cell. -/
module
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualOldStarMarks
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_B13_marks_monotone {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B):Monotone (marks d c T.p₀ T.q T.y T.X₀):=by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem actual_fixed_E_seed_forward_in_later_marks
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n M:ℕ)(hM:n+2≤M)(k:ℕ):
    (criticalIter d c)^[k] (T.cell (n+2)).y∈marks d c T.p₀ T.q T.y T.X₀ M:=by
  let i₀:Fin (T.p (n+2)):=⟨0,T.p_pos (n+2)⟩
  have hY:(T.cell (n+2)).y∈marks d c T.p₀ T.q T.y T.X₀ (n+2):=by
    have hm:(T.cell (n+2)).y∈marks d c T.p₀ T.q T.y T.X₀ (n+2)∩
      ((criticalIter d c)^[i₀.val+1] '' littleFill (T.L (n+2))):=by
      rw[(T.cell (n+2)).contact i₀]
      simp[i₀]
    exact hm.1
  exact actual_B13_marks_monotone T hM (((T.cell (n+2)).oldMap.iterate k) hY)

theorem actual_fixed_E_seed_forward_in_later_cuts
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n M:ℕ)(hM:n+2≤M)(k:ℕ):
    (criticalIter d c)^[k] (T.cell (n+2)).y∈
      oldCuts d hd c (marks d c T.p₀ T.q T.y T.X₀ M):=by
  let z:ℂ:=(criticalIter d c)^[k] (T.cell (n+2)).y
  have hz:z∈marks d c T.p₀ T.q T.y T.X₀ M:=
    actual_fixed_E_seed_forward_in_later_marks T n M hM k
  obtain ⟨A,B,hA,hB,hNe⟩:=(T.cell M).oldDividing z hz
  have hPh:(phases d hd c z).Nonempty:=⟨phaseAngle A,norm_phaseAngle A,hA⟩
  exact mem_iUnion₂.2 ⟨z,hz,star_center_mem hPh⟩

theorem actual_fixed_E_seed_forward_not_in_later_open_cell
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n M:ℕ)(hM:n+2≤M)(k:ℕ)(i:Fin (T.p M)):
    (criticalIter d c)^[k] (T.cell (n+2)).y∉towerTerminalCell T M i:=by
  intro hz
  have hz':(criticalIter d c)^[k] (T.cell (n+2)).y∈
      (truncatedCuts d hd c (marks d c T.p₀ T.q T.y T.X₀ M) 1)ᶜ:=
    connectedComponentIn_subset _ _ hz
  exact hz' (Or.inl (actual_fixed_E_seed_forward_in_later_cuts T n M hM k))

theorem actual_fixed_terminal_no_entire_closed_path_in_later_open_cell
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n M:ℕ)(hM:n+2≤M)(k:ℕ)(i:Fin (T.p M))
    {g:ℝ→ℂ}(hg:g 0=(T.cell (n+2)).y):
    ¬ MapsTo ((criticalIter d c)^[k]∘g) (Icc (0:ℝ) 1) (towerTerminalCell T M i):=by
  intro h
  have hz:=h (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  change (criticalIter d c)^[k] (g 0)∈towerTerminalCell T M i at hz
  rw[hg] at hz
  exact actual_fixed_E_seed_forward_not_in_later_open_cell T n M hM k i hz

end GeneralMultibrot.ActualNormalizedFilledEnd
