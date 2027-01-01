/- Exact finite envelope of the true old cell cuts by ALL
compatible dividing periodic phases. The actual fine
multi-star piece containing each finite orbit mark lies
inside its own original old marked cell. This proves the
disjointness needed for genuine finite QC point correction,
rather than assuming the compact flowers move. -/
module
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualB13FiniteMultiStarComparison
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_tower_old_phase_envelope {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ):
    ∀z∈marks d c T.p₀ T.q T.y T.X₀ n,
      actualLandedPhases d hd c z⊆dividingPhases d hd c (T.p n):=by
  intro z hz
  obtain ⟨A,B,hA,hB,hNe⟩:=(T.cell n).oldDividing z hz
  have hTwo:(actualLandedPhases d hd c z).Nontrivial:=
    ⟨phaseAngle A,⟨norm_phaseAngle A,hA⟩,phaseAngle B,⟨norm_phaseAngle B,hB⟩,hNe⟩
  apply full_dividing_subset hd _ hTwo
  intro u hu
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  rw[←hθ]
  apply ((T.cell n).oldFullReturn z hz).2 θ
  change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 z)
  rw[hθ]
  exact hu.2

theorem actual_tower_oldCuts_in_full_phase_envelope {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ):
    oldCuts d hd c (marks d c T.p₀ T.q T.y T.X₀ n)⊆
      completeRaySet hd c (dividingPhases d hd c (T.p n)):=by
  intro z hz
  obtain ⟨x,hx,hxz⟩:=mem_iUnion₂.1 hz
  obtain ⟨u,hu,hRay⟩:=mem_iUnion₂.1 hxz
  have hA:u∈dividingPhases d hd c (T.p n):=actual_tower_old_phase_envelope T n x hx hu
  rcases hRay with hEq|⟨t,ht,rfl⟩
  · have he:z=x:=mem_singleton_iff.1 hEq
    rw[he]
    exact ⟨u,hA,Or.inr hu.2⟩
  · exact ⟨u,hA,Or.inl ⟨t,ht,rfl⟩⟩

theorem actual_tower_fine_pieces_in_own_cells {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n j:ℕ){R:ℝ}(hR:0<R)(hR1:R≤1)
    (i:Fin (T.p n)):
    multiOrbitPiece hd c (T.p n) R j (i.val+1)⊆towerTerminalCell T n i:=by
  let A:=dividingPhases d hd c (T.p n)
  have hF:MapsTo (fun u:ℂ=>u^d) A A:=dividing_forward hd (T.p_pos n) hc
  have hA:A⊆pulledPhases d j A:=by
    intro u hu
    exact pulledPhases_mono_depth d hF (Nat.zero_le j) (show u∈pulledPhases d 0 A from
      ⟨hu.1.1,by simpa using hu⟩)
  have hCut:multiRegion hd c (T.p n) R j⊆(truncatedCuts d hd c (marks d c T.p₀ T.q T.y T.X₀ n) 1)ᶜ:=by
    intro z hz hzCut
    rcases hzCut with hOld|hOut
    · obtain ⟨u,hu,huLand⟩:=actual_tower_oldCuts_in_full_phase_envelope T n hOld
      exact hz.2 ⟨u,hA hu,huLand⟩
    · have hD:1≤(d:ℝ)^j:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
      have hLe:R/(d:ℝ)^j≤1:=(div_le_self hR.le hD).trans hR1
      exact not_le_of_gt hz.1 (hLe.trans hOut)
  have hOwn:criticalOrbit d c (i.val+1)∈towerTerminalCell T n i:=
    actual_tower_terminal_flower_in_cell T hc n i (actual_tower_prefix_point_mem_own_flower T n i)
  have he:=connectedComponentIn_eq hOwn
  change connectedComponentIn (multiRegion hd c (T.p n) R j) (criticalOrbit d c (i.val+1))⊆
    connectedComponentIn (truncatedCuts d hd c (marks d c T.p₀ T.q T.y T.X₀ n) 1)ᶜ ((T.cell n).sample i)
  rw[he]
  exact connectedComponentIn_mono _ hCut

theorem actual_tower_fine_pieces_pairwise_disjoint {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n j:ℕ){R:ℝ}(hR:0<R)(hR1:R≤1):
    Pairwise (Disjoint on fun i:Fin (T.p n)=>multiOrbitPiece hd c (T.p n) R j (i.val+1)):=by
  intro i k hik
  exact ((T.cell n).disjoint hik).mono (actual_tower_fine_pieces_in_own_cells T hc n j hR hR1 i)
    (actual_tower_fine_pieces_in_own_cells T hc n j hR hR1 k)

end GeneralMultibrot.ActualNormalizedFilledEnd
