/- SOURCE ONLY. Finite bridges between successive literal
tower divider seeds: the interiors are actual external
rank caps, hence avoid the FULL later flower union and the
entire positive orbit. All forward images are literal caps.
No assertion of containment in an old metric collar. -/
module
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
public import GeneralMultibrot.ActualB13FiniteCapChains
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualB13RefinementSeedCutObstruction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

abbrev actual_E_seed {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ):ℂ:=(T.cell (n+2)).y

def actual_divider_bridge {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(A:ℕ→ℝ)(H:ℝ)(n:ℕ):ℝ→ℂ:=
  directPhysicalRankCap hd c (actual_E_seed T n) (actual_E_seed T (n+1)) (A n) (A (n+1)) H

theorem actual_E_seed_periodic {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ):
    ExactPeriodicPoint d c (actual_E_seed T n) (T.p (n+1)):=
  (actual_next_state_anchor hd (T.qBound (n+1)).1 (T.yPeriod (n+1))
    (T.L (n+1)) (T.L (n+2)) (T.cell (n+1)) (T.cell (n+2))).1

theorem actual_E_seed_forward_safe {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n i:ℕ):
    (criticalIter d c)^[i] (actual_E_seed T n)∉positivePostcritical d c:=
  actual_preperiodic_forward_avoids_postcritical hc (T.p_pos (n+1))
    (m:=0) (by simpa only[Function.iterate_zero,id_eq,orbitPoint] using (actual_E_seed_periodic T n).periodic.2) i

theorem actual_tower_flower_in_filled_for_bridges
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):
    T.K n i⊆filledJuliaSet d c:=by
  have hK:littleFill (T.L (n+1))⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled (T.p_pos (n+1)) _ (mem_littleCycle.2 ⟨0,T.p_pos (n+1),z,hz,rfl⟩)
  have hF:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    change z∈(criticalIter d c)⁻¹'filledJuliaSet d c
    rwa[preimage_filledJuliaSet hd c]
  intro z hz
  obtain ⟨j,u,hu,rfl⟩:=mem_iUnion.1 hz
  exact (hF.iterate (j.val*T.p n+i.val+1)) (hK hu)

theorem actual_direct_rank_cap_full_path
    {d:ℕ}(hd:2≤d){c x y:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}(hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c y)(hH:0<H)
    {Z:Set ℂ}(hZ:Z⊆filledJuliaSet d c)(hx:x∉Z)(hy:y∉Z):
    FullPath Zᶜ x y (directPhysicalRankCap hd c x y A B H):=by
  obtain ⟨G,hCont,hG0,hG1,hEnd,hSafe⟩:=
    actual_direct_physical_rank_cap_height_homotopy hd hc hA hB hH hH hZ hx hy
  refine ⟨(hCont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht=>⟨zI,ht⟩)).congr (fun t ht=>(hG0 t ht).symm),?_,?_,?_⟩
  · intro t ht
    rw[←hG0 t ht]
    exact hSafe (0,t) ⟨zI,ht⟩
  · simp[directPhysicalRankCap]
  · simp[directPhysicalRankCap]

/-- Even the entire NEXT level flower UNION is avoided at
every proper bridge point, including its fixed starting
divider. The terminal divider is intentionally allowed. -/
theorem actual_divider_bridge_forward_avoids_next_flower_union
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(A:ℕ→ℝ){H:ℝ}(hH:0<H)(n i:ℕ):
    MapsTo ((criticalIter d c)^[i]∘actual_divider_bridge T A H n)
      I₀ (⋃j:Fin (T.p (n+2)),T.K (n+2) j)ᶜ:=by
  intro t ht hz
  obtain ⟨j,hj⟩:=mem_iUnion.1 hz
  have hF:=actual_direct_physical_rank_cap_forward hd hc.1
    (x:=actual_E_seed T n) (y:=actual_E_seed T (n+1)) (A:=A n) (B:=A (n+1)) hH i t (landed_sub ht)
  change (criticalIter d c)^[i] (actual_divider_bridge T A H n t)∈T.K (n+2) j at hj
  rw[actual_divider_bridge,hF] at hj
  by_cases e:t=0
  · rw[e,show directPhysicalRankCap hd c
        ((criticalIter d c)^[i] (actual_E_seed T n)) ((criticalIter d c)^[i] (actual_E_seed T (n+1)))
        ((d:ℝ)^i*A n) ((d:ℝ)^i*A (n+1)) ((d:ℝ)^i*H) 0=
        (criticalIter d c)^[i] (actual_E_seed T n) from by simp[directPhysicalRankCap]] at hj
    exact actual_fixed_E_seed_forward_not_in_later_open_cell T n (n+2) le_rfl i j
      (actual_tower_terminal_flower_in_cell T hc (n+2) j hj)
  · have hPot:0<(d:ℝ)^i*H*directCapPotential t:=mul_pos
      (mul_pos (pow_pos (by positivity) _) hH) (directCapPotential_mem
        ⟨lt_of_le_of_ne ht.1 (Ne.symm e),ht.2⟩).1
    have hNo:t≠1:=ne_of_lt ht.2
    have hGreen:=directPhysicalStrip_green hd hc.1
      (q:=((d:ℝ)^i*H*directCapPotential t,directCapAngle ((d:ℝ)^i*A n) ((d:ℝ)^i*A (n+1)) t)) hPot
    have hFill:=actual_tower_flower_in_filled_for_bridges T (n+2) j hj
    simp only[directPhysicalRankCap,e,hNo,if_false] at hFill
    rw[greenPotential_zero_of_mem_filled hd hFill] at hGreen
    exact hPot.ne' hGreen.symm

theorem actual_divider_bridge_full_horizon_path
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(A:ℕ→ℝ)
    (hA:∀n,A n∈landingAngles d hd c (actual_E_seed T n)){H:ℝ}(hH:0<H)(n M:ℕ):
    FullPath (horizonPunctures d c M)ᶜ (actual_E_seed T n) (actual_E_seed T (n+1))
      (actual_divider_bridge T A H n):=by
  have hSafe(k:ℕ):actual_E_seed T k∉horizonPunctures d c M:=horizonPunctures_iff.2
    (fun i hi he=>actual_E_seed_forward_safe T hc k i (finitePostcritical_subset_positive d c M he))
  exact actual_direct_rank_cap_full_path hd hc.1 (hA n) (hA (n+1)) hH
    (horizonPunctures_subset_filled hd hc.1) (hSafe n) (hSafe (n+1))

theorem actual_divider_bridge_forward_full_postcritical_path
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(A:ℕ→ℝ)
    (hA:∀n,A n∈landingAngles d hd c (actual_E_seed T n)){H:ℝ}(hH:0<H)(n i:ℕ):
    FullPath (positivePostcritical d c)ᶜ
      ((criticalIter d c)^[i] (actual_E_seed T n))
      ((criticalIter d c)^[i] (actual_E_seed T (n+1)))
      ((criticalIter d c)^[i]∘actual_divider_bridge T A H n):=by
  let C:=directPhysicalRankCap hd c ((criticalIter d c)^[i] (actual_E_seed T n))
    ((criticalIter d c)^[i] (actual_E_seed T (n+1))) ((d:ℝ)^i*A n) ((d:ℝ)^i*A (n+1)) ((d:ℝ)^i*H)
  have hC:FullPath (positivePostcritical d c)ᶜ
      ((criticalIter d c)^[i] (actual_E_seed T n))
      ((criticalIter d c)^[i] (actual_E_seed T (n+1))) C:=
    actual_direct_rank_cap_full_path hd hc.1
      (phase_lands_iterate hd hc.1 (hA n) i) (phase_lands_iterate hd hc.1 (hA (n+1)) i)
      (mul_pos (pow_pos (by positivity) _) hH)
      (actual_positive_postcritical_in_filled hd hc.1)
      (actual_E_seed_forward_safe T hc n i) (actual_E_seed_forward_safe T hc (n+1) i)
  have he:EqOn ((criticalIter d c)^[i]∘actual_divider_bridge T A H n) C I₁:=
    fun t ht=>actual_direct_physical_rank_cap_forward hd hc.1 hH i t ht
  exact ⟨hC.1.congr he,fun t ht=>(he ht).symm ▸ hC.2.1 ht,
    (he zI).trans hC.2.2.1,(he oI).trans hC.2.2.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
