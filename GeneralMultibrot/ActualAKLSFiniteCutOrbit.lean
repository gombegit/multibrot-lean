/- A true filled orbit either meets the backward fixed-mark orbit
or accumulates in an actual open depth-n puzzle cell. There is
no exceptional finite-vertex recurrence assumption. -/
module
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence
public import GeneralMultibrot.ActualMarkedLittleReturn
public import GeneralMultibrot.ActualNoncentralFirstKingdom

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualAKLSFiniteCutOrbit
set_option maxHeartbeats 2200000

/-- At a genuine filled point on the finite complete depth-n ray
cuts, the exact nth image is the original fixed star vertex. -/
theorem actual_puzzle_region_missing_filled_meets_mark {d:ℕ}(hd:2 ≤ d)
    {c b x:ℂ}(hc:c∈multibrotSet d){R:ℝ}(hR:0 < R)(n:ℕ)
    (hx:x∈filledJuliaSet d c)
    (hOut:x∉puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n)):
    (criticalIter d c)^[n] x=b:=by
  let f:=criticalIter d c
  let A:=actualLandedPhases d hd c b
  have hM:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by
    change z∈f⁻¹' filledJuliaSet d c
    rwa [preimage_filledJuliaSet hd c]
  have hFx:f^[n] x∈filledJuliaSet d c:=(hM.iterate n) hx
  have hNorm:∀u∈A,‖u‖=1:=fun _ hu=>hu.1
  have hCut:x∈completeRaySet hd c (pulledPhases d n A):=by
    by_contra h
    apply hOut
    refine ⟨?_,h⟩
    change greenPotential d c x < R/(d:ℝ)^n
    rw [greenPotential_zero_of_mem_filled hd hx]
    positivity
  rw [←completeRaySet_preimage_exact hd hc hNorm n] at hCut
  obtain ⟨u,hu,⟨t,ht,he⟩|hLand⟩:=hCut
  · have hG:=ray_green hd (globalChart d hd) hc hu.1 ht
    rw [he,greenPotential_zero_of_mem_filled hd hFx] at hG
    exact False.elim (ht.ne' hG.symm)
  · exact tendsto_nhds_unique hLand hu.2

/-- Every bounded orbit with all accumulation points on the
finite depth-n cuts has to hit the repelling star vertex. -/
theorem actual_orbit_open_puzzle_cluster_or_mark {d:ℕ}(hd:2 ≤ d)
    {c b x:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    {R:ℝ}(hR:0 < R)(n:ℕ)(hx:x∈filledJuliaSet d c):
    (∃j:ℕ,(criticalIter d c)^[j] x=b)∨
      ∃y∈puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n),
        MapClusterPt y atTop (fun j:ℕ=>(criticalIter d c)^[j] x):=by
  let f:=criticalIter d c
  let B:=puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n)
  let K:=filledJuliaSet d c
  let z:ℕ→ℂ:=fun j=>f^[j] x
  have hf:Continuous f:=by dsimp [f];fun_prop [criticalIter]
  have hM:MapsTo f K K:=fun w hw=>by
    change w∈f⁻¹' filledJuliaSet d c
    rwa [preimage_filledJuliaSet hd c]
  have hz(j:ℕ):z j∈K:=(hM.iterate j) hx
  by_cases he:∃y∈B,MapClusterPt y atTop z
  · exact Or.inr he
  left
  have hTail:Tendsto (fun j:ℕ=>f^[n] (z j)) atTop (𝓝 b):=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let O:=(f^[n])⁻¹' ball b ε
    have hOo:IsOpen O:=isOpen_ball.preimage (hf.iterate n)
    by_contra hNot
    have hFreq:∃ᶠ j in atTop,z j∉O:=not_eventually.1 hNot
    obtain ⟨y,hy,hCl⟩:=((isCompact_filledJuliaSet hd c).inter_right hOo.isClosed_compl).exists_mapClusterPt_of_frequently
      (l:=atTop) (f:=z) (hFreq.mono fun j hj=>⟨hz j,hj⟩)
    have hyOut:y∉B:=fun h=>he ⟨y,h,hCl⟩
    have heq:f^[n] y=b:=actual_puzzle_region_missing_filled_meets_mark hd hc.1 hR n hy.1 hyOut
    exact hy.2 (show y∈O from by change f^[n] y∈ball b ε;rw [heq];exact mem_ball_self hε)
  have hLim:Tendsto z atTop (𝓝 b):=by
    apply (tendsto_add_atTop_iff_nat n).1
    simpa only [z,←iterate_add_apply,Nat.add_comm n] using hTail
  have hbFix:orbitPoint d c b 1=b:=hb.periodic.2
  obtain ⟨O,hOo,hbO,hExp⟩:=local_repelling_mark hbFix (hc.2.1 b 1 ⟨by omega,hbFix⟩)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hLim.eventually (hOo.mem_nhds hbO))
  by_contra! hNo
  have hMono(k:ℕ):dist (z N) b ≤ dist (z (N+k)) b:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      have hne:z (N+k) ≠ b:=hNo _
      have he:=hExp (z (N+k)) (hN _ (by omega)) hne
      change dist (z (N+k)) b < dist (f (z (N+k))) b at he
      rw [←show z (N+k+1)=f (z (N+k)) from iterate_succ_apply' f _ x] at he
      exact ih.trans he.le
  have hLimD:Tendsto (fun k=>dist (z (N+k)) b) atTop (𝓝 0):=by
    have h: Tendsto (fun k=>z (N+k)) atTop (𝓝 b):=by
      simpa only [Function.comp_def,Nat.add_comm N] using hLim.comp (tendsto_add_atTop_nat N)
    simpa only [dist_self] using h.dist (show Tendsto (fun _:ℕ=>b) atTop (𝓝 b) from tendsto_const_nhds)
  exact not_le_of_gt (dist_pos.2 (hNo N)) (ge_of_tendsto' hLimD hMono)

end GeneralMultibrot.ActualAKLSFiniteCutOrbit
