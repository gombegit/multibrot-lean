/-
Strictly preperiodic marks with a high-period eventual cycle are
protected from every lower-period ancestor divider, just as periodic
marks are. The full actual finite-cut side transfer holds for these
marks at all orbit indices. This is needed to identify the dense
inverse accessibility of a normalized little Julia set.
-/
module
public import GeneralMultibrot.ActualPairedSatelliteCensus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualPairedSatelliteState
namespace GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
set_option maxHeartbeats 3000000

/-- Eventual exact cycle period is inherited by all later orbit marks,
so no orbit position, even before the eventual cycle, can meet an
earlier divider of a different exact period. -/
theorem actual_eventual_cycle_avoids_lower_period {d k p t:ℕ} {c z x:ℂ}
    (hz:ExactPeriodicPoint d c (orbitPoint d c z k) p)
    (hx:ExactPeriodicPoint d c x t) (hne:p≠t) :
    ∀j:ℕ,orbitPoint d c z j≠x:=by
  intro j hj
  rcases le_total j k with h|h
  · have e:=exact_periodic_shift hx (k-j)
    have hEq:orbitPoint d c x (k-j)=orbitPoint d c z k:=by
      rw [←hj,←orbitPoint_add,Nat.sub_add_cancel h]
    rw [hEq] at e
    exact hne (hz.2.symm.trans e.2)
  · have e:=exact_periodic_shift hz (j-k)
    have hEq:orbitPoint d c (orbitPoint d c z k) (j-k)=x:=by
      rw [←orbitPoint_add,Nat.sub_add_cancel h,hj]
    rw [hEq] at e
    exact hne (e.2.symm.trans hx.2)

/-- If a common actual eventual phase lands at z and w, any exact
eventual cycle period after a sufficiently late orbit time agrees. -/
theorem actual_common_eventual_cycle_period {d m r k p:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d m r) (hm:m≤k)
    (hz:ExactPeriodicPoint d a (orbitPoint d a z k) p)
    (hza:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w)) :
    ExactPeriodicPoint d b (orbitPoint d b w k) p:=by
  have hV:u^(d^k)∈eventualPhaseSet d 0 r:=by
    refine ⟨by simp [norm_pow,hu.1],?_⟩
    have e:=eventualPhaseSet_of_early_periodicity (d:=d) (m:=k) (j:=m) hm hu.1 hu.2
    simpa using e.2
  exact actual_common_periodic_landing_exact_period hd hr ha hb hCut hV
    (image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza)
    (image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb) hz

/-- Full actual physical side transfer for every iterate of any
genuine eventual mark with higher eventual exact period. -/
theorem actual_eventual_higher_mark_ancestor_side_equiv {d m r s k p t:ℕ} (hd:2≤d) (hr:0<r) (hs:0<s)
    {a b z w u x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d m r) (hz:ExactPeriodicPoint d a (orbitPoint d a z k) p)
    (hx:ExactPeriodicPoint d a x t) (hpt:t<p)
    (hza:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 s) (hB:phaseAngle B∈eventualPhaseSet d 0 s) (j:ℕ):
    orbitPoint d a z j∈gapSector hd a x A B↔orbitPoint d b w j∈gapSector hd b y A B:=by
  let v:=u^(d^j)
  let N:=r*s
  have hN:0<N:=Nat.mul_pos hr hs
  have hv:v∈eventualPhaseSet d m N:=eventualPhaseSet_period_mul (eventualPhaseSet_pow_forward hu j) s
  have lift (η:ℂ)(hη:η∈eventualPhaseSet d 0 s):η∈eventualPhaseSet d m N:=by
    have e:η∈eventualPhaseSet d 0 N:=by dsimp [N];rw [Nat.mul_comm];exact eventualPhaseSet_period_mul hη r
    exact eventualPhaseSet_of_early_periodicity (d:=d) (m:=m) (j:=0) (Nat.zero_le m) e.1 e.2
  have haV:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 j hza
  have hbV:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 j hwb
  have hAvoid:orbitPoint d a z j≠x:=actual_eventual_cycle_avoids_lower_period hz hx hpt.ne' j
  have hAvoidA:¬ActualColand d hd a (phaseAngle A) v:=by
    rintro ⟨v',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique haV h2).trans (tendsto_nhds_unique h1 hAa))
  have hAvoidB:¬ActualColand d hd a (phaseAngle B) v:=by
    rintro ⟨v',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique haV h2).trans (tendsto_nhds_unique h1 hBa))
  have he:=actual_shared_ray_pair_marked_endpoint_side hd hN ha hb hCut hAB hB1 hAa hBa hAb hBb (lift _ hA) (lift _ hB) hv hAvoidA hAvoidB
  rwa [landingPoint_eq haV,landingPoint_eq hbV] at he

/-- Stronger tracked-pair invariant: membership transfers for every
genuine eventual phase whose eventual precise global cycle period is
at least the current return period. -/
def EventualMarkTransfer {d n:ℕ} (hd:2≤d) (a b:ℂ) (K K':Set ℂ):Prop:=
  ∀ {m r k p:ℕ},0<r→m≤k→n≤p→∀{u z w:ℂ},
    u∈eventualPhaseSet d m r→ExactPeriodicPoint d a (orbitPoint d a z k) p→
    Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z) →
    Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w) →
    z∈K→w∈K'

theorem eventualMarkTransfer_periodic {d n:ℕ} {hd:2≤d} {a b:ℂ} {K K':Set ℂ}
    (h:EventualMarkTransfer (n:=n) hd a b K K') :
    ∀ {r p:ℕ},0<r→n≤p→∀{u z w:ℂ},u∈eventualPhaseSet d 0 r→ExactPeriodicPoint d a z p→
      Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z) →
      Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w) →
      z∈K→w∈K':=by
  intro r p hr hp u z w hu hz hza hwb hK
  exact h hr (show 0≤0 from le_rfl) hp hu (by simpa [orbitPoint] using hz) hza hwb hK

theorem actual_global_filled_eventualMarkTransfer {d:ℕ} (hd:2≤d) {a b:ℂ} (hb:b∈RepellingInfinite d):
    EventualMarkTransfer (n:=1) hd a b (filledJuliaSet d a) (filledJuliaSet d b):=by
  intro m r k p hr hmk hp u z w hu hz hza hwb hK
  have he:=actual_eventual_landingPoint_in_filled hd hr hb.1 hu
  rwa [landingPoint_eq hwb] at he

/-- Propagate the stronger eventual-mark transfer via exact physical
survivor characterizations at any relative satellite step (including
the initial global fill as period-one parent). -/
theorem actual_next_eventualMarkTransfer {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {K K' C C':Set ℂ} (hOld:EventualMarkTransfer (n:=n) hd a b K K')
    (hNest:C⊆K)
    (hx:ExactPeriodicPoint d a x n) (hy:ExactPeriodicPoint d b y n)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 (n*q))
    (hB:phaseAngle B∈eventualPhaseSet d 0 (n*q))
    (hSurvA:∀z∈K,(∀j:ℕ,orbitPoint d a z (n+n*q*j)≠x)→
      (z∈C↔∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a x A B))
    (hSurvB:∀w∈K',(∀j:ℕ,orbitPoint d b w (n+n*q*j)≠y)→
      (w∈C'↔∀j:ℕ,orbitPoint d b w (n+n*q*j)∈gapSector hd b y A B)) :
    EventualMarkTransfer (n:=n*q) hd a b C C':=by
  intro m r k p hr hmk hp u z w hu hz hza hwb hzC
  have hnq:n<n*q:=by have he:=Nat.mul_le_mul_left n hq;omega
  have hnp:n<p:=hnq.trans_le hp
  have hwK:=hOld hr hmk hnp.le hu hz hza hwb (hNest hzC)
  have hw:=actual_common_eventual_cycle_period hd hr ha hb hCut hu hmk hz hza hwb
  have hAvoidA(j:ℕ):orbitPoint d a z (n+n*q*j)≠x:=actual_eventual_cycle_avoids_lower_period hz hx hnp.ne' _
  have hAvoidB(j:ℕ):orbitPoint d b w (n+n*q*j)≠y:=actual_eventual_cycle_avoids_lower_period hw hy hnp.ne' _
  have hSideA:∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a x A B:=(hSurvA z (hNest hzC) hAvoidA).1 hzC
  apply (hSurvB w hwK hAvoidB).2
  intro j
  exact (actual_eventual_higher_mark_ancestor_side_equiv hd hr (Nat.mul_pos hn (by omega)) ha hb hCut hu hz hx hnp
    hza hwb hAB hB1 hAa hBa hAb hBb hA hB _).1 (hSideA j)

end GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
