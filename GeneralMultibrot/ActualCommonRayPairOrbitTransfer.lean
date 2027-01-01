/-
Common true physical characteristic ray pairs and transfer of genuine
periodic/preperiodic landed marks inside their open sectors, via the
actual finite-cut moving-graph theorem. No symbolic angular tuning.
-/
module
public import GeneralMultibrot.ActualCommonMarkedSectorTransfer
public import GeneralMultibrot.ActualIntrinsicDividerCharacteristic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualCommonRayPairOrbitTransfer
set_option maxHeartbeats 2900000

theorem actual_shared_ray_pair_criticalOrbit_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n) (j:ℕ):
    criticalOrbit d a j∈gapSector hd a x A B↔criticalOrbit d b j∈gapSector hd b y A B:=by
  let u:=pairPhases A B
  let s:=phaseAngle ((A+B)/2)
  have hI:Injective u:=pairPhases_injective (phaseAngle_ne_of_strict_turn hAB hB1)
  have hu(i:Fin 2):u i∈eventualPhaseSet d m n:=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hA
    · simpa [u,pairPhases] using hB
  have hSu(i:Fin 2):s≠u i:=by
    rcases fin_two_cases i with rfl|rfl
    · exact (phaseAngle_ne_of_strict_turn (by linarith: A<(A+B)/2) (by linarith: (A+B)/2<A+1)).symm
    · exact phaseAngle_ne_of_strict_turn (by linarith: (A+B)/2<B) (by linarith: B<(A+B)/2+1)
  have h:=actual_critical_piece_position_of_indistinguishable (j:=j) hd hn hu hI (norm_phaseAngle _) hSu ha hb hCut
  have heA:=actual_two_ray_canonical_piece_eq_sector hd ha.1 hAB hB1 hAa hBa
  have heB:=actual_two_ray_canonical_piece_eq_sector hd hb.1 hAB hB1 hAb hBb
  change criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) a↔
    criticalOrbit d b j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) b at h
  rw [heA,heB] at h
  have haK:criticalOrbit d a j∈filledJuliaSet d a:=criticalOrbit_in_filled_of_connected hd ha.1 j
  have hbK:criticalOrbit d b j∈filledJuliaSet d b:=criticalOrbit_in_filled_of_connected hd hb.1 j
  exact ⟨fun haS=>(h.1 ⟨haS,by change greenPotential d a (criticalOrbit d a j)<1;rw [greenPotential_zero_of_mem_filled hd haK];norm_num⟩).1,
    fun hbS=>(h.2 ⟨hbS,by change greenPotential d b (criticalOrbit d b j)<1;rw [greenPotential_zero_of_mem_filled hd hbK];norm_num⟩).1⟩


/-- The same exact physical side for every old p-return critical orbit
point, at two parameters having identical true rational cut data. -/
theorem actual_shared_ray_pair_returnOrbit_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n) (p j:ℕ):
    ((criticalIter d a)^[p])^[j] 0∈gapSector hd a x A B ↔
    ((criticalIter d b)^[p])^[j] 0∈gapSector hd b y A B:=by
  simpa only [criticalOrbit,iterate_mul] using
    actual_shared_ray_pair_criticalOrbit_side hd hn ha hb hCut hAB hB1 hAa hBa hAb hBb hA hB (p*j)

/-- Actual repelling infinite-orbit parameters never have a critical
return orbit point equal to a periodic marked divider. -/
theorem actual_return_orbit_avoids_periodic {d n:ℕ} {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hp:PeriodicPointOfPeriod d c b n):
    ∀j:ℕ,((criticalIter d c)^[n])^[j] 0≠b:=by
  have hF:orbitPoint d c (orbitPoint d c b 0) n=orbitPoint d c b 0:=by
    simpa [orbitPoint] using hp.2
  have h:=critical_orbit_cannot_meet_preperiodic hc hp.1 hF
  intro j
  simpa only [criticalOrbit,iterate_mul] using h (n*j)

/-- Exact membership for EVERY point of the old little fill, not just
the critical orbit. Exact side-image equality and the genuine open
conjugacy imply the same side itinerary for all old return iterates. -/
theorem actual_hybrid_sector_all_orbit_membership {d n:ℕ} {c a:ℂ}
    (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0 S T:Set ℂ}
    (hJi:InjOn J L.V)
    (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hSel:J '' (littleFill L∩S)=filledJuliaSet d a∩T)
    {z:ℂ} (hz:z∈littleFill L) :
    ∀j:ℕ,((criticalIter d c)^[n])^[j] z∈S ↔
      (criticalIter d a)^[j] (J z)∈T := by
  let f:=criticalIter d c
  let F:=f^[n]
  let g:=criticalIter d a
  let K:=littleFill L
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hKVL:K⊆L.V:=(littleFill_subset_U L).trans hUV
  have hF:MapsTo F K K:=fun _ hw=>littleFill_return_invariant L hw
  have hKj:∀j:ℕ,F^[j] z∈K:=fun j=>(hF.iterate j) hz
  have hJj:∀j:ℕ,J (F^[j] z)=g^[j] (J z):=by
    intro j;induction j with
    | zero=>rfl
    | succ j ih=>
      rw [iterate_succ_apply' F j z,iterate_succ_apply' g j (J z)]
      have he:J (F (F^[j] z))=g (J (F^[j] z)):=hConj _ (hKV (hKj j))
      rw [he,ih]
  intro j
  change F^[j] z∈S ↔ g^[j] (J z)∈T
  rw [←hJj j]
  constructor
  · intro h
    have he:J (F^[j] z)∈J '' (K∩S):=mem_image_of_mem J ⟨hKj j,h⟩
    rw [hSel] at he
    exact he.2
  · intro h
    have e:J (F^[j] z)∈J '' (K∩S):=by
      rw [hSel]
      exact ⟨hImg ▸ mem_image_of_mem J (hKj j),h⟩
    obtain ⟨w,hw,he⟩:=e
    exact hJi (hKVL hw.1) (hKVL (hKj j)) he ▸ hw.2

end GeneralMultibrot.ActualCommonRayPairOrbitTransfer
