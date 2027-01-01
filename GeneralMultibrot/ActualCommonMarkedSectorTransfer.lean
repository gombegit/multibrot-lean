/-
Common true physical characteristic ray pairs and transfer of genuine
periodic/preperiodic landed marks inside their open sectors, via the
actual finite-cut moving-graph theorem. No symbolic angular tuning.
-/
module
public import GeneralMultibrot.ActualCommonSatelliteInitialChoice
public import GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary
public import GeneralMultibrot.ActualPuzzleDomainMapping
public import GeneralMultibrot.ActualOldCriticalGate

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
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualCommonMarkedSectorTransfer
set_option maxHeartbeats 2900000

/-- Exact two-angle finite label family. -/
def pairPhases (A B:ℝ):Fin 2→ℂ:=fun i=>if (i:ℕ)=0 then phaseAngle A else phaseAngle B

theorem fin_two_cases (i:Fin 2):i=0∨i=1:=by
  have hi:=i.isLt
  by_cases h:(i:ℕ)=0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

theorem pairPhases_injective {A B:ℝ} (h:phaseAngle A≠phaseAngle B):Injective (pairPhases A B):=by
  intro i j he
  rcases fin_two_cases i with rfl|rfl <;> rcases fin_two_cases j with rfl|rfl
  · rfl
  · exact False.elim (h (by simpa [pairPhases] using he))
  · exact False.elim (h (by simpa [pairPhases] using he.symm))
  · rfl

/-- Physical canonical graph sample at the middle angle of two genuine
co-landing rays belongs to EXACTLY the left physical sector truncated
at height one. -/
theorem actual_two_ray_canonical_piece_eq_sector {d:ℕ} (hd:2≤d) {c x:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x):
    canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) c=
      sectorBelow hd c A B 1 x:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let u:=pairPhases A B
  let G:=actualClosedRay hd c A x∪actualClosedRay hd c B x
  let z:=physicalStrip hd c (1/2,(A+B)/2)
  let S:=sectorBelow hd c A B 1 x
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hAr:Tendsto (rayPt χ c (phaseAngle A)) (𝓝[>] 0) (𝓝 x):=hA
  have hBr:Tendsto (rayPt χ c (phaseAngle B)) (𝓝[>] 0) (𝓝 x):=hB
  have hLand(i:Fin 2):Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 x):=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hAr
    · simpa [u,pairPhases] using hBr
  have hN(i:Fin 2):‖u i‖=1:=by
    rcases fin_two_cases i with rfl|rfl <;> simp [u,pairPhases,norm_phaseAngle]
  have hL:∀v∈range u,∃w:ℂ,Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 w):=by
    rintro v ⟨i,rfl⟩
    exact ⟨x,hLand i⟩
  have hCut:completeRaySet hd c (range u)=G:=by
    rw [completeRaySet_eq_biUnion hd hL]
    change (⋃v∈range u,closedRay χ c v (landingPoint χ c v))=actualClosedRay hd c A x∪actualClosedRay hd c B x
    rw [closedRay_phase_eq,closedRay_phase_eq]
    ext w
    constructor
    · intro hw
      obtain ⟨v,⟨i,rfl⟩,hw⟩:=mem_iUnion₂.mp hw
      rw [landingPoint_eq (hLand i)] at hw
      rcases fin_two_cases i with rfl|rfl
      · exact Or.inl (by simpa [u,pairPhases] using hw)
      · exact Or.inr (by simpa [u,pairPhases] using hw)
    · rintro (hw|hw)
      · have h0:u 0=phaseAngle A:=by simp [u,pairPhases]
        refine mem_iUnion₂.2 ⟨u 0,mem_range_self 0,?_⟩
        rwa [landingPoint_eq (hLand 0),h0]
      · have h1:u 1=phaseAngle B:=by simp [u,pairPhases]
        refine mem_iUnion₂.2 ⟨u 1,mem_range_self 1,?_⟩
        rwa [landingPoint_eq (hLand 1),h1]
  have hRegion:puzzleRegion hd c (range u) 1={w|greenPotential d c w<1}\G:=by rw [puzzleRegion,hCut]
  obtain ⟨_,_,_,_,hSector,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hzS:z∈S:=by
    refine ⟨hSector ⟨(1/2,(A+B)/2),⟨by norm_num,by constructor <;> linarith⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (1/2,(A+B)/2))<1
    rw [physicalStrip_green hd hc (by norm_num:0<(1/2:ℝ))];norm_num
  have hSConn:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hAB hB1 one_pos hAL hBL
  have hSsub:S⊆puzzleRegion hd c (range u) 1:=by
    rw [hRegion]
    exact fun w hw=>⟨hw.2,connectedComponentIn_subset _ _ hw.1⟩
  have hComp:connectedComponentIn (puzzleRegion hd c (range u) 1) z=S:=by
    apply subset_antisymm
    · intro w hw
      have hWsub:(connectedComponentIn (puzzleRegion hd c (range u) 1) z)⊆Gᶜ:=by
        apply (connectedComponentIn_subset _ _).trans
        rw [hRegion];exact fun z hz=>hz.2
      let W:=connectedComponentIn (puzzleRegion hd c (range u) 1) z
      have hWg:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hSsub hzS)) hWsub hw
      have he:connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))=connectedComponentIn Gᶜ z:=connectedComponentIn_eq hzS.1
      refine ⟨?_,?_⟩
      · exact he.symm ▸ hWg
      · have h:=connectedComponentIn_subset _ _ hw
        rw [hRegion] at h
        exact h.1
    · exact hSConn.subset_connectedComponentIn hzS hSsub
  have hSlit:z∈slitRegion hd c u 1:=by
    rw [←puzzleRegion_eq_slit_range hd u (fun i=>⟨x,hLand i⟩)]
    exact hSsub hzS
  have hCompS:=actual_height_graph_component_eq_slit hd hc hN one_pos hSlit
  rw [heightGraph_one,←puzzleRegion_eq_slit_range hd u (fun i=>⟨x,hLand i⟩)] at hCompS
  change connectedComponentIn (canonicalGraph χ u c)ᶜ
      (rayPt χ c (phaseAngle ((A+B)/2)) (1/2))=S
  rw [←physicalStrip_eq_angle_ray hd c]
  exact hCompS.trans hComp

/-- Given two corresponding actual co-landings at shared angles A,B,
the critical value lies in the left true characteristic side
simultaneously at the two finite-cut equivalent parameters. -/
theorem actual_shared_ray_pair_value_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n):
    a∈gapSector hd a x A B↔b∈gapSector hd b y A B:=by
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
  have h:=actual_critical_piece_position_of_indistinguishable (j:=1) hd hn hu hI (norm_phaseAngle _) hSu ha hb hCut
  have heA:=actual_two_ray_canonical_piece_eq_sector hd ha.1 hAB hB1 hAa hBa
  have heB:=actual_two_ray_canonical_piece_eq_sector hd hb.1 hAB hB1 hAb hBb
  change criticalOrbit d a 1∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) a↔
    criticalOrbit d b 1∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) b at h
  rw [heA,heB,criticalOrbit_one_of_pos (by omega:0<d),criticalOrbit_one_of_pos (by omega:0<d)] at h
  have haK:a∈filledJuliaSet d a:=by simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using criticalOrbit_in_filled_of_connected hd ha.1 1
  have hbK:b∈filledJuliaSet d b:=by simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using criticalOrbit_in_filled_of_connected hd hb.1 1
  exact ⟨fun haS=>(h.1 ⟨haS,by change greenPotential d a a<1;rw [greenPotential_zero_of_mem_filled hd haK];norm_num⟩).1,
    fun hbS=>(h.2 ⟨hbS,by change greenPotential d b b<1;rw [greenPotential_zero_of_mem_filled hd hbK];norm_num⟩).1⟩

/-- A genuine eventual-periodic marked endpoint belongs to the filled
Julia set, using actual ray landing under finite power pullback. -/
theorem actual_eventual_landingPoint_in_filled {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {c v:ℂ} (hc:c∈multibrotSet d) (hv:v∈eventualPhaseSet d m n):
    landingPoint (fun p=>globalChi d hd p.1 p.2) c v∈filledJuliaSet d c:=by
  have hNorm:‖v^(d^m)‖=1:=by simp [norm_pow,hv.1]
  obtain ⟨w,_,_,hW⟩:=periodic_ray_lands hd (globalChart d hd) hc hNorm hn hv.2
  obtain ⟨z,_,hz,hZ⟩:=ray_landing_pullback_iterate hd (globalChart d hd) hc hv.1 m hW
  rw [landingPoint_eq hZ]
  exact (isClosed_filledJuliaSet hd c).frontier_subset hz

/-- Exact same physical side of corresponding co-landing ray pairs
for any separately marked genuine eventual periodic landing endpoint
not itself on those two cuts. This is the surviving next-divider
mark transfer needed through actual nested satellite restrictions. -/
theorem actual_shared_ray_pair_marked_endpoint_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n)
    {v:ℂ} (hv:v∈eventualPhaseSet d m n)
    (hvA:¬ActualColand d hd a (phaseAngle A) v) (hvB:¬ActualColand d hd a (phaseAngle B) v):
    landingPoint (fun p=>globalChi d hd p.1 p.2) a v∈gapSector hd a x A B↔
      landingPoint (fun p=>globalChi d hd p.1 p.2) b v∈gapSector hd b y A B:=by
  let u:=pairPhases A B
  let s:=phaseAngle ((A+B)/2)
  have hI:Injective u:=pairPhases_injective (phaseAngle_ne_of_strict_turn hAB hB1)
  have hu(i:Fin 2):u i∈eventualPhaseSet d m n:=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hA
    · simpa [u,pairPhases] using hB
  have hSu(i:Fin 2):s≠u i:=by
    rcases fin_two_cases i with rfl|rfl
    · exact (phaseAngle_ne_of_strict_turn (by linarith:A<(A+B)/2) (by linarith:(A+B)/2<A+1)).symm
    · exact phaseAngle_ne_of_strict_turn (by linarith:(A+B)/2<B) (by linarith:B<(A+B)/2+1)
  have hAvoid(i:Fin 2):¬ActualColand d hd a (u i) v:=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hvA
    · simpa [u,pairPhases] using hvB
  have h:=actual_marked_endpoint_piece_position_of_indistinguishable hd hn hu hI (norm_phaseAngle _) hv hSu ha hb hCut hAvoid
  have heA:=actual_two_ray_canonical_piece_eq_sector hd ha.1 hAB hB1 hAa hBa
  have heB:=actual_two_ray_canonical_piece_eq_sector hd hb.1 hAB hB1 hAb hBb
  change landingPoint (fun p=>globalChi d hd p.1 p.2) a v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) a↔
    landingPoint (fun p=>globalChi d hd p.1 p.2) b v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) b at h
  rw [heA,heB] at h
  have haK:=actual_eventual_landingPoint_in_filled hd hn ha.1 hv
  have hbK:=actual_eventual_landingPoint_in_filled hd hn hb.1 hv
  exact ⟨fun haS=>(h.1 ⟨haS,by change greenPotential d a (landingPoint _ a v)<1;rw [greenPotential_zero_of_mem_filled hd haK];norm_num⟩).1,
    fun hbS=>(h.2 ⟨hbS,by change greenPotential d b (landingPoint _ b v)<1;rw [greenPotential_zero_of_mem_filled hd hbK];norm_num⟩).1⟩

end GeneralMultibrot.ActualCommonMarkedSectorTransfer
