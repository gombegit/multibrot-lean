/- Exact one-step geometric input of AL6.3 constructed entirely from
a genuine Phase A adjacent pair. The old union consists of physical
whole flowers, the fine union of its complete time-one physical inverse
components. Exact finite mark census and local d*q bound are conclusions.
No choice of canonical arc class or cutting rule enters these data. -/
module
public import GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
public import GeneralMultibrot.ActualALFineIndexEnumeration
public import GeneralMultibrot.ActualALPhysicalOneStepDomain
public import GeneralMultibrot.ActualALCompletePhysicalMarkList

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALRelativeFlowerFull
open GeneralMultibrot.ActualALPhaseAFinePhysicalHoles GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualALFineIndexEnumeration GeneralMultibrot.ActualALPhysicalOneStepDomain
open GeneralMultibrot.ActualALCompletePhysicalMarkList GeneralMultibrot.ActualFineLocalRayCount
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALStageFineSetup
set_option maxHeartbeats 3300000

structure StageStep {d p q:ℕ}(hd:2≤d)(c:ℂ)(H:ℝ)(L:LittleReturn d c (p*q))
    (a:ℂ)(i₀:Fin p) where
  enum:Fin (1+d*(p-1)) ≃ FineIndex d (Fin p) i₀
  oldCompact:∀i,IsCompact (actualFlower L i)
  oldConn:∀i,IsPreconnected (actualFlower L i)
  oldFull:∀i,IsPreconnected (actualFlower L i)ᶜ
  oldNontrivial:∀i,(actualFlower L i).Nontrivial
  oldGlobal:∀i,actualFlower L i⊆filledJuliaSet d c
  fineCompact:∀i,IsCompact (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))
  fineConn:∀i,IsPreconnected (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))
  fineFull:∀i,IsPreconnected (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))ᶜ
  fineNontrivial:∀i,(fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)).Nontrivial
  fineGlobal:∀i,fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)⊆filledJuliaSet d c
  phaseMaps:∀i,MapsTo (criticalIter d c) (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))
    (actualFlower L (fineTarget (d:=d) (finRotate p) i₀ (enum i)))
  oldHoles:PhysicalHoles {z|greenPotential d c z<H} (actualFlower L)
  fineHoles:PhysicalHoles {z|greenPotential d c z<H/(d:ℝ)}
    (fun i=>fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))
  oldSimply:IsSimplyConnected {z|greenPotential d c z<H}
  fineSimply:IsSimplyConnected {z|greenPotential d c z<H/(d:ℝ)}
  oldBound:IsBounded {z|greenPotential d c z<H}
  fineBound:IsBounded {z|greenPotential d c z<H/(d:ℝ)}
  nested:physicalDomain {z|greenPotential d c z<H/(d:ℝ)}
    (fun i=>fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))
     ⊆physicalDomain {z|greenPotential d c z<H} (actualFlower L)
  exactPreimage:physicalDomain {z|greenPotential d c z<H/(d:ℝ)}
    (fun i=>fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i))
      =(criticalIter d c)⁻¹'physicalDomain {z|greenPotential d c z<H} (actualFlower L)
  maps:MapsTo (criticalIter d c) (physicalDomain {z|greenPotential d c z<H/(d:ℝ)}
    (fun i=>fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)))
      (physicalDomain {z|greenPotential d c z<H} (actualFlower L))
  cover:IsCoveringMap maps.restrict
  regular:∀z∈physicalDomain {z|greenPotential d c z<H/(d:ℝ)}
    (fun i=>fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)),deriv (criticalIter d c) z≠0
  oldMark:∀i,(criticalIter d c)^[i.val] a∈actualFlower L i
  oldRayFinite:∀i:Fin p,(actualRayLandingPairs hd c {(criticalIter d c)^[i.val] a}).Finite
  oldRayNonempty:∀i:Fin p,(actualRayLandingPairs hd c {(criticalIter d c)^[i.val] a}).Nonempty
  oldRayCard:∀i:Fin p,(actualRayLandingPairs hd c {(criticalIter d c)^[i.val] a}).ncard=q
  fineRayFinite:∀i,(actualRayLandingPairs hd c (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)∩
    (criticalIter d c)⁻¹'{(criticalIter d c)^[(fineTarget (d:=d) (finRotate p) i₀ (enum i)).val] a})).Finite
  fineRayNonempty:∀i,(actualRayLandingPairs hd c (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)∩
    (criticalIter d c)⁻¹'{(criticalIter d c)^[(fineTarget (d:=d) (finRotate p) i₀ (enum i)).val] a})).Nonempty
  fineRayBound:∀i,(actualRayLandingPairs hd c (fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (enum i)∩
    (criticalIter d c)⁻¹'{(criticalIter d c)^[(fineTarget (d:=d) (finRotate p) i₀ (enum i)).val] a})).ncard≤d*q

theorem actual_AL_stage_fine_setup {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom L)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill L⊆littleFill Lold):
    Nonempty (StageStep hd c H L N.y ⟨p-1,by omega⟩):=by
  classical
  let f:=criticalIter d c
  let B:=actualFlower L
  let i₀:Fin p:=⟨p-1,by omega⟩
  let b(i:Fin p):ℂ:=f^[i.val] N.y
  let σ:=finRotate p
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy Lold L S N
  have hFl(i:Fin p):=actual_state_next_flowers hd hq hc hy hH Lold L O G S N hSub i
  have hB(i:Fin p):=actual_relative_flower_full hd hq hc hPer Lold L O G hSub hY N.gap.1 N.phaseFixed N.phaseMinimal i
  have hBd:Pairwise (Disjoint on B):=fun i j hne=>(S.disjoint hne).mono (hFl i).2.2.2.2.2.2 (hFl j).2.2.2.2.2.2
  have hBf(i:Fin p):B i⊆filledJuliaSet d c:=by
    have hK:littleFill L⊆filledJuliaSet d c:=fun z hz=>
      littleCycle_subset_filled (Nat.mul_pos (by omega) (by omega)) L (mem_littleCycle.2 ⟨0,by positivity,z,hz,by simp⟩)
    have hf:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa[←preimage_filledJuliaSet hd c] at hz
    intro z hz;obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hf.iterate _) (hK hw)
  have hcB:c∈⋃i,B i:=by
    refine mem_iUnion.2 ⟨⟨0,by omega⟩,mem_iUnion.2 ⟨⟨0,by omega⟩,0,G.zero,?_⟩⟩
    simp[f,criticalIter_zero (by omega:d>0) c]
  have hMap:MapsTo f (⋃i,B i) (⋃i,B i):=by
    intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨σ i,actual_flower_forward_rotate L i hi⟩
  obtain ⟨J,hJd,hAll,hMaps,_,_,hComp⟩:=
    actual_AL_PhaseA_fine_physical_holes hd hq hc hPer Lold L O G hSub hY N.gap.1 N.phaseFixed N.phaseMinimal hBd
  obtain ⟨e⟩:=actual_fine_index_enum hd i₀
  let A:Fin (1+d*(p-1))→Set ℂ:=fun i=>fineHole (c:=c) B σ i₀ (e i)
  let target:Fin (1+d*(p-1))→Fin p:=fun i=>fineTarget (d:=d) σ i₀ (e i)
  have hAf(i:Fin (1+d*(p-1))):A i⊆filledJuliaSet d c:=by
    intro z hz
    have hh:z∈f⁻¹'filledJuliaSet d c:=hBf _ (hMaps _ hz)
    rwa[preimage_filledJuliaSet hd c] at hh
  have hAd:Pairwise (Disjoint on A):=fun i j hne=>hJd (e.injective.ne hne)
  have hAall:f⁻¹'(⋃i,B i)=⋃i,A i:=by
    rw[hAll]
    ext z;constructor
    · intro hz;obtain ⟨j,hz⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨e.symm j,by simpa[A] using hz⟩
    · intro hz;obtain ⟨j,hz⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨e j,hz⟩
  have hm:2≤1+d*(p-1):=by
    have he:1≤d*(p-1):=Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  obtain ⟨LB,LA,hVs,hUs,hVb,hUb,hNest,_,hPre,F,FC,FR⟩:=
    actual_AL_one_step_domain hd hc.1 hH B A (by omega) hm (fun i=>(hB i).1) (fun i=>(J (e i)).1)
      hBf hAf hBd hAd hcB hMap hAall
  have hPhase(i:Fin p):ExactPeriodicPoint d c (b i) p:=exact_periodic_shift hPer i.val
  have hN:phaseAngle N.A≠phaseAngle N.B:=phaseAngle_ne_of_strict_turn N.gap.2.2.1 N.gapWidth
  have hQ(i:Fin p):(phases d hd c (b i)).ncard=q:=by
    rw[←Nat.card_coe_set_eq]
    exact actual_satellite_orbit_phase_count hd hq hc.1 hPer (hc.2.1 _ _ hPer.periodic) N.gap.1 N.gap.2.1 hN N.phaseFixed N.phaseMinimal i.val
  have hBc(i:Fin p):b i∈B i:=(hFl i).2.2.1
  have hOldF(i:Fin p):(actualRayLandingPairs hd c ({b i}:Set ℂ)).Finite:=
    actual_ray_landing_pairs_finite hd (finite_singleton _) fun z hz=>
      (mem_singleton_iff.1 hz).symm ▸ (full_phases_finite_nonempty hd hc.1 (hPhase i) (hc.2.1 _ _ (hPhase i).periodic)).1
  have hOldN(i:Fin p):(actualRayLandingPairs hd c ({b i}:Set ℂ)).Nonempty:=by
    obtain ⟨u,hu⟩:=(full_phases_finite_nonempty hd hc.1 (hPhase i) (hc.2.1 _ _ (hPhase i).periodic)).2
    exact ⟨(u,b i),hu.1,mem_singleton _,hu.2⟩
  have hOldC(i:Fin p):(actualRayLandingPairs hd c ({b i}:Set ℂ)).ncard=q:=by
    rw[actual_regular_inverse_ray_pairs_card (t:=0) hd hc (hPhase i) (fun z hz=>by simpa only[iterate_zero,id_eq] using mem_singleton_iff.1 hz),
      ncard_singleton,one_mul,hQ]
  have hFine(i:Fin (1+d*(p-1))):=actual_AL_one_step_component_mark_card hd hc (hPhase (target i)) (hB _).1 (hB _).2.1
    (hBc _) (J (e i)).2.2.2.nonempty (hMaps (e i)) (hComp (e i)) (hQ _) (by
      have hi:=critical_orbit_cannot_meet_preperiodic hc (m:=0) (hPhase (target i)).1
        (by simpa only[orbitPoint,iterate_zero,id_eq] using (hPhase (target i)).periodic.2)
      have hCrit:criticalOrbit d c 1=c:=by
        change (0:ℂ)^d+c=c
        rw[zero_pow (by omega),zero_add]
      exact ((hCrit ▸ hi 1):c≠b (target i)).symm)
  refine ⟨⟨e,(fun i=>(hB i).1),(fun i=>(hB i).2.1),(fun i=>(hB i).2.2.1),(fun i=>(hB i).2.2.2),
    hBf,(fun i=>(J (e i)).1),(fun i=>(J (e i)).2.1),(fun i=>(J (e i)).2.2.1),(fun i=>(J (e i)).2.2.2),
    hAf,(fun i=>hMaps (e i)),LB,LA,hVs,hUs,hVb,hUb,hNest,hPre,F,FC,FR,hBc,hOldF,hOldN,hOldC,?_,?_,?_⟩⟩
  · intro i;exact (hFine i).2.2.1
  · intro i;exact (hFine i).2.2.2.1
  · intro i;exact (hFine i).2.2.2.2

end GeneralMultibrot.ActualALStageFineSetup
