/- All actual periodic endpoint Hosts on one genuine model
Phase-A step, for one actual forbidden periodic vertical.
The critical wrap uses the real attached-fan geometry, while
every regular host uses its own genuine small one-hole domain.
The same context supplies all actual nonperiodic contact cases.
Recovered source, not yet kernel rechecked. -/
module
public import GeneralMultibrot.ActualALStageHostIndex
public import GeneralMultibrot.ActualALHostConstructor
public import GeneralMultibrot.ActualALStageContactGeometry

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALStageContactGeometry
open GeneralMultibrot.ActualALOneStepPhysicalHoles GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
open GeneralMultibrot.ActualALHostPhysicalNeighborhood GeneralMultibrot.ActualALHostConstructor
open GeneralMultibrot.ActualALAllContactSplice GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALRelativeFlowerPairMaterial GeneralMultibrot.ActualALRelativeFanCertifiedMark
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualALRelativeFanCensus
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.RepellingLandingMotion
noncomputable section
open GeneralMultibrot.ActualDynamicalSectorSeparation (actualClosedRay)
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

/-- Simultaneous real periodic Host existence, with all true
periodic trace and marked-side calibration. The choice does not
depend on the invariant horizontal representative except for
its two actual consecutive ordinary interval endpoints. -/
theorem actual_AL_physical_stage_hosts {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y)))
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (η:ℝ→ℂ)(hη:Continuous η)
    (hη0:η 0∈⋃i,actualFlower L i)(hηNo:η 0∉⋃i,fineMarkSet St i)
    (hηout:∀t∈Ioc (0:ℝ) 1,η t∉⋃i,fineIslands St i):
    let C:=⋃i,actualFlower L i
    let Y:=physicalDomain {z|greenPotential d c z<H} (actualFlower L)
    let Z:=physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)
    let D:=Y\(η '' Icc 0 1)
    ∃W:Fin (1+d*(p-1))→Set ℂ,∃ξ:Fin (1+d*(p-1))→ℝ→ℂ,
      (∀i,¬fineIslands St i⊆C→ActualIslandContactGeometry hd c (fineIslands St i)
        (fineMarkSet St i) (W i) D C (ξ i) (φ:=A.φ i) (A.refl i))∧
      (∀j:Fin p,fineIslands St (actualPeriodicHostIndex St j)∩C=actualFlower L j)∧
      ∀j:Fin p,∀a b:ℝ,
        a∈actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)→
        b∈actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)→
        Disjoint (actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)) (Ioo a b)→a<b→b<a+1→
        ∃T:Host hd c Y Z C D (fineIslands St) (fineMarkSet St) W A.φ A.θ
          (fun i=>A.P (some i)) (fun i=>A.h (some i)) A.refl
          (actualPeriodicHostIndex St j) (B.P (some j)) (B.h (some j)),
          T.E.K=actualFlower L j∧T.E.M=coarseMarkSet St j∧T.E.θ=B.θ j∧HEq T.E.RC (B.refl j)∧
          T.lo=a∧T.hi=b:=by
  classical
  intro C Y Z D
  let i₀:Fin p:=⟨p-1,by omega⟩
  let ic:=St.enum.symm none
  let V:={z:ℂ|greenPotential d c z<H}
  let U:={z:ℂ|greenPotential d c z<H/(d:ℝ)}
  let f:=criticalIter d c
  let K:=actualFlower L
  let S:=fineIslands St
  let Mk:=fineMarkSet St
  let Bm:=coarseMarkSet St
  let host:=actualPeriodicHostIndex St
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy Lold L S₀ N
  obtain ⟨_,_,hPre,_,hCritical,hRegular,hComp⟩:=
    actual_AL_PhaseA_fine_physical_holes hd hq hc hPer Lold L O R hSub hY N.gap.1 N.phaseFixed N.phaseMinimal St.oldHoles.disj
  have hCrit:S ic∩C=K i₀:=by
    unfold S fineIslands ic
    erw [St.enum.apply_symm_apply]
    exact hCritical
  have hTrace(j:Fin p):S (host j)∩C=K j:=by
    by_cases he:j=i₀
    · subst j
      rw [show host i₀ = ic from actual_critical_periodic_host_index St]
      exact hCrit
    · rw [show S (host j) = K j from actual_noncritical_periodic_host_actual_eq St j he];exact inter_eq_left.2 (subset_iUnion K j)
  have hSubHost(j:Fin p):K j⊆S (host j):=by
    intro z hz
    have hz':z∈S (host j)∩C:=(hTrace j).symm ▸ hz
    exact hz'.1
  have hCfine:C⊆⋃i,S i:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨host i,hSubHost i hi⟩
  obtain ⟨W,ξ,hGeo,G,tip,hCritGeo⟩:=actual_AL_stage_contact_geometry hd hq hp hc hy hH Lold L O R hSub S₀ N St A
    η hη hη0 hηNo hηout
  let ξ':Fin (1+d*(p-1))→ℝ→ℂ:=fun i=>if i=ic then ξ i else η
  have hGeo'(i:Fin (1+d*(p-1)))(hi:¬S i⊆C):
      ActualIslandContactGeometry hd c (S i) (Mk i) (W i) D C (ξ' i) (φ:=A.φ i) (A.refl i):=by
    by_cases he:i=ic
    · simpa [ξ',he] using hGeo i hi
    · rcases hidx:St.enum i with _|j
      · exact False.elim (he (St.enum.injective (hidx.trans (St.enum.apply_symm_apply _).symm)))
      · have hRoot:j.2.val≠1:=by
          intro he'
          apply hi
          change fineHole (c:=c) K (finRotate p) i₀ (St.enum i)⊆C
          rw [hidx]
          change rotate j.2.val (K j.1.val)⊆C
          rw [he',show rotate (1:ℂ) (K j.1.val)=K j.1.val by ext z;simp [rotate]]
          exact subset_iUnion K _
        have hDis:Disjoint (S i) C:=by simpa [S,fineIslands,hidx,K,i₀,C] using (hRegular j).2 hRoot
        have hUV:U⊆V:=fun z hz=>hz.trans_le (div_le_self hH.le (by exact_mod_cast (show 1≤d by omega)))
        refine Or.inl (fun z hz=>⟨⟨hUV (St.fineHoles.sub i hz),fun he=>disjoint_left.1 hDis hz he⟩,?_⟩)
        rintro ⟨t,ht,rfl⟩
        rcases ht.1.eq_or_lt with he|he
        · exact disjoint_left.1 hDis (he.symm ▸ hz) hη0
        · exact hηout t ⟨he,ht.2⟩ (mem_iUnion.2 ⟨i,hz⟩)
  refine ⟨W,ξ',hGeo',hTrace,?_⟩
  intro j a b ha hb hFree hab hb1
  let k:=host j
  have hYK:Y⊆(K j)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨j,he⟩)
  have hZA:Z⊆(S k)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨k,he⟩)
  have hMM:Bm j⊆Mk k:=actual_periodic_host_marks_sub St hPer j (hSubHost j)
  have hOcc:∀p∈Bm j,∀u v:ℝ,u<v→v<u+1→
      Tendsto (fun t=>physicalStrip hd c (t,u)) (𝓝[>] 0) (𝓝 p)→
      Tendsto (fun t=>physicalStrip hd c (t,v)) (𝓝[>] 0) (𝓝 p)→
      (K j∩connectedComponentIn (actualClosedRay hd c u p∪actualClosedRay hd c v p)ᶜ
        (physicalStrip hd c (1,(u+v)/2))).Nonempty∧
      (K j∩connectedComponentIn (actualClosedRay hd c u p∪actualClosedRay hd c v p)ᶜ
        (physicalStrip hd c (1,(v+u+1)/2))).Nonempty:=by
    intro p hp u v huv hv1 hu hv
    have he:p=f^[j.val] N.y:=hp
    subst p
    have hu':u∈landingAngles d hd c (f^[j.val] N.y):=by
      simpa only [landingAngles,mem_setOf_eq,physicalStrip_eq_angle_ray,f] using hu
    have hv':v∈landingAngles d hd c (f^[j.val] N.y):=by
      simpa only [landingAngles,mem_setOf_eq,physicalStrip_eq_angle_ray,f] using hv
    have hMat:=(actual_relative_flower_every_pair_material hd hq hc hPer Lold L O R hSub hY N.gap.1
      N.phaseFixed N.phaseMinimal j).2 u v huv hv1 hu' hv'
    exact ⟨closure_nonempty_iff.1 ⟨_,hMat.1⟩,closure_nonempty_iff.1 ⟨_,hMat.2⟩⟩
  by_cases hj:j=i₀
  · subst j
    have hk:k=ic:=actual_critical_periodic_host_index St
    obtain ⟨hW,hWs,hWb,hSW,hWY,hWZ,hξ,hξ0,hξOut,hCert,hTip,hWD⟩:=hCritGeo
    have hFan:S k=K i₀∨∃G:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
        Nonempty (CertifiedRelativeFan hd c (K i₀) (S k) (Mk k) (W k) G tip (ξ' k) (ψ:=A.φ k) (A.refl k))∧
        (∀j,tip j∉Bm i₀)∧Continuous (ξ' k)∧ξ' k 0∈K i₀∧∀t∈Ioc (0:ℝ) 1,ξ' k t∉S k:=by
      right
      refine ⟨G,tip,?_,?_,?_,?_,?_⟩
      · rw [hk]
        simpa [ξ'] using hCert
      · intro j hj
        exact hTip j hj
      · simpa [hk,ξ'] using hξ
      · simpa [hk,ξ'] using hξ0
      · simpa [hk,ξ'] using hξOut
    exact actual_AL_host_construct hd A.refl k (B.ext _) (A.ext k) (B.Uend _) (A.Uend k) (B.refl _)
      (St.oldCompact _) (St.oldNontrivial _).nonempty (St.fineCompact _) (St.oldGlobal _) (St.fineGlobal _) (hSubHost _)
      (by simpa [hk] using hW) (by simpa [hk] using hWs) (by simpa [hk] using hWb) (by simpa [hk] using hSW)
      hYK hZA St.nested (by simpa [hk] using hWY) (by simpa [hk] using hWZ)
      (singleton_subset_iff.2 (St.oldMark _)) hMM (St.oldRayFinite _) (St.oldRayNonempty _) hOcc hFan
      (subset_iUnion K _) (by simpa [hk,ξ'] using hWD) ⟨ha,hb,hFree⟩ hab hb1
  · have hEq:S k=K j:=actual_noncritical_periodic_host_actual_eq St j hj
    have hk:k≠ic:=by
      intro he
      exact hj (actual_periodic_host_index_injective St (he.trans (actual_critical_periodic_host_index St).symm))
    have hUV:U⊆V:=fun z hz=>hz.trans_le (div_le_self hH.le (by exact_mod_cast (show 1≤d by omega)))
    obtain ⟨W₀,hWo,hWb,hSW,hWY,hWZ⟩:=actual_AL_whole_host_neighborhood St.fineHoles St.fineBound hUV rfl rfl hCfine k (hTrace j)
    obtain ⟨O₀,hOo,hOs,hOb,hSO,hOW⟩:=actual_small_simply_connected_neighborhood (A.ext k) (St.fineCompact k)
      (St.fineConn k) (St.fineNontrivial k).nonempty hWo hWb hSW
    have hOY:O₀\K j⊆Y:=fun z hz=>hWY ⟨hOW hz.1,hz.2⟩
    have hOZ:O₀\S k⊆Z:=fun z hz=>hWZ ⟨hOW hz.1,hz.2⟩
    have hD:(O₀\K j)\(ξ' k ''Icc 0 1)⊆D:=by
      intro z hz
      simpa [D,ξ',hk] using (show z∈Y∧z∉ξ' k '' Icc 0 1 from ⟨hOY hz.1,hz.2⟩)
    exact actual_AL_host_construct hd A.refl k (B.ext _) (A.ext k) (B.Uend _) (A.Uend k) (B.refl _)
      (St.oldCompact _) (St.oldNontrivial _).nonempty (St.fineCompact _) (St.oldGlobal _) (St.fineGlobal _) (hSubHost _)
      hOo hOs hOb hSO hYK hZA St.nested hOY hOZ
      (singleton_subset_iff.2 (St.oldMark _)) hMM (St.oldRayFinite _) (St.oldRayNonempty _) hOcc (Or.inl hEq)
      (subset_iUnion K _) hD ⟨ha,hb,hFree⟩ hab hb1

end GeneralMultibrot.ActualALMeasuredSelection
