/- Complete physical island contact geometry at time one of a
genuine Phase A stage, for a chosen true closed periodic vertical.
The regular rotated islands are wholly outside both periodic
flowers and the vertical, and the one enlarged critical island
has actual degree-d attached fans with its exact old host. -/
module
public import GeneralMultibrot.ActualALCriticalFlowerIndex
public import GeneralMultibrot.ActualALCriticalHostAvoidance
public import GeneralMultibrot.ActualALHostPhysicalNeighborhood
public import GeneralMultibrot.ActualALRegularContactGeometry
public import GeneralMultibrot.ActualALStageRegistry
@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhaseAFinePhysicalHoles GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualALCriticalFlowerIndex GeneralMultibrot.ActualALCriticalHostAvoidance
open GeneralMultibrot.ActualALHostPhysicalNeighborhood GeneralMultibrot.ActualALRegularContactGeometry
open GeneralMultibrot.ActualALRelativeFanCertifiedMark GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.ActualALBushTopology
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualPhaseAFinePeriodicDegree
noncomputable section
namespace GeneralMultibrot.ActualALStageContactGeometry
set_option maxHeartbeats 3600000

theorem actual_AL_stage_contact_geometry {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y)))
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (T:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (η:ℝ→ℂ)(hη:Continuous η)
    (hη0:η 0∈⋃i,actualFlower L i)(hηNo:η 0∉⋃i,fineMarkSet St i)
    (hηout:∀t∈Ioc (0:ℝ) 1,η t∉⋃i,fineIslands St i):
    let C:=⋃i,actualFlower L i
    let Y:=physicalDomain {z|greenPotential d c z<H} (actualFlower L)
    let Z:=physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)
    let D:=Y\(η '' Icc 0 1)
    ∃W:(Fin (1+d*(p-1)))→Set ℂ,∃ξ:(Fin (1+d*(p-1)))→ℝ→ℂ,
      (∀i,¬fineIslands St i⊆C→ActualIslandContactGeometry hd c (fineIslands St i)
        (fineMarkSet St i) (W i) D C (ξ i) (φ:=T.φ i) (T.refl i))∧
      ∃G:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
        let i:=St.enum.symm none
        let K:=actualFlower L (⟨p-1,by omega⟩:Fin p)
        IsOpen (W i)∧IsSimplyConnected (W i)∧IsBounded (W i)∧fineIslands St i⊆W i∧
        (W i)\K⊆Y∧(W i)\(fineIslands St i)⊆Z∧
        Continuous (ξ i)∧ξ i 0∈K∧(∀t∈Ioc (0:ℝ) 1,ξ i t∉fineIslands St i)∧
        Nonempty (CertifiedRelativeFan hd c K (fineIslands St i) (fineMarkSet St i)
          (W i) G tip (ξ i) (ψ:=T.φ i) (T.refl i))∧
        (∀r,tip r≠(criticalIter d c)^[p-1] N.y)∧
        ((W i)\K)\((ξ i) '' Icc 0 1)⊆D:=by
  classical
  intro C Y Z D
  let f:=criticalIter d c
  let i₀:Fin p:=⟨p-1,by omega⟩
  let i:=St.enum.symm none
  let A:=fineIslands St
  let B:=actualFlower L
  let V:={z:ℂ|greenPotential d c z<H}
  let U:={z:ℂ|greenPotential d c z<H/(d:ℝ)}
  have hp':0<p:=by omega
  have hσ:finRotate p i₀=(⟨0,hp'⟩:Fin p):=actual_critical_flower_successor_zero hp'
  have hI:St.enum i=none:=St.enum.apply_symm_apply _
  have hAi:A i=f⁻¹' B (finRotate p i₀):=by simp[A,B,fineIslands,i₀,hI,fineHole,f]
  obtain ⟨hYp,hYv⟩:=actual_next_state_anchor hd hq hy Lold L S₀ N
  obtain ⟨_,_,hPre,_,hCritTrace,hRegTrace,_⟩:=
    actual_AL_PhaseA_fine_physical_holes hd hq hc hYp Lold L O R hSub hYv N.gap.1 N.phaseFixed N.phaseMinimal St.oldHoles.disj
  have hTrace:A i∩C=B i₀:=by simpa[A,fineIslands,i₀,hI,C,B] using hCritTrace
  have hMap:MapsTo f C C:=by
    intro z hz;obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨finRotate p j,actual_flower_forward_rotate L j hj⟩
  have hCfine:C⊆⋃i,A i:=by
    intro z hz
    have he:z∈f⁻¹'C:=hMap hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hPre ▸ he)
    exact mem_iUnion.2 ⟨St.enum.symm j,by simpa[A,fineIslands,i₀,B] using hj⟩
  have hUV:U⊆V:=by
    intro z hz
    change greenPotential d c z<H/(d:ℝ) at hz
    exact hz.trans_le (div_le_self hH.le (by exact_mod_cast (show 1≤d by omega)))
  obtain ⟨V',hVo,hVb,hAV,hVY,hVZ⟩:=actual_AL_whole_host_neighborhood St.fineHoles St.fineBound hUV rfl rfl hCfine i hTrace
  have hK:B i₀=bush (fun j:Fin q=>f^[j.val*p] '' littleFill L):=actual_critical_flower_zero_based hd hp' (by omega) L R
  have hP:B (finRotate p i₀)=bush (fun j:Fin q=>f^[j.val*p+1] '' littleFill L):=by rw[hσ];rfl
  have hMk:∀z∈A i,f z=N.y→z∈fineMarkSet St i:=by
    intro z hz he
    refine ⟨hz,?_⟩
    change f z∈coarseMarkSet St (finePhase St i)
    rw[he]
    change N.y∈{f^[(finePhase St i).val] N.y}
    have hPhase:finePhase St i=(⟨0,hp'⟩:Fin p):=by simp[finePhase,hI,fineTarget,hσ,i₀]
    rw[hPhase];simp
  have hηCase:η 0∈B i₀∨η 0∉A i:=by
    by_cases he:η 0∈A i
    · exact Or.inl (hTrace ▸ ⟨he,hη0⟩)
    · exact Or.inr he
  have hηM:η 0∉fineMarkSet St i:=fun he=>hηNo (mem_iUnion.2 ⟨i,he⟩)
  have hηOut(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):f (η t)∉B (finRotate p i₀):=by
    intro he
    have hz : η t ∈ A i := by
      rw [hAi]
      exact he
    exact hηout t ht (mem_iUnion.2 ⟨i,show η t∈fineIslands St i from hz⟩)
  have hCrit:=actual_AL_critical_host_avoiding hd hq hc hYp Lold L O R hSub hYv N.gap N.gapWidth
    N.phaseFixed N.phaseMinimal N.valueIn (M:=fineMarkSet St i) (Y:=Y) (Z:=Z) (Periodic:=C) (ψ:=T.φ i) hVo hVb hη (T.refl i)
  dsimp only at hCrit
  rw[←hK,←hP,←hAi] at hCrit
  obtain ⟨Wi,ηi,G,tip,hWi,hWs,hWb,hEW,hWY,hWZ,hηi,hηi0,hηiOut,hCert,hTip,hWD,hGeo⟩:=
    hCrit (St.fineCompact i) (St.fineConn i) (St.fineNontrivial i).nonempty hAV (subset_iUnion B i₀)
      hVY hVZ hMk hηCase hηM hηOut (T.ext i)
  let W:=fun j=>if j=i then Wi else ∅
  let ξ:=fun j=>if j=i then ηi else η
  refine ⟨W,ξ,?_,G,tip,?_⟩
  · intro j hj
    by_cases he:j=i
    · subst j;simpa[W,ξ] using hGeo
    · rcases hjIndex:St.enum j with _|r
      · exact False.elim (he (St.enum.injective (hjIndex.trans hI.symm)))
      · have hr:r.2.val≠1:=by
          intro hOne
          apply hj
          change fineHole (c:=c) B (finRotate p) i₀ (St.enum j)⊆C
          rw[hjIndex]
          change rotate r.2.val (B r.1.val)⊆C
          rw[hOne,show rotate (1:ℂ) (B r.1.val)=B r.1.val from by ext z;simp[rotate]]
          exact subset_iUnion B _
        have hDj:Disjoint (A j) C:=by simpa[A,fineIslands,B,C,i₀,hjIndex] using (hRegTrace r).2 hr
        exact Or.inl (fun z hz=>⟨⟨hUV (St.fineHoles.sub j hz),fun h=>disjoint_left.1 hDj hz h⟩,
          by rintro ⟨s,hs,rfl⟩
             rcases hs.1.eq_or_lt with he|hs0
             · exact disjoint_left.1 hDj (he.symm▸hz) hη0
             · exact hηout _ ⟨hs0,hs.2⟩ (mem_iUnion.2 ⟨j,hz⟩)⟩)
  · dsimp only
    have hW : W (St.enum.symm none) = Wi := if_pos rfl
    have hξ : ξ (St.enum.symm none) = ηi := if_pos rfl
    rw [hW,hξ]
    exact ⟨hWi,hWs,hWb,hEW,hWY,hWZ,hηi,hηi0,hηiOut,hCert,hTip,hWD⟩

end GeneralMultibrot.ActualALStageContactGeometry
