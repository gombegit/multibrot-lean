/- Actual one-step AL6.3 geometry specialized to a true Phase A
refinement. The entire extra material, actual cusp sets, all host
marks, and closed forbidden curve are obtained from the same
physical Stage. In particular no added geometric avoidance
certificate is assumed in the intrinsic class splice.
Reconstructed source awaiting a fresh kernel check. -/
module
public import GeneralMultibrot.ActualALPhysicalStageHosts
public import GeneralMultibrot.ActualALPhaseAExtraContacts
public import GeneralMultibrot.ActualRelativeMarkedChildGeometry
public import GeneralMultibrot.ActualALAllLiteralGapChoices

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALStageContactGeometry
open GeneralMultibrot.ActualALOneStepPhysicalHoles GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALGapRegistrySelection
open GeneralMultibrot.ActualALAllContactSplice GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALPhaseAExtraContacts GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualALRelativeFlowerPairMaterial GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}

def stagePeriodic (L:LittleReturn d c (p*q)):Set ℂ:=⋃i,actualFlower L i
def stageFine (St:StageStep hd c H L a i₀):Set ℂ:=⋃i,fineIslands St i
def stageFineCusps (St:StageStep hd c H L a i₀):Set ℂ:=⋃i,fineMarkSet St i
def stageCoarseCusps (St:StageStep hd c H L a i₀):Set ℂ:=⋃i,coarseMarkSet St i
def stageY (L:LittleReturn d c (p*q)) (H:ℝ):Set ℂ:=
  physicalDomain {z|greenPotential d c z<H} (actualFlower L)
def stageZ (St:StageStep hd c H L a i₀):Set ℂ:=
  physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)
def stageAvoid (L:LittleReturn d c (p*q))(H:ℝ)(η:ℝ→ℂ):Set ℂ:=
  stageY L H\(η '' Icc 0 1)

structure StageAvoidanceGeometry
    (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (η:ℝ→ℂ) where
  G:Set ℂ
  closedG:IsClosed G
  exactFine:stageFine St=stagePeriodic L∪G
  extraContact:stagePeriodic L∩G⊆stageFineCusps St
  extraAvoid:G∩stageY L H⊆stageAvoid L H η
  openAvoid:IsOpen (stageAvoid L H η)
  openY:IsOpen (stageY L H)
  safe:MapsTo (criticalIter d c) (stageZ St\stageAvoid L H η)
    ((criticalIter d c) '' (η '' Icc 0 1))
  W:Fin (1+d*(p-1))→Set ℂ
  ξ:Fin (1+d*(p-1))→ℝ→ℂ
  geo:∀i,¬fineIslands St i⊆stagePeriodic L→ActualIslandContactGeometry hd c
    (fineIslands St i) (fineMarkSet St i) (W i) (stageAvoid L H η) (stagePeriodic L) (ξ i) (φ:=A.φ i) (A.refl i)
  trace:∀j:Fin p,fineIslands St (actualPeriodicHostIndex St j)∩stagePeriodic L=actualFlower L j
  host:∀j:Fin p,∀u v:ℝ,
    u∈actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)→
    v∈actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)→
    Disjoint (actualRealRayMarks hd c (coarseMarkSet St j) (B.refl j)) (Ioo u v)→u<v→v<u+1→
    ∃T:Host hd c (stageY L H) (stageZ St) (stagePeriodic L) (stageAvoid L H η)
      (fineIslands St) (fineMarkSet St) W A.φ A.θ
      (fun i=>A.P (some i)) (fun i=>A.h (some i)) A.refl
      (actualPeriodicHostIndex St j) (B.P (some j)) (B.h (some j)),
      T.E.K=actualFlower L j∧T.E.M=coarseMarkSet St j∧T.E.θ=B.θ j∧HEq T.E.RC (B.refl j)∧
      T.lo=u∧T.hi=v

theorem actual_AL_stage_avoidance_geometry {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y)))
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (η:ℝ→ℂ)(hη:Continuous η)
    (hη0:η 0∈stagePeriodic L)(hηNo:η 0∉stageFineCusps St)
    (hηout:∀t∈Ioc (0:ℝ) 1,η t∉stageFine St):
    Nonempty (StageAvoidanceGeometry St A B η):=by
  classical
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy Lold L S₀ N
  obtain ⟨_,_,hPre,_,_,_,_⟩:=
    actual_AL_PhaseA_fine_physical_holes hd hq hc hPer Lold L O R hSub hY N.gap.1 N.phaseFixed N.phaseMinimal St.oldHoles.disj
  obtain ⟨hGc,hC,hExtra⟩:=
    actual_phaseA_whole_extra_contacts hd hq hc hPer Lold L O R hSub hY N.gap.1 N.phaseFixed N.phaseMinimal St.oldHoles.disj
  let f:=criticalIter d c
  let K:=actualFlower L
  let G:=⋃ζ∈extraRotations d,extraFan (fun i:Fin (p*q)=>f^[i.val] '' littleFill L)
    (⟨0,Nat.mul_pos hPer.1 (by omega)⟩:Fin (p*q)) ζ
  let M:=range (fun i:Fin p=>f^[i.val] N.y)
  have hClosed:IsClosed G:=hGc.isClosed
  have hC':f⁻¹'stagePeriodic L=stagePeriodic L∪G:=hC
  have hExtra':stagePeriodic L∩G⊆f⁻¹'M:=hExtra
  have hExact:stageFine St=f⁻¹'stagePeriodic L:=by
    change (⋃i,fineIslands St i)=(criticalIter d c)⁻¹'(⋃i,actualFlower L i)
    rw [hPre]
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨St.enum i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨St.enum.symm i,by simpa [fineIslands] using hi⟩
  have hFG:stageFine St=stagePeriodic L∪G:=hExact.trans hC'
  have hCG:stagePeriodic L∩G⊆stageFineCusps St:=by
    intro z hz
    have hzF:z∈stageFine St:=hFG.symm ▸ (show z∈stagePeriodic L∪G from Or.inl hz.1)
    obtain ⟨i,hi⟩:=mem_iUnion.1 hzF
    obtain ⟨j,hj⟩:=hExtra' hz
    have hMark:f z∈K j:=hj ▸ St.oldMark j
    have hTar:f z∈K (finePhase St i):=St.phaseMaps i hi
    have he:j=finePhase St i:=by
      by_contra hn
      exact disjoint_left.1 (St.oldHoles.disj _ _ hn) hMark hTar
    refine mem_iUnion.2 ⟨i,hi,?_⟩
    change f z=f^[(finePhase St i).val] N.y
    simpa [he] using hj.symm
  have hGD:G∩stageY L H⊆stageAvoid L H η:=by
    intro z hz
    refine ⟨hz.2,?_⟩
    rintro ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with he|he
    · exact hz.2.2 (he.symm ▸ hη0)
    · exact hηout t ⟨he,ht.2⟩ (hFG.symm ▸ (show η t∈stagePeriodic L∪G from Or.inr hz.1))
  have hYo:IsOpen (stageY L H):=St.oldHoles.openDomain
  have hDo:IsOpen (stageAvoid L H η):=hYo.sdiff (isCompact_Icc.image hη).isClosed
  have hSafe:MapsTo f (stageZ St\stageAvoid L H η) (f '' (η '' Icc 0 1)):=by
    intro z hz
    have hy:z∈stageY L H:=St.nested hz.1
    have hE:z∈η '' Icc 0 1:=by
      by_contra h
      exact hz.2 ⟨hy,h⟩
    exact mem_image_of_mem f hE
  obtain ⟨W,ξ,hGeo,hTrace,hHost⟩:=actual_AL_physical_stage_hosts hd hq hp hc hy hH Lold L O R hSub S₀ N St A B
    η hη hη0 hηNo hηout
  exact ⟨⟨G,hClosed,hFG,hCG,hGD,hDo,hYo,hSafe,W,ξ,hGeo,hTrace,hHost⟩⟩

/-- Both true occupied sides at every periodic cusp imply that every
active coarse marked interval is shorter than one complete turn. -/
theorem actual_AL_stage_coarse_num_two {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y)))
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:Registry hd c (Y:=stageZ St) (Y':=stageY L H)
      (K:=fineIslands St) (M:=fineMarkSet St) (K':=actualFlower L) (M':=coarseMarkSet St)
      (fun i=>A.P (some i)) (fun i=>B.P (some i)) (fun i=>A.h (some i)) (fun i=>B.h (some i))
      A.refl B.refl (criticalIter d c)):
    ∀j,2≤G.targetNum j:=by
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy Lold L S₀ N
  intro j
  obtain ⟨_,⟨u,v,hGap,_,_,_⟩,_⟩:=actual_relative_marked_children_geometry hd hq j.isLt hc hPer Lold L
    O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hY
    N.gap.1 N.phaseFixed N.phaseMinimal
  let k:Fin q:=⟨0,by omega⟩
  have hG:=hGap k
  have hb: (criticalIter d c)^[j.val] N.y∈coarseMarkSet St j:=rfl
  have hMat:=actual_relative_flower_every_pair_material hd hq hc hPer Lold L O R hSub hY
    N.gap.1 N.phaseFixed N.phaseMinimal j
  have hOcc:=hMat.2 (u k) (v k) hG.1.2.2.1 hG.2 hG.1.1 hG.1.2.1
  exact actual_two_occupied_marks_count hd hc.1 (B.ext j) (B.refl j) (St.oldCompact j)
    (St.oldGlobal j) (St.oldMark j) hb hG.1.2.2.1 hG.2
    (by simp only [physicalStrip_eq_angle_ray]; exact hG.1.1)
    (by simp only [physicalStrip_eq_angle_ray]; exact hG.1.2.1)
    (closure_nonempty_iff.1 ⟨_,hOcc.1⟩) (closure_nonempty_iff.1 ⟨_,hOcc.2⟩)
    (G.targetNum j) (G.targetR j) (G.allTargetMarks j)

end GeneralMultibrot.ActualALMeasuredSelection
