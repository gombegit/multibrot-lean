/- Retain the actual source marked orbit in model Stage realization. -/
module
public import GeneralMultibrot.ActualGRModelStageRealization
public import GeneralMultibrot.ActualDLRepellingStageLevel
public import GeneralMultibrot.ActualDLLittleCycleAttachments
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualStageFromPhysicalReturnStrong
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualLittleFillCanonicalEquality
open GeneralMultibrot.ActualGRForwardNestedReturn GeneralMultibrot.ActualGRModelPhaseTransport
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer GeneralMultibrot.ActualGRLocalControlledReturn
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDLRepellingStageLevel GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLLittleCycleAttachments
namespace GeneralMultibrot.ActualDLModelLevelMark
set_option maxHeartbeats 2200000

/-- Given an actual satellite return, the constructed true Stage has
the identical critical-zero fill. Its parameter-wake mark is the
actual selected shortest pair and has full narrow survivor equality. -/
theorem actual_stage_of_return_exact_fill_with_mark {d m q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hp:ExactPeriodicPoint d a b m)
    (R:MarkedReturnData d (m*q) a)(hb:b∈littleFill R.L)
    {A B:ℝ}(hA:A∈landingAngles d hd a b)(hB:B∈landingAngles d hd a b)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^(m*q))=phaseAngle A)
    (hMin:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→m*q≤j):
    ∃ S:Stage hd E a m q,stageZeroSurvivor S a=littleFill R.L∧(∃i<m,S.x=orbitPoint d a b i):=by
  have hRefl:Indistinguishable d a a:=fun L _ _ h _=>mem_connectedComponentIn h
  obtain ⟨u,S,_,_,_,i,hi,hx,hxK⟩:=actual_paired_satellite_stage_from_physical_return_with_parent_closure
    hd hq E hE ha ha hRefl hp R.L R.component R.connected R.bounded R.full R.skip R.zero hb hA hB hNe hPer hMin
  have hxFix: (criticalIter d a)^[m*q] S.x=S.x:=
    (show IsPeriodicPt (criticalIter d a) m S.x from S.xExact.periodic.2).mul_const q
  have hxRep:1<‖cycleMultiplier d a S.x (m*q)‖:=ha.2.1 S.x _ ⟨S.pos,hxFix⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,_,hcS,_,_⟩:=S.mark hE ha.1 S.aWake
  have he:y=S.x:=tendsto_nhds_unique hyA S.aLeft
  have hSchar:a∈gapSector hd a S.x S.A S.B:=he ▸ hcS
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd S.pos ha R.L R.component R.connected
    R.bounded R.full R.skip R.zero hxK S.AB S.B1 S.aLeft S.aRight S.AP hxFix hSchar
  obtain ⟨L,hU,hConn,hB,hFull,hSkip,h0,hK⟩:=actual_stage_zero_survivor_is_littleFill hd E hE S S.aInCopy S.a_ne_root
  have hSub:littleFill R.L⊆littleFill L:=by
    rw [←hK]
    intro z hz
    change ∀j:ℕ,((criticalIter d a)^[m*q])^[j] (criticalIter d a z)∈closure (narrowPuzzle hd a (m*q) S.A S.B)
    intro j
    have hInv:MapsTo ((criticalIter d a)^[m*q]) (littleFill R.L) (littleFill R.L):=fun _ hz=>littleFill_return_invariant R.L hz
    apply hRec.1
    refine ⟨_,hInv.iterate j hz,?_⟩
    change criticalIter d a (((criticalIter d a)^[m*q])^[j] z)=((criticalIter d a)^[m*q])^[j] (criticalIter d a z)
    exact ((Commute.self_iterate (criticalIter d a) (m*q)).iterate_right j) z
  have hEq:=actual_little_fill_eq_from_containment hd S.pos R.L L R.component hU R.connected hConn
    R.bounded hB R.full hFull R.skip hSkip R.zero (hSub.trans (littleFill_subset_U L))
  exact ⟨S,hK.trans hEq,i,hi,hx⟩



/-- The actual characteristic level belongs to the precise value
phase g(b), not an arbitrary rotation of the underlying dividing
periodic orbit. This uses true uniqueness of distinct same-level
value-phase intersection. -/
theorem actual_stage_model_value_mark {d m q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hp:ExactPeriodicPoint d a b m)
    (R:MarkedReturnData d (m*q) a)(hb:b∈littleFill R.L)
    {A B:ℝ}(hA:A∈landingAngles d hd a b)(hB:B∈landingAngles d hd a b)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^(m*q))=phaseAngle A)
    (hMin:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→m*q≤j):
    ∃ S:Stage hd E a m q,
      stageZeroSurvivor S a=littleFill R.L∧
      S.x=criticalIter d a b∧
      Nonempty (Level (n:=m*q) hd a (criticalIter d a b) S.A S.B (criticalIter d a ''littleFill R.L)):=by
  let g:=criticalIter d a
  obtain ⟨S,hS,i,hi,hx⟩:=actual_stage_of_return_exact_fill_with_mark hd hq E hE ha hp R hb hA hB hNe hPer hMin
  obtain ⟨y,⟨G⟩⟩:=actual_DL_level_at_repellingInfinite S hE S.aInCopy ha S.a_ne_root
  have hy:y=S.x:=tendsto_nhds_unique G.gap.1 S.aLeft
  subst y
  have hVal:stageValueSurvivor S a=g ''littleFill R.L:=by
    rw[←hS];exact (actual_value_survivor_eq_image_zero S).symm
  let N:Level (n:=m*q) hd a S.x S.A S.B (g ''littleFill R.L):=hVal ▸ G
  let j:ℕ:=1+m-i
  have hj:i+j=1+m:=by dsimp[j];omega
  have hOrb:orbitPoint d a S.x j=g b:=by
    rw[hx,←orbitPoint_add,Nat.add_comm j i,hj]
    change g^[1+m] b=g b
    have hFix:g^[m] b=b:=hp.periodic.2
    rw[iterate_add_apply,hFix,iterate_one]
  let r:ℕ:=j%m
  have hr:r<m:=Nat.mod_lt _ hp.1
  have hOrbr:orbitPoint d a S.x r=g b:=by
    change orbitPoint d a S.x (j%m)=g b
    rw[←orbitPoint_mod_period S.xExact.periodic j];exact hOrb
  have hMark:S.x=g b:=by
    by_cases h0:r=0
    · simpa only[h0,orbitPoint_zero] using hOrbr
    · have hN:r<m*q:=hr.trans_le (by simpa using Nat.mul_le_mul_left m (show 1≤q by omega))
      have hm:g b∈g ''littleFill R.L∩g^[r] ''(g ''littleFill R.L):=⟨mem_image_of_mem _ hb,
        hOrbr ▸ (show orbitPoint d a S.x r∈g^[r] ''(g ''littleFill R.L) from mem_image_of_mem _ N.oldPoint)⟩
      exact (mem_singleton_iff.1 (actual_level_value_separation ha.1 N r (Nat.pos_of_ne_zero h0) hN hm)).symm
  have hNMark:Level (n:=m*q) hd a (g b) S.A S.B (g ''littleFill R.L):=by rw[←hMark];exact N
  exact ⟨S,hS,hMark,⟨hNMark⟩⟩

end GeneralMultibrot.ActualDLModelLevelMark
