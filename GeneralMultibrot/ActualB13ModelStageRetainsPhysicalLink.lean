/- A true model satellite mark and a true transported child return
realize a genuine Stage on the model parameter, with exactly the
transported critical-zero survivor. Key point: equality of little
fills, not just model wake or copy membership. -/
module
public import GeneralMultibrot.ActualGRModelStageRealization
public import GeneralMultibrot.ActualPairedPhysicalStageTower
public import GeneralMultibrot.ActualStageFromPhysicalReturnStrong
public import GeneralMultibrot.ActualGRStageSemicontinuity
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
open GeneralMultibrot.ActualGRModelStageRealization GeneralMultibrot.ActualPairedPhysicalStageTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

/-- Given an actual satellite return, the constructed true Stage has
the identical critical-zero fill. Its parameter-wake mark is the
actual selected shortest pair and has full narrow survivor equality. -/
theorem actual_physical_model_stage_of_return_exact_fill {d m q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hp:ExactPeriodicPoint d a b m)
    (R:MarkedReturnData d (m*q) a)(hb:b∈littleFill R.L)
    {A B:ℝ}(hA:A∈landingAngles d hd a b)(hB:B∈landingAngles d hd a b)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^(m*q))=phaseAngle A)
    (hMin:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→m*q≤j):
    ∃ S:PhysicalStage d hd E a a m q,stageZeroSurvivor S.S a=littleFill R.L:=by
  have hRefl:Indistinguishable d a a:=fun L _ _ h _=>mem_connectedComponentIn h
  obtain ⟨u,S,hLink,hRoot,hCopy,i,hi,hx,hxK⟩:=actual_paired_satellite_stage_from_physical_return_with_parent_closure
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
  exact ⟨⟨S,u,hLink,hRoot,hCopy⟩,hK.trans hEq⟩

/-- The actual model of any controlled first return receives each
deeper source satellite return with its true relative period and
EXACT J-image critical-zero fill, marked by a genuine model Stage. -/
theorem actual_transport_deeper_physical_model_stage {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c b:ℂ}(hc:c∈RepellingInfinite d)
    (P:MarkedReturnData d n c)(Old:MarkedReturnData d (n*m) c)(Child:MarkedReturnData d ((n*m)*q) c)
    (hOld:littleFill Old.L⊆littleFill P.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hb:b∈littleFill Child.L)(hp:ExactPeriodicPoint d c b (n*m))
    {θ φ:ℝ}(hθ:θ∈landingAngles d hd c b)(hφ:φ∈landingAngles d hd c b)
    (hNe:phaseAngle θ≠phaseAngle φ)(hPer:(phaseAngle θ)^(d^((n*m)*q))=phaseAngle θ)
    (hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→(n*m)*q≤j)
    {a:ℂ}(ha:a∈multibrotSet d)(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill P.L=filledJuliaSet d a):
    a∈RepellingInfinite d ∧
      ∃ S:PhysicalStage d hd E a a m q,stageZeroSurvivor S.S a=J '' littleFill Child.L:=by
  have haR:=actual_straightened_parameter_repellingInfinite hd hn hc ha P.L P.zero hJ0
    J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _) hConj hImg
    (fun W hWo _=>J.isOpenMap W hWo)
  have hcSub:littleFill Child.L⊆littleFill P.L:=hChild.trans hOld
  let Ch : MarkedReturnData d (n*(m*q)) c:=Nat.mul_assoc n m q ▸ Child
  have hCh:littleFill Ch.L=littleFill Child.L:=markedReturn_cast_fill_eq (Nat.mul_assoc n m q) Child
  obtain ⟨R,hR⟩:=actual_forward_nested_little_return hd hn (Nat.mul_pos hm (by omega)) P
    Ch (by rw [hCh];exact hcSub) J hJ0 hConj
  rw [hCh] at hR
  have hRb:J b∈littleFill R.L:=hR.symm ▸ mem_image_of_mem J hb
  obtain ⟨hP,A,B,hA,hB,hAB,hAP,hAM⟩:=actual_relative_satellite_phase_pair hd hn hm hq hc ha P Old Child
    hOld hChild hb hp hθ hφ hNe hPer hMin J hConj hImg
  obtain ⟨S,hS⟩:=actual_physical_model_stage_of_return_exact_fill hd hq E hE haR hP R hRb hA hB hAB hAP hAM
  exact ⟨haR,S,hS.trans hR⟩
end GeneralMultibrot.ActualNormalizedFilledEnd
