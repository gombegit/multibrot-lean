/-
Marked refinement of the physical Stage extraction. In addition to
the audited physical Stage fields, EVERY chosen divider is explicitly
in the raw paired recursion's actual critical-value little fill.
For a supplied initial physical Stage the dependent initial witness
is exactly retained, not merely its period or center.
-/
module
public import GeneralMultibrot.ActualPairedPhysicalStageTower

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualStageFromPhysicalReturnStrong
open GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
set_option maxHeartbeats 2000000

theorem actual_marked_physical_stage_from_tracked {d p q m:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(T:TrackedReturn d hd a m)(hm:m=p*q)(hxK:x∈littleFill T.L)
    {A B:ℝ}(hG:NextGap (landingAngles d hd a x) A B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):
    ∃W:PhysicalStage d hd E a b p q,∃i<p,W.S.x=orbitPoint d a x i∧
      W.S.x∈criticalIter d a '' littleFill T.L:=by
  subst m
  obtain ⟨u,S,hLink,hRoot,hbCopy,i,hi,hxi,hMark⟩:=
    actual_paired_satellite_stage_from_physical_return_with_parent_closure
      hd hq E hE ha hb hCut hx T.L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0 hxK
        hG.1 hG.2.1 (phaseAngle_ne_of_strict_turn hG.2.2.1 hB1) hAP hAM
  exact ⟨⟨S,u,hLink,hRoot,hbCopy⟩,i,hi,hxi,hMark⟩

theorem actual_marked_physical_stage_of_satellite_step {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S T:PairState d hd a b}(hStep:ActualSatelliteStep hd S T):
    ∃ q:ℕ,2≤q∧T.1=S.1*q∧∃W:PhysicalStage d hd E a b S.1 q,
      W.S.x∈criticalIter d a '' littleFill T.2.base.left.L:=by
  rcases S with ⟨p,S⟩
  rcases T with ⟨m,T⟩
  obtain ⟨q,hq,hm,_,_,x,hxK,y,hyK,hx,hy,A,B,hG,hG',hB1,hAP,hAM,_,_,_,_⟩:=hStep
  change m=p*q at hm
  obtain ⟨W,i,hi,hxi,hMark⟩:=actual_marked_physical_stage_from_tracked hd hq E hE ha hb hCut
    hx T.base.left hm hxK hG hB1 hAP hAM
  exact ⟨q,hq,hm,W,hMark⟩

theorem physical_stage_period_cast_mark {d p p' q:ℕ}{hd:2≤d}{E:ExteriorData d}{a b:ℂ}
    (h:p=p')(W:PhysicalStage d hd E a b p q):
    (show PhysicalStage d hd E a b p' q from h ▸ W).S.x=W.S.x:=by
  subst p'
  rfl

/-- The actual arbitrary-base tower carries the marked real divider
in the corresponding raw recursive return at each depth. -/
theorem actual_marked_physical_tower_of_paired_recursion {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hSteps:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃ T:PhysicalTower d hd E a b (s 0).1,
      (∀i:ℕ,towerPeriod (s 0).1 T.q i=(s i).1)∧
      ∀i:ℕ,(T.stage i).S.x∈criticalIter d a '' littleFill (s (i+1)).2.base.left.L:=by
  classical
  choose q hq hMul W hMark using fun i:ℕ=>actual_marked_physical_stage_of_satellite_step hd E hE ha hb hCut (hSteps i)
  have hP:∀i:ℕ,towerPeriod (s 0).1 q i=(s i).1:=by
    intro i;induction i with
    | zero=>rfl
    | succ i ih=>change towerPeriod (s 0).1 q i*q i=(s (i+1)).1;rw [ih];exact (hMul i).symm
  let V(i:ℕ):PhysicalStage d hd E a b (towerPeriod (s 0).1 q i) (q i):=(hP i).symm ▸ W i
  refine ⟨⟨q,V⟩,hP,?_⟩
  intro i
  change (V i).S.x∈criticalIter d a '' littleFill (s (i+1)).2.base.left.L
  rw [show (V i).S.x=(W i).S.x from physical_stage_period_cast_mark (hP i).symm (W i)]
  exact hMark i

/-- Exact initial Stage equality under the period transport, and the
same raw physical-mark membership at every later step. -/
theorem actual_marked_physical_tower_with_initial_stage {d p q₀:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (W₀:PhysicalStage d hd E a b p q₀)
    (s:ℕ→PairState d hd a b)(h0:(s 0).1=p*q₀)
    (hSteps:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃ T:PhysicalTower d hd E a b p,∃ h:T.q 0=q₀,
      (show PhysicalStage d hd E a b p q₀ from h ▸ T.stage 0)=W₀∧
      (∀i:ℕ,towerPeriod p T.q (i+1)=(s i).1)∧
      ∀i:ℕ,(T.stage (i+1)).S.x∈criticalIter d a '' littleFill (s (i+1)).2.base.left.L:=by
  classical
  choose q hq hMul W hMark using fun i:ℕ=>actual_marked_physical_stage_of_satellite_step hd E hE ha hb hCut (hSteps i)
  let Q:ℕ→ℕ:=fun i=>match i with
    | 0 => q₀
    |i+1=>q i
  have hP:∀i:ℕ,towerPeriod p Q (i+1)=(s i).1:=by
    intro i;induction i with
    |zero=>exact h0.symm
    |succ i ih=>
      change towerPeriod p Q (i+1)*q i=(s (i+1)).1
      rw [ih];exact (hMul i).symm
  let V:(i:ℕ)→PhysicalStage d hd E a b (towerPeriod p Q i) (Q i):=fun i=>match i with
    | 0 => W₀
    |i+1=>(hP i).symm ▸ W i
  refine ⟨⟨Q,V⟩,rfl,rfl,hP,?_⟩
  intro i
  change (V (i+1)).S.x∈criticalIter d a '' littleFill (s (i+1)).2.base.left.L
  rw [show (V (i+1)).S.x=(W i).S.x from physical_stage_period_cast_mark (hP i).symm (W i)]
  exact hMark i

end GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
