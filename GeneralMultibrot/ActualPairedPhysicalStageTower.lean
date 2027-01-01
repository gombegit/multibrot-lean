/-
Extraction of a true parameter-plane satellite tower from an
arbitrary actual paired pure-satellite dynamical recursion.
Every stage is constructed from that recursion's genuine tracked
return and exact physical ray portrait; the parameter-copy
membership of BOTH parameters, actual center Link, and actual root
in parent component closure follow from the verified constructor.
Adjacent centers and roots then agree by the checked connected
narrow-copy theorem, not by assuming symbolic tuning or arbitrary
hyperbolic centers chosen in a broad wake.
-/
module
public import GeneralMultibrot.ActualConsecutiveSatelliteChainFull
public import GeneralMultibrot.ActualStrongPairedSatelliteCensus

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
open GeneralMultibrot.ActualConsecutiveSatelliteChainFull GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPairedPhysicalStageTower
set_option maxHeartbeats 2500000

/-- One actual parameter-plane stage, obtained from a physical paired
return. The preceding center is retained, and both parameters belong
to the exact compact connected narrow survivor copy. -/
structure PhysicalStage (d:ℕ)(hd:2≤d)(E:ExteriorData d)(a b:ℂ)(p q:ℕ) where
  S : Stage hd E a p q
  parent : ℂ
  link : Link d p q parent S.center
  rootParent : S.r∈closure (connectedComponentIn (hyperbolicLocus d) parent)
  bCopy : b∈S.copy

theorem actual_physical_stage_from_tracked {d p q m:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(T:TrackedReturn d hd a m)(hm:m=p*q)(hxK:x∈littleFill T.L)
    {A B:ℝ}(hG:NextGap (landingAngles d hd a x) A B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):
    Nonempty (PhysicalStage d hd E a b p q):=by
  subst m
  obtain ⟨u,S,hLink,hRoot,hbCopy,_⟩:=actual_paired_satellite_stage_from_physical_return_with_parent_closure
    hd hq E hE ha hb hCut hx T.L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0 hxK
      hG.1 hG.2.1 (phaseAngle_ne_of_strict_turn hG.2.2.1 hB1) hAP hAM
  exact ⟨⟨S,u,hLink,hRoot,hbCopy⟩⟩

/-- Every actual successful paired recursive step supplies a genuine
physical parameter stage, not an assumed Link or tuning mark. -/
theorem actual_physical_stage_of_satellite_step {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S T:PairState d hd a b}(hStep:ActualSatelliteStep hd S T):
    ∃ q:ℕ,2≤q∧T.1=S.1*q∧Nonempty (PhysicalStage d hd E a b S.1 q):=by
  rcases S with ⟨p,S⟩
  rcases T with ⟨m,T⟩
  obtain ⟨q,hq,hm,_,_,x,hxK,y,hyK,hx,hy,A,B,hG,hG',hB1,hAP,hAM,_,_,_,_⟩:=hStep
  change m=p*q at hm
  exact ⟨q,hq,hm,actual_physical_stage_from_tracked hd hq E hE ha hb hCut hx T.base.left hm hxK hG hB1 hAP hAM⟩

/-- The actual return periods of a physical satellite tower. -/
def towerPeriod (base:ℕ)(q:ℕ→ℕ):ℕ→ℕ
  | 0=>base
  | i+1=>towerPeriod base q i*q i

structure PhysicalTower (d:ℕ)(hd:2≤d)(E:ExteriorData d)(a b:ℂ)(base:ℕ) where
  q : ℕ→ℕ
  stage : (i:ℕ)→PhysicalStage d hd E a b (towerPeriod base q i) (q i)

/-- Arbitrary pure-satellite paired recursion, including an eventual
tail starting at a genuine primitive-return period, produces an
actual physical parameter stage at EVERY depth. Its base center is
retained by the first actual Link, hence is fixed, not changed with
depth. -/
theorem actual_physical_tower_of_paired_recursion {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hSteps:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃ T:PhysicalTower d hd E a b (s 0).1,∀i:ℕ,towerPeriod (s 0).1 T.q i=(s i).1:=by
  classical
  choose q hq hMul hStage using fun i:ℕ=>actual_physical_stage_of_satellite_step hd E hE ha hb hCut (hSteps i)
  have hP:∀i:ℕ,towerPeriod (s 0).1 q i=(s i).1:=by
    intro i;induction i with
    | zero=>rfl
    | succ i ih=>change towerPeriod (s 0).1 q i*q i=(s (i+1)).1;rw [ih];exact (hMul i).symm
  let W(i:ℕ):PhysicalStage d hd E a b (towerPeriod (s 0).1 q i) (q i):=
    (hP i).symm ▸ Classical.choice (hStage i)
  exact ⟨⟨q,W⟩,hP⟩

/-- The initial genuine stage is retained for an exact period-one
start; the later steps of the paired recursion are appended to it.
This avoids losing the first divider, as in a coarse census of
periods alone. -/
theorem actual_physical_tower_with_initial_stage {d p q₀:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (W₀:PhysicalStage d hd E a b p q₀)
    (s:ℕ→PairState d hd a b)(h0:(s 0).1=p*q₀)
    (hSteps:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃ T:PhysicalTower d hd E a b p,T.q 0=q₀∧
      ∀i:ℕ,towerPeriod p T.q (i+1)=(s i).1:=by
  classical
  choose q hq hMul hStage using fun i:ℕ=>actual_physical_stage_of_satellite_step hd E hE ha hb hCut (hSteps i)
  let Q:ℕ→ℕ:=fun i=>match i with
    | 0 => q₀
    |i+1=>q i
  have hP:∀i:ℕ,towerPeriod p Q (i+1)=(s i).1:=by
    intro i;induction i with
    |zero=>exact h0.symm
    |succ i ih=>
      change towerPeriod p Q (i+1)*q i=(s (i+1)).1
      rw [ih];exact (hMul i).symm
  let W:(i:ℕ)→PhysicalStage d hd E a b (towerPeriod p Q i) (Q i):=fun i=>match i with
    | 0 => W₀
    |i+1=>(hP i).symm ▸ Classical.choice (hStage i)
  exact ⟨⟨Q,W⟩,rfl,hP⟩

namespace PhysicalTower
variable {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a b:ℂ}{base:ℕ}

theorem two_le (T:PhysicalTower d hd E a b base)(i:ℕ):2≤T.q i:=(T.stage i).S.q_ge

theorem member_left (T:PhysicalTower d hd E a b base)(i:ℕ):a∈(T.stage i).S.copy:=(T.stage i).S.aInCopy
theorem member_right (T:PhysicalTower d hd E a b base)(i:ℕ):b∈(T.stage i).S.copy:=(T.stage i).bCopy

theorem actual_adjacent (T:PhysicalTower d hd E a b base)(hE:∀c,E.chart c=parameterPhi d hd c)(i:ℕ):
    Link d (towerPeriod base T.q (i+1)) (T.q (i+1)) (T.stage i).S.center (T.stage (i+1)).S.center∧
    (T.stage (i+1)).S.r∈closure (connectedComponentIn (hyperbolicLocus d) (T.stage i).S.center)∧
    (T.stage (i+1)).S.copy⊆(T.stage i).S.copy∧
    (T.stage (i+1)).S.copy⊆(T.stage i).S.wake:=by
  let P:Stage hd E a (towerPeriod base T.q i) (T.q i):=(T.stage i).S
  let C:Stage hd E a (towerPeriod base T.q i*T.q i) (T.q (i+1)):=(T.stage (i+1)).S
  obtain ⟨hL,hR⟩:=actual_consecutive_satellite_link_and_root_full hd E hE P C (T.stage (i+1)).link (T.stage (i+1)).rootParent
  obtain ⟨hIn,hW,_⟩:=actual_consecutive_satellite_copies_nested_full hd E hE P C
  exact ⟨hL,hR,hIn,hW⟩

theorem nested (T:PhysicalTower d hd E a b base)(hE:∀c,E.chart c=parameterPhi d hd c):
    Antitone (fun i:ℕ=>(T.stage i).S.copy):=
  antitone_nat_of_succ_le (fun i=>(T.actual_adjacent hE i).2.2.1)

/-- A genuine period-one initial parent is actually the main center 0.
For bounded relative periods, every later actual center belongs to
the verified bounded-center chain starting from that center.
-/
theorem bounded_main_chain (T:PhysicalTower d hd E a b 1)(hE:∀c,E.chart c=parameterPhi d hd c)
    {Q:ℕ}(hQ:∀i:ℕ,T.q i≤Q):
    ∀ i:ℕ,Chain d Q (towerPeriod 1 T.q (i+1)) (T.stage i).S.center:=by
  have hc:(T.stage 0).parent=0:=by
    have h:orbitPoint d (T.stage 0).parent 0 1=0:=(T.stage 0).link.ha.periodic.2
    change (criticalIter d (T.stage 0).parent)^[1] 0=0 at h
    simpa [criticalIter,zero_pow (by omega:d≠0)] using h
  have hMain0:Chain d Q 1 0:=Chain.main (hc ▸ (T.stage 0).link.ha)
  have hMain:Chain d Q 1 (T.stage 0).parent:=hc.symm ▸ hMain0
  intro i;induction i with
  |zero=>exact Chain.sat hMain (T.stage 0).link (hQ 0)
  |succ i ih=>exact Chain.sat ih (T.actual_adjacent hE i).1 (hQ (i+1))

end PhysicalTower
end GeneralMultibrot.ActualPairedPhysicalStageTower
