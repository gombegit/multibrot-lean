/- The primitive defining-center information must come from the
actual primitive copy, not from Linked. Here the SAME linked center
is witnessed in the genuine, full-period characteristic narrow
copy. The actual copy-return theorem supplies disjoint compact
little phases, hence disjoint closed center Fatou phases. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCopyReturns
public import GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveAllCopyReturns GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
open GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
set_option autoImplicit false
set_option maxHeartbeats 3800000

/-- All standard data of one literal full-period primitive narrow
copy, WITH membership of the nominated linked center b itself.
No center closure-disjointness is included among these data. -/
structure PrimitiveCopyMember {d p:ℕ}(hd:2≤d)(b:ℂ) where
  E:ExteriorData d
  chart:∀c,E.chart c=parameterPhi d hd c
  a : ℂ
  x : ℂ
  r : ℂ
  inM:a∈multibrotSet d
  period:ExactPeriodicPoint d a x p
  repelling:1<‖cycleMultiplier d a x p‖
  A : ℝ
  B : ℝ
  AB:A<B
  B1:B<A+1
  landA:A∈landingAngles d hd a x
  landB:B∈landingAngles d hd a x
  angleA:(phaseAngle A)^(d^p)=phaseAngle A
  angleB:(phaseAngle B)^(d^p)=phaseAngle B
  minPeriod:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j
  minGap:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
    β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α
  gapEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B
  rootA:PeriodicLanded E r (phaseAngle A)
  rootB:PeriodicLanded E r (phaseAngle B)
  rootPar:r∈parabolicReturnParameters d p
  wake:a∈Wake E A B r (parameterStrip E (1,(A+B)/2))
  wakeProfile:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
    let V:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
    V\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)
  member:b∈actualNarrowCopy hd E p A B r

/-- True off-root return of the actual primitive copy member.
Hyperbolicity of the exact center excludes equality with the
parabolic attaching root. -/
theorem actual_primitive_copy_member_return {d p:ℕ}(hd:2≤d)(hp:2≤p){b:ℂ}
    (hc:IsCenter d b p)(W:PrimitiveCopyMember (p:=p) hd b):
    ∃R:MarkedReturnData d p b,
      ∀i<p,∀j<p,i≠j→Disjoint
        ((criticalIter d b)^[i] ''littleFill R.L)
        ((criticalIter d b)^[j] ''littleFill R.L):=by
  have hNe:b≠W.r:=by
    intro he
    exact hyperbolic_not_parabolicReturn hd (hc.hasAttractingCycle hd)
      (show b∈parabolicReturnParameters d p from he.symm ▸ W.rootPar)
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,R,hyK,hcK,hDis⟩:=
    actual_wake_primitive_narrow_copy_disjoint_returns hd hp W.E W.chart
      W.inM W.period W.repelling W.AB W.B1 W.landA W.landB W.angleA W.angleB W.minPeriod W.minGap W.gapEx
      W.rootA W.rootB W.wake W.wakeProfile b W.member hNe
  exact ⟨R,hDis⟩

/-- The same actual linked center is primitive. Linked supplies exact
center period; only membership of the true primitive characteristic
copy supplies closure-disjointness. -/
theorem actual_linked_primitive_copy_center_data {d p:ℕ}(hd:2≤d)(hp:2≤p){a c:ℂ}{V:Set ℂ}
    (hLink:Linked d p c V a)(W:PrimitiveCopyMember (p:=p) hd a):
    IsCenter d a p ∧
    ∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d a i)) (closure (U d a j)):=by
  have hc:=actual_linked_exact_center (by omega:0<p) hLink
  obtain ⟨R,hDis⟩:=actual_primitive_copy_member_return hd hp hc W
  exact ⟨hc,actual_primitive_center_phase_disjoint_from_return hd hc R.L R.zero hDis⟩

/-- If the literal primitive copy is already assigned its defining
period-p center b, the SAME linked center a in that copy equals b.
No choice of a different primitive center is substituted. -/
theorem actual_linked_center_eq_named_primitive_copy_center {d p:ℕ}
    (hd:2≤d)(hp:2≤p){a b c:ℂ}{V:Set ℂ}
    (hLink:Linked d p c V a)(W:PrimitiveCopyMember (p:=p) hd a)
    (hb:IsCenter d b p)(hrb:W.r∈closure (connectedComponentIn (hyperbolicLocus d) b)):
    a=b:=by
  have ha:=actual_linked_exact_center (by omega:0<p) hLink
  exact actual_primitive_narrow_copy_center_unique hd hp W.E W.chart
    W.inM W.period W.repelling W.AB W.B1 W.landA W.landB W.angleA W.angleB
    W.minPeriod W.minGap W.gapEx W.rootA W.rootB W.rootPar W.wake W.wakeProfile hb hrb ha W.member

/-- The exact eventual primitive-center input needed by the corrected
near-class measured width consumer is DERIVED once its high-level
copy membership is attached to the linked center sequence. This is
not implied by the generic near-class hypotheses without hCopy. -/
theorem actual_eventual_linked_primitive_phase_disjoint {d:ℕ}(hd:2≤d)
    {p:ℕ→ℕ}(hp:∀j,2≤p j){c a:ℕ→ℂ}{V:ℕ→Set ℂ}
    (hLink:∀j,Linked d (p j) (c j) (V j) (a j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=p j) hd (a j))):
    ∀ᶠ j in atTop,∀i:ℕ,i<p j→∀i':ℕ,i'<p j→i≠i'→
      Disjoint (closure (U d (a j) i)) (closure (U d (a j) i')):=by
  filter_upwards[hCopy] with j hj
  obtain ⟨W⟩:=hj
  exact (actual_linked_primitive_copy_center_data hd (hp j) (hLink j) W).2

/-- Simpler adapter when the high-level actual return has already
been retained instead of the full portrait data. -/
theorem actual_eventual_linked_primitive_phase_disjoint_of_returns {d:ℕ}(hd:2≤d)
    {p:ℕ→ℕ}(hp:∀j,2≤p j){c a:ℕ→ℂ}{V:ℕ→Set ℂ}
    (hLink:∀j,Linked d (p j) (c j) (V j) (a j))
    (hR:∀ᶠ j in atTop,∃R:MarkedReturnData d (p j) (a j),
      ∀i<p j,∀i'<p j,i≠i'→Disjoint ((criticalIter d (a j))^[i] ''littleFill R.L)
        ((criticalIter d (a j))^[i'] ''littleFill R.L)):
    ∀ᶠ j in atTop,∀i:ℕ,i<p j→∀i':ℕ,i'<p j→i≠i'→
      Disjoint (closure (U d (a j) i)) (closure (U d (a j) i')):=by
  filter_upwards[hR] with j hj
  obtain ⟨R,hDis⟩:=hj
  exact actual_primitive_center_phase_disjoint_from_return hd
    (actual_linked_exact_center (by have:=hp j;omega:0<p j) (hLink j)) R.L R.zero hDis

end GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
