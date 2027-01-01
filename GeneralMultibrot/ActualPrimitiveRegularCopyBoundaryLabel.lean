/- Actual regular primitive boundary marked label and the precise finite exception census. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
public import GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraphTotal
public import GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
public import GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
public import GeneralMultibrot.ActualPrimitiveActualCopyUniformCap
public import GeneralMultibrot.ActualPrimitiveRawCopySameCenterLink
public import GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
public import GeneralMultibrot.ActualPrimitivePuncturedSeedFromNoDecoration
public import GeneralMultibrot.ActualPrimitivePortraitCenter
public import GeneralMultibrot.ActualCharacteristicGapWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveActualCopyUniformCap
open GeneralMultibrot.ActualPrimitiveRawCopySameCenterLink
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPrimitivePortraitCenter
open GeneralMultibrot.ActualPrimitivePuncturedSeedFromNoDecoration
open GeneralMultibrot.ActualPrimitiveNarrowConnected GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
open GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraphTotal
open GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
open GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualCFreeGapPullback (gapSector)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualWakeHyperbolicSupport (hyperbolic_not_parabolicReturn)
namespace GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
set_option maxHeartbeats 5000000

theorem actual_narrow_copy_nonroot_marked_linked_return {d p:ℕ}(hd:2≤d)(hp:2≤p){a:ℂ}
    (ha:IsCenter d a p)(W:PrimitiveCopyMember (p:=p) hd a)
    (hT:IsPreconnected (actualNarrowCopy hd W.E p W.A W.B W.r\{W.r})):
    ∀c∈actualNarrowCopy hd W.E p W.A W.B W.r\{W.r},
      ∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
        W.A∈landingAngles d hd c y∧W.B∈landingAngles d hd c y∧
      ∃R:MarkedReturnData d p c,y∈criticalIter d c ''littleFill R.L∧
        (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
          ((criticalIter d c)^[j] ''littleFill R.L))∧
        littleFill R.L={w:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) w∈closure (narrowPuzzle hd c p W.A W.B)}∧
        ∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c V a:=by
  classical
  let N:=actualNarrowCopy hd W.E p W.A W.B W.r
  let T:=N\{W.r}
  have hTM:T⊆multibrotSet d:=fun z hz=>hz.1.1
  have hCenterNe:a≠W.r:=by
    intro he
    exact hyperbolic_not_parabolicReturn hd (ha.hasAttractingCycle hd)
      (show a∈parabolicReturnParameters d p from he.symm ▸ W.rootPar)
  let a':T:=⟨a,W.member,hCenterNe⟩
  have hReturns:∀z:T,∃y:ℂ,ExactPeriodicPoint d z y p∧1<‖cycleMultiplier d z y p‖∧
      W.A∈landingAngles d hd z y∧W.B∈landingAngles d hd z y∧
      (∀j:ℕ,landingAngles d hd W.a (orbitPoint d W.a W.x j)=landingAngles d hd z (orbitPoint d z y j))∧
      ∃R:MarkedReturnData d p z,
      y∈criticalIter d z ''littleFill R.L∧(z:ℂ)∈criticalIter d z ''littleFill R.L∧
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d z)^[i] ''littleFill R.L)
        ((criticalIter d z)^[j] ''littleFill R.L))∧
      littleFill R.L={w:ℂ|∀j:ℕ,((criticalIter d z)^[p*j+1]) w∈closure (narrowPuzzle hd z p W.A W.B)}:=fun z=>
    actual_wake_primitive_narrow_copy_exact_central_raw_returns hd hp W.E W.chart
      W.inM W.period W.repelling W.AB W.B1 W.landA W.landB W.angleA W.angleB W.minPeriod W.minGap W.gapEx
      W.rootA W.rootB W.wake W.wakeProfile z z.2.1 z.2.2
  choose Y hY hRep hA hB hSame R hYK hcK hDis hEq using hReturns
  have hMark:∀z:T,
      (z:ℂ)∈gapSector hd z (Y z) W.A W.B∧
      (∀j:ℕ,∀α∈landingAngles d hd z (orbitPoint d z (Y z) j),α∉Ioo W.A W.B)∧
      (∀j:ℕ,∀α∈landingAngles d hd z (orbitPoint d z (Y z) j),
        Disjoint (actualClosedRay hd z α (orbitPoint d z (Y z) j)) (gapSector hd z (Y z) W.A W.B)):=by
    intro z
    have hzW:(z:ℂ)∈Wake W.E W.A W.B W.r (parameterStrip W.E (1,(W.A+W.B)/2)):=
      (z.2.1.2.resolve_left z.2.2).1
    obtain ⟨y,hy,hyRep,hyA,hyB,hySame,hU,hEx,hAvoid⟩:=
      GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn.actual_wake_primitive_characteristic_full hd W.E W.chart W.inM W.period W.repelling W.AB W.B1
        W.landA W.landB W.angleA W.angleB W.minPeriod W.minGap W.gapEx W.rootA W.rootB
        W.wake W.wakeProfile (hTM z.2) hzW
    have he:y=Y z:=tendsto_nhds_unique hyA (hA z)
    exact ⟨he ▸ hU,he ▸ hEx,he ▸ hAvoid⟩
  have hLink:=actual_raw_copy_same_center_link hd hp hT hTM W.AB W.B1
    W.angleA W.angleB W.minPeriod (fun z=>⟨(hY z).periodic,hRep z⟩) hA hB
    (fun z=>(hMark z).1) (fun z=>(hMark z).2.1) (fun z=>(hMark z).2.2)
    R hDis hEq a' ha
  intro z hz
  let z':T:=⟨z,hz⟩
  exact ⟨Y z',hY z',hRep z',hA z',hB z',R z',hYK z',hDis z',hEq z',hLink z'⟩


/-- Each regular actual boundary point receives its own exact marked
hybrid model and linked raw return, with normalized coefficient on
the true model boundary. The excluded parameter set is finite (all
period-p multiplier-one parameters), including the attaching root. -/
theorem actual_regular_primitive_copy_boundary_model {d p:ℕ}(hd:2≤d)(hp:2≤p){a:ℂ}
    (ha:IsCenter d a p)(W:PrimitiveCopyMember (p:=p) hd a):
    let N:=actualNarrowCopy hd W.E p W.A W.B W.r
    (parabolicReturnParameters d p).Finite∧
      ∀c∈frontier N\parabolicReturnParameters d p,
        ∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
          W.A∈landingAngles d hd c y∧W.B∈landingAngles d hd c y∧
        ∃R:MarkedReturnData d p c,y∈criticalIter d c ''littleFill R.L∧
          (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
            ((criticalIter d c)^[j] ''littleFill R.L))∧
          littleFill R.L={w:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) w∈closure (narrowPuzzle hd c p W.A W.B)}∧
          (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c V a)∧
        ∃M:GlobalMarkedModel (y:=y) hd R W.A,M.a∈frontier (multibrotSet d):=by
  classical
  have hp0:0<p:=by omega
  obtain ⟨_,hN,hNc,hT⟩:=actual_primitive_copy_member_geometry hd hp ha W
  refine ⟨parabolicReturnParameters_finite hd hp0,?_⟩
  intro c hc
  have hcN:c∈actualNarrowCopy hd W.E p W.A W.B W.r:=hN.isClosed.closure_eq ▸ frontier_subset_closure hc.1
  have hcNe:c≠W.r:=fun he=>hc.2 (he.symm ▸ W.rootPar)
  obtain ⟨y,hy,hRep,hA,hB,R,hYR,hDis,hFill,hLink⟩:=
    actual_narrow_copy_nonroot_marked_linked_return hd hp ha W hT.isPreconnected c ⟨hcN,hcNe⟩
  obtain ⟨M⟩:=actual_DH_global_marked_model_exists hd hp0 hcN.1 R hYR hA W.angleA
  have hGraph:coefficientGraph (p:=p) hd W.A W.B c M.a:=⟨y,hRep,hA,R,hYR,hFill,M,rfl⟩
  obtain ⟨z,hz,hμ⟩:=W.rootPar
  have hRoot:∃n:ℕ,0<n∧∃z:ℂ,orbitPoint d W.r z n=z∧cycleMultiplier d W.r z n=1:=
    ⟨p,hp0,z,hz.2,hμ⟩
  have hLabel:=actual_primitive_ambient_boundary_graph_total hd hp W.E W.chart W.inM W.period W.repelling
    W.AB W.B1 W.landA W.landB W.angleA W.angleB W.minPeriod W.minGap W.gapEx W.rootA W.rootB
    W.wake W.wakeProfile hRoot hc.1 hcNe hc.2 hGraph
  exact ⟨y,hy,hRep,hA,hB,R,hYR,hDis,hFill,hLink,M,hLabel⟩

/-- One literal regular boundary return and its actual unique
dynamical coefficient. The normalized model is retained, not
reselected later in the atlas. -/
structure ActualRegularCopyLabelPacket {d p:ℕ}(hd:2≤d){a c:ℂ}
    (W:PrimitiveCopyMember (p:=p) hd a) where
  y:ℂ
  period:ExactPeriodicPoint d c y p
  rep:1<‖cycleMultiplier d c y p‖
  rayA:W.A∈landingAngles d hd c y
  rayB:W.B∈landingAngles d hd c y
  R:MarkedReturnData d p c
  valueMark:y∈criticalIter d c ''littleFill R.L
  phases:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L)
  survivor:littleFill R.L={w:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) w∈closure (narrowPuzzle hd c p W.A W.B)}
  linked:∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c V a
  model:GlobalMarkedModel (y:=y) hd R W.A
  boundary:model.a∈frontier (multibrotSet d)

theorem actual_regular_copy_label_packet {d p:ℕ}(hd:2≤d)(hp:2≤p){a c:ℂ}
    (ha:IsCenter d a p)(W:PrimitiveCopyMember (p:=p) hd a)
    (hc:c∈frontier (actualNarrowCopy hd W.E p W.A W.B W.r)\parabolicReturnParameters d p):
    Nonempty (ActualRegularCopyLabelPacket (c:=c) hd W):=by
  obtain ⟨_,h⟩:=actual_regular_primitive_copy_boundary_model hd hp ha W
  obtain ⟨y,hy,hRep,hA,hB,R,hYR,hDis,hFill,hLink,M,hM⟩:=h c hc
  exact ⟨⟨y,hy,hRep,hA,hB,R,hYR,hDis,hFill,hLink,M,hM⟩⟩

theorem actual_regular_copy_label_packet_unique {d p:ℕ}(hd:2≤d)(hp:0<p){a c:ℂ}
    (W:PrimitiveCopyMember (p:=p) hd a)
    (P Q:ActualRegularCopyLabelPacket (c:=c) hd W):P.model.a=Q.model.a:=by
  exact coefficientGraph_singleValued hd hp
    ⟨P.y,P.rep,P.rayA,P.R,P.valueMark,P.survivor,P.model,rfl⟩
    ⟨Q.y,Q.rep,Q.rayA,Q.R,Q.valueMark,Q.survivor,Q.model,rfl⟩
end GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
