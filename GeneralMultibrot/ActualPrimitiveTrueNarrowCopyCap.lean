/- Actual literal narrow-copy normalized parameter cap. The
full-period primitive portrait supplies the true central raw
returns and all phase disjointness. The SAME landing angle
identifies the coincident characteristic points in the raw
return and closed-graph proofs. Connectedness of the real
punctured copy then proves all-neighborhood same-center link
before the corrected measured-height consumer is invoked. -/
module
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
open GeneralMultibrot.ActualCFreeGapPullback (gapSector)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualWakeHyperbolicSupport (hyperbolic_not_parabolicReturn)
namespace GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
set_option maxHeartbeats 5000000

/-- Every actual nonroot primitive copy point has the same-center
link on its literal characteristic raw return; no separately
chosen local center. -/
theorem actual_narrow_copy_nonroot_same_center_returns {d p:ℕ}(hd:2≤d)(hp:2≤p){a:ℂ}
    (ha:IsCenter d a p)(W:PrimitiveCopyMember (p:=p) hd a)
    (hT:IsPreconnected (actualNarrowCopy hd W.E p W.A W.B W.r\{W.r})):
    ∀c∈actualNarrowCopy hd W.E p W.A W.B W.r\{W.r},
      ∃R:MarkedReturnData d p c,
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))∧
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
  exact ⟨R z',hDis z',hLink z'⟩

/-- The given attaching root is an actual frontier point of the
literal narrow copy: its physical exterior parameter ray lands
there; multiplier one gives membership in M and hence in N. -/
theorem actual_narrow_copy_root_frontier {d p:ℕ}(hd:2≤d){a:ℂ}
    (W:PrimitiveCopyMember (p:=p) hd a):
    W.r∈frontier (actualNarrowCopy hd W.E p W.A W.B W.r):=by
  let N:=actualNarrowCopy hd W.E p W.A W.B W.r
  have hrM:W.r∈multibrotSet d:=by
    obtain ⟨z,hz,hMul⟩:=W.rootPar
    exact neutral_mem_multibrotSet hd ⟨p,z,hz,by rw[hMul,norm_one]⟩
  have hrN:W.r∈N:=⟨hrM,Or.inl rfl⟩
  have hOut:W.r∈closure Nᶜ:=mem_closure_of_tendsto W.rootA.2.2
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      intro hz
      exact rayPt_not_mem hd W.E W.rootA.1 ht hz.1)
  rw[frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hrN,hOut⟩

/-- The true whole narrow copy cap is now a consequence of the
corrected measured-height lower bound plus the actual compact
copy facts and its punctured connectedness. The defining center
a is included in the SAME actual narrow copy, not inferred
from low-degree parameter root counting. -/
theorem actual_true_narrow_copy_cap_from_joint_height {d:ℕ}(hd:2≤d):
    ∃L>0,∀{n:ℕ}(hp:2≤n+1){a σ:ℂ}(ha:IsCenter d a (n+1))
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd a)
      (hN:IsCompact (actualNarrowCopy hd W.E (n+1) W.A W.B W.r))
      (hNc:IsPreconnected (actualNarrowCopy hd W.E (n+1) W.A W.B W.r))
      (hT:IsPreconnected (actualNarrowCopy hd W.E (n+1) W.A W.B W.r\{W.r})),
      ∀c∈actualNarrowCopy hd W.E (n+1) W.A W.B W.r,‖(normalizedCriticalPolynomial d n σ).eval c‖<L:=by
  obtain ⟨L,hL,hCap⟩:=actual_whole_actual_copy_normalized_cap hd
  refine ⟨L,hL,?_⟩
  intro n hp a σ ha hσ W hN hNc hT
  have hRoot:=actual_narrow_copy_root_frontier hd W
  have hNon:(actualNarrowCopy hd W.E (n+1) W.A W.B W.r).Nontrivial:=by
    have hne:a≠W.r:=by
      intro he
      exact hyperbolic_not_parabolicReturn hd (ha.hasAttractingCycle hd)
        (show a∈parabolicReturnParameters d (n+1) from he.symm ▸ W.rootPar)
    exact ⟨a,W.member,W.r,by exact hN.isClosed.closure_eq ▸ frontier_subset_closure hRoot,hne⟩
  exact hCap hp hσ W hN hNc hNon hRoot (fun c hc=>hc.1)
    (actual_narrow_copy_nonroot_same_center_returns hd hp ha W hT)

/-- The actual prescribed-period center in the given primitive copy
belongs to the hyperbolic component attached at its actual marked root.
Compactness and BOTH connectedness statements follow, with no
postulated punctured connectedness. -/
theorem actual_primitive_copy_member_geometry {d p:ℕ}(hd:2≤d)(hp:2≤p){a:ℂ}
    (ha:IsCenter d a p)(W:PrimitiveCopyMember (p:=p) hd a):
    let N:=actualNarrowCopy hd W.E p W.A W.B W.r
    W.r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
      IsCompact N∧IsConnected N∧IsConnected (N\{W.r}):=by
  have hp0:0<p:=by omega
  have hNo:a∉parabolicReturnParameters d p:=hyperbolic_not_parabolicReturn hd (ha.hasAttractingCycle hd)
  have haNe:a≠W.r:=by
    intro he
    exact hNo (he.symm ▸ W.rootPar)
  have haW:a∈Wake W.E W.A W.B W.r (parameterStrip W.E (1,(W.A+W.B)/2)):=
    (W.member.2.resolve_left haNe).1
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,_,hEx,_⟩:=
    GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn.actual_wake_primitive_characteristic_full hd W.E W.chart W.inM W.period W.repelling
      W.AB W.B1 W.landA W.landB W.angleA W.angleB W.minPeriod W.minGap W.gapEx
      W.rootA W.rootB W.wake W.wakeProfile ha.mem_multibrotSet haW
  have hMin:∀j:ℕ,∀u v, u∈landingAngles d hd a (orbitPoint d a y j)→
      v∈landingAngles d hd a (orbitPoint d a y j)→u<v→v<u+1→W.B-W.A≤v-u:=by
    intro j u v hu hv huv hv1
    exact W.minGap j u v ((hSame j).symm ▸ hu) ((hSame j).symm ▸ hv) huv hv1
  have hy0:y≠0:=by
    intro he
    subst y
    have hZero:cycleMultiplier d a 0 p=0:=(cycleMultiplier_eq_zero_iff hd a 0 p).2 ⟨0,hp0,by simp⟩
    rw[hZero,norm_zero] at hyRep
    linarith
  have hMin₀:∀u v,u∈landingAngles d hd a y→v∈landingAngles d hd a y→
      u<v→v<u+1→W.B-W.A≤v-u:=by
    intro u v hu hv huv hv1
    exact hMin 0 u v (by simpa using hu) (by simpa using hv) huv hv1
  have hShort:W.B-W.A<1/2:=(shortest_actual_gap_lt_inv_degree hd ha.mem_multibrotSet hy0
      W.AB W.B1 hyA hyB hMin₀).trans_le (by
        have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
        exact one_div_le_one_div_of_le (by norm_num) hdR)
  obtain ⟨b,hb,hrb,_,hbMem,_⟩:=actual_primitive_portrait_parameter_center hd hp W.E W.chart
    ha.mem_multibrotSet hy hNo W.AB hShort hyA W.angleA W.minPeriod W.rootPar
    W.rootA W.rootB haW W.wakeProfile
  have hab:a=b:=actual_primitive_narrow_copy_center_unique hd hp W.E W.chart
    W.inM W.period W.repelling W.AB W.B1 W.landA W.landB W.angleA W.angleB W.minPeriod
    W.minGap W.gapEx W.rootA W.rootB W.rootPar W.wake W.wakeProfile hb hrb ha W.member
  have hr:W.r∈closure (connectedComponentIn (hyperbolicLocus d) a):=hab.symm ▸ hrb
  obtain ⟨z,hz,hμ⟩:=W.rootPar
  have hRoot:∃n:ℕ,0<n∧∃z:ℂ,orbitPoint d W.r z n=z∧cycleMultiplier d W.r z n=1:=
    ⟨p,hp0,z,hz.2,hμ⟩
  have hConn:=actual_primitive_narrow_copy_connected hd W.E W.chart
    W.inM W.period W.repelling W.AB W.B1 W.landA W.landB W.angleA W.angleB W.minPeriod
    W.minGap W.gapEx W.rootA W.rootB W.wake W.wakeProfile hRoot
  have hPunct:=actual_primitive_narrow_copy_punctured_connected hd W.E W.chart
    ha.mem_multibrotSet hy hyRep W.AB W.B1 hyA hyB W.angleA W.angleB W.minPeriod
    hMin hEx W.rootA W.rootB haW W.wakeProfile hp ha ⟨W.member,haNe⟩ hr W.rootPar
  exact ⟨hr,hConn.1,hConn.2,hPunct⟩

/-- Fully intrinsic uniform normalized cap for a literal actual
primitive copy with its prescribed center. -/
theorem actual_true_primitive_copy_cap {d:ℕ}(hd:2≤d):
    ∃L>0,∀{n:ℕ}(hp:2≤n+1){a σ:ℂ}(ha:IsCenter d a (n+1))
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd a),
      ∀c∈actualNarrowCopy hd W.E (n+1) W.A W.B W.r,
        ‖(normalizedCriticalPolynomial d n σ).eval c‖<L:=by
  obtain ⟨L,hL,hCap⟩:=actual_true_narrow_copy_cap_from_joint_height hd
  refine ⟨L,hL,?_⟩
  intro n hp a σ ha hσ W
  obtain ⟨_,hN,hNc,hT⟩:=actual_primitive_copy_member_geometry hd hp ha W
  exact hCap hp ha hσ W hN hNc.isPreconnected hT.isPreconnected

end GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
