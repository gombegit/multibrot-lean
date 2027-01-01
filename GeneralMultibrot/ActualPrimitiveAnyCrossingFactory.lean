/- Actual all-crossings source factory, INCLUDING peripheral raw arcs.
Same literal positive contour and physical compact representative. The compact center representative
comes from the true coherent center marking and actual radialized
end collars. The original canonical path is constructed by the same
physical trim, and both tails are in the preselected true low plan.
All radius choices certify only this finite compact crossing. -/
module
public import GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
public import GeneralMultibrot.ActualPrimitiveMappedRawBlock
public import GeneralMultibrot.ActualPrimitiveJointRetainedRegistry
public import GeneralMultibrot.ActualPrimitiveSemiClosedCollar
public import GeneralMultibrot.ActualPrimitiveRawTrivialEquivalence
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRegisterRawProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveArbitraryRawFactory GeneralMultibrot.ActualPrimitiveArbitraryRawShells
open GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment (gapThin)
open GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
open GeneralMultibrot.ActualPrimitiveMappedRawBlock (actual_mapped_raw_block)
open GeneralMultibrot.ActualPrimitiveRawRekeyAs GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveRawRekey
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion middleAt)
open GeneralMultibrot.ActualPrimitivePhysicalRawData
open GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRawTrivialEquivalence
namespace GeneralMultibrot.ActualPrimitiveAnyRawCell
set_option maxHeartbeats 6500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)(D:MetricLevel M V κ t C)
variable (γ:C(I₀,ℂ))(g:ℝ→ℂ)(U:Set ℂ)
structure AnyRawCell where
  proper:Proper (⋃i,disk C.E i) γ
  R:ℝ
  R_pos:0<R
  R_lt:R<1
  coreSmall:core G L (0+t)⊆D.O ''ball 0 R
  i:Fin (P.P t).n
  j:Fin (P.P t).n
  raw:RawData D.O R D.T C.E D.B (localMark M t C.E C.core_eq) D.sub i j (D.A i) (D.A j) (D.r i) (D.r j)
  start:γ 0∈disk C.E i
  finish:γ 1∈disk C.E j
  chosenClass:PHom (markPath D.O C.E (localMark M t C.E C.core_eq) raw.chosen.path) (actualGap C.E γ proper)
  leftApproach:∀W:Set ℂ,IsOpen W→(Q.P t).E (M.e t i)⊆W→∃δ>0,∀z:J,(z:ℝ)<δ→(raw.canonical.path z:ℂ)∈W
  rightApproach:∀W:Set ℂ,IsOpen W→(Q.P t).E (M.e t j)⊆W→∃δ>0,∀z:J,1-δ<(z:ℝ)→(raw.canonical.path z:ℂ)∈W
  lowLeft:∀z:J,(z:ℝ)≤1/3→(raw.canonical.path z:ℂ)∈C.atlas.P (some (M.e t i)) '' S (C.atlas.lowPlan.low.k (some (M.e t i)))
  lowRight:∀z:J,2/3≤(z:ℝ)→(raw.canonical.path z:ℂ)∈C.atlas.P (some (M.e t j)) '' S (C.atlas.lowPlan.low.k (some (M.e t j)))
  middle:∀z:I₀,(raw.canonical.path (middleAt z):ℂ)=raw.raw z
  time:TimeCell raw.raw g U

variable (q:AnyRawCell M V κ t C D γ g U)
def toRawCell (h:¬PTriv q.raw.path):RawCell M V κ t C D γ g U:=
  ⟨q.proper,q.R,q.R_pos,q.R_lt,q.coreSmall,q.i,q.j,q.raw,q.start,q.finish,q.chosenClass,h,
    q.leftApproach,q.rightApproach,q.lowLeft,q.lowRight,q.middle,q.time⟩
end GeneralMultibrot.ActualPrimitiveAnyRawCell
open GeneralMultibrot.ActualPrimitiveAnyRawCell
namespace GeneralMultibrot.ActualPrimitiveAnyCrossingFactory
set_option maxHeartbeats 6500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (W:Fin (Q.P t).n→Set ℂ)(D:TrimFrame W (Q.P t).E ((G^[t])⁻¹'V))
variable (O:ℂ≃ₜℂ)(hO:(G^[t])⁻¹'V=O ''ball 0 1)
variable (B:Fin (P.P t).n→ℝ)(hB:∀i,1<B i)(hSep:Pairwise (Disjoint on broad C.E B))
variable (r:Fin (P.P t).n→ℝ)(hr:∀i,1<r i)
variable (hS:∀i,D.F.A (M.e t i) ''sphere 0 (r i)⊆D.F.thin)
variable (hMap:∀i,∀z:D.F.thin,‖(D.F.A (M.e t i)).symm (z:ℂ)‖<r i→
  (markRaw O C.E (localMark M t C.E C.core_eq) (trueThinIncl (Q:=Q) V t W D O hO) z:ℂ)∈broad C.E B i)
variable (hDisk:∀i,disk C.E i=(P.P t).E i)
variable (hW:∀i,TauCeti.IsJordanDomain (W i))
variable (hWlow:∀i,closure (W i)⊆C.atlas.lowPlan.V i)
variable (hBuf:∀i:Fin (Q.P t).n,MapsTo (M.k (0+t)) (closure (W i)\(Q.P t).E i)
  (C.E ((M.e t).symm i) ''ball 0 (B ((M.e t).symm i))))
variable (i j:Fin (Q.P t).n)(γ:C(I₀,ℂ))
variable (h0:γ 0∈frontier (W i))(h1:γ 1∈frontier (W j))
variable (hRange:range γ⊆((G^[t])⁻¹'V))
variable (hMid:∀u:I₀,u≠0→u≠1→∀k,γ u∉closure (W k))(hI:Injective γ)
variable (hProper:Proper D.F.thinᶜ γ)
variable (g:ℝ→ℂ)(Utop:Set ℂ)(Tg:TimeCell γ g Utop)
include hr hDisk hW hWlow hBuf h0 h1 hRange hMid hI hProper in
theorem actual_any_crossing:
    ∃a:C(I₀,ℂ),∃q:AnyRawCell M V κ t C (metricOfShell M V κ t C W D O hO B hB hSep r hS hMap) a g Utop,
      q.raw.raw=γ∧q.time.l=Tg.l∧q.time.r=Tg.r∧q.i=(M.e t).symm i∧q.j=(M.e t).symm j∧
      Injective a∧(PTriv (gapThin D γ hProper)↔Trivial (⋃v,disk C.E v) a)∧
      (PTriv q.raw.path↔PTriv (gapThin D γ hProper))∧
      (∀u:I₀,a (clos (middleAt u))=M.k (0+t) (γ u))∧
      (∀u:I₀,(u:ℝ)≤1/3→a u∈broad C.E B ((M.e t).symm i))∧
      (∀u:I₀,2/3≤(u:ℝ)→a u∈broad C.E B ((M.e t).symm j))∧
      (∀z:J,(z:ℝ)≤1/3→(q.raw.canonical.path z:ℂ)∈closure (W i)\(Q.P t).E i)∧
      (∀z:J,2/3≤(z:ℝ)→(q.raw.canonical.path z:ℂ)∈closure (W j)\(Q.P t).E j):=by
  let DL:=metricOfShell M V κ t C W D O hO B hB hSep r hS hMap
  let idx:Fin (Q.P t).n≃Fin (P.P t).n:=(M.e t).symm
  let Mk:=localMarkUnion M V κ t C
  let k:=M.k (0+t)
  have hMk:∀z:↥((coreUnion (Q.P t).E)ᶜ),(Mk z:ℂ)=k z:=actual_local_mark_union_value M V κ t C
  have hEnd:∀u,EndTo ((Q.P t).E u) (disk C.E (idx u)) k:=by
    intro u
    change EndTo ((Q.P t).E u) (disk C.E ((M.e t).symm u)) (M.k (0+t))
    rw [hDisk,show M.k (0+t)=M.k t from congrArg M.k (Nat.zero_add t)]
    exact M.endB t u
  have hBroad:∀u,MapsTo k (closure (W u)\(Q.P t).E u) (broad C.E B (idx u)):=
    fun u z hz=>image_mono ball_subset_closedBall (hBuf u hz)
  have hCols(u:Fin (Q.P t).n):Nonempty (Collar (W u) ((Q.P t).E u)):=
    actual_semiclosed_collar (hW u) ((Q.P t).compact u) ((Q.P t).connected u) ((Q.P t).full u) ((Q.P t).nontriv u) (D.C.D u).sub
  let Col:∀u,Collar (W u) ((Q.P t).E u):=fun u=>(hCols u).some
  obtain ⟨Blk⟩:=actual_mapped_raw_block W (Q.P t).E Col (fun u=>(hW u).isOpen) D.C.separated
    (fun u=>(D.C.D u).sub) D.hW γ h0 h1 hRange hMid hI C.E B hB hSep Mk k hMk idx hEnd hBroad
  obtain ⟨R,hR,hR1,hWO,hGO⟩:=actual_common_finite_raw_radius D O hO (fun _ :Fin 1=>γ) (fun _=>hRange) (by omega)
  have hSh0:‖(DL.A (idx i)).symm (γ 0)‖<DL.r (idx i):=by
    change ‖(D.F.A (M.e t (idx i))).symm (γ 0)‖<r (idx i)
    rw [show M.e t (idx i)=i from (M.e t).apply_symm_apply i,actual_boundary_norm D i h0]
    exact hr _
  have hSh1:‖(DL.A (idx j)).symm (γ 1)‖<DL.r (idx j):=by
    change ‖(D.F.A (M.e t (idx j))).symm (γ 1)‖<r (idx j)
    rw [show M.e t (idx j)=j from (M.e t).apply_symm_apply j,actual_boundary_norm D j h1]
    exact hr _
  obtain ⟨u,hUraw,hUPath,hChosen,hCL,hCR,hAL,hAR,hMiddle⟩:=actual_arbitrary_raw_data D O hO C.E B Mk k idx hMk hEnd hBroad
    γ Blk.seed (fun z=>hRange (mem_range_self z)) h0 h1 hProper R hR1 (hGO 0) hWO DL.A DL.r hSh0 hSh1
  let he:coreUnion (Q.P t).E=core G L (0+t):=(actual_core_union_eq (Q:=Q) t).symm
  let heT:DL.T=rekeyTrim O he (trimMap D O hO):=actual_literal_rekey_trim M V κ t C W D O hO B hB hSep r hS hMap
  let heM:localMark M t C.E C.core_eq=rekeyMark he C.E Mk:=actual_literal_rekey_mark M V κ t C
  let q:=rekeyRawAs O he (trimMap D O hO) C.E B Mk (thinIncl D O hO) u DL.T (localMark M t C.E C.core_eq) DL.sub heT heM
  have hqRaw:q.raw=γ:=(actual_rekeyAs_raw O he (trimMap D O hO) C.E B Mk (thinIncl D O hO) u DL.T _ DL.sub heT heM).trans hUraw
  have hqPath:q.path=gapThin D γ hProper:=(actual_rekeyAs_path O he (trimMap D O hO) C.E B Mk (thinIncl D O hO) u DL.T _ DL.sub heT heM).trans hUPath
  have hqMark:markPath O C.E (localMark M t C.E C.core_eq) q.chosen.path=Blk.seed.path:=
    (actual_rekeyAs_chosen_mark O he (trimMap D O hO) C.E B Mk (thinIncl D O hO) u DL.T _ DL.sub heT heM).trans hChosen
  have hqVal(z:J):(q.canonical.path z:ℂ)=u.canonical.path z:=
    actual_rekeyAs_canonical_value O he (trimMap D O hO) C.E B Mk (thinIncl D O hO) u DL.T _ DL.sub heT heM z
  have hCore:core G L (0+t)⊆O ''ball 0 R:=by
    intro z hz
    have hz':z∈coreUnion (Q.P t).E:=he.symm.subset hz
    obtain ⟨v,hv⟩:=mem_iUnion.1 hz'
    exact ⟨O.symm z,mem_ball_zero_iff.2 (hWO v z (subset_closure ((D.C.D v).sub hv))),O.apply_symm_apply z⟩
  have hCh:PHom (markPath O C.E (localMark M t C.E C.core_eq) q.chosen.path) (actualGap C.E Blk.compact Blk.proper):=by
    rw [hqMark];exact Blk.open_class
  have hLeft:∀S:Set ℂ,IsOpen S→(Q.P t).E (M.e t (idx i))⊆S→∃δ>0,∀z:J,(z:ℝ)<δ→(q.canonical.path z:ℂ)∈S:=by
    intro S hS hSub
    rw [show M.e t (idx i)=i from (M.e t).apply_symm_apply i] at hSub
    obtain ⟨δ,hδ,hD⟩:=hAL S hS hSub
    exact ⟨δ,hδ,fun z hz=>(hqVal z).symm ▸ hD z hz⟩
  have hRight:∀S:Set ℂ,IsOpen S→(Q.P t).E (M.e t (idx j))⊆S→∃δ>0,∀z:J,1-δ<(z:ℝ)→(q.canonical.path z:ℂ)∈S:=by
    intro S hS hSub
    rw [show M.e t (idx j)=j from (M.e t).apply_symm_apply j] at hSub
    obtain ⟨δ,hδ,hD⟩:=hAR S hS hSub
    exact ⟨δ,hδ,fun z hz=>(hqVal z).symm ▸ hD z hz⟩
  have hLowL:∀z:J,(z:ℝ)≤1/3→(q.canonical.path z:ℂ)∈C.atlas.P (some (M.e t (idx i))) '' S (C.atlas.lowPlan.low.k (some (M.e t (idx i)))):=by
    intro z hz
    rw [show M.e t (idx i)=i from (M.e t).apply_symm_apply i]
    have hcl:(q.canonical.path z:ℂ)∈closure (W i):=by rw [hqVal];exact (hCL z hz).1
    exact C.atlas.lowPlan.inside i ⟨hWlow i hcl,DL.Yeq.subset (q.canonical.path z).property⟩
  have hLowR:∀z:J,2/3≤(z:ℝ)→(q.canonical.path z:ℂ)∈C.atlas.P (some (M.e t (idx j))) '' S (C.atlas.lowPlan.low.k (some (M.e t (idx j)))):=by
    intro z hz
    rw [show M.e t (idx j)=j from (M.e t).apply_symm_apply j]
    have hcl:(q.canonical.path z:ℂ)∈closure (W j):=by rw [hqVal];exact (hCR z hz).1
    exact C.atlas.lowPlan.inside j ⟨hWlow j hcl,DL.Yeq.subset (q.canonical.path z).property⟩
  have hMid':∀z:I₀,(q.canonical.path (middleAt z):ℂ)=q.raw z:=by intro z;rw [hqVal,hMiddle,hqRaw]
  let Tq:TimeCell q.raw g Utop:=⟨Tg.l,Tg.r,Tg.positive,Tg.ordered,Tg.below,by intro z;rw[hqRaw];exact Tg.raw_eq z,
    by rw [hqRaw];exact Tg.raw_range⟩
  have hPC:=actual_attachment_pair O R C.E B (localMark M t C.E C.core_eq) DL.sub hB hSep (idx i) (idx j)
    (DL.A (idx i)) (DL.A (idx j)) (DL.r (idx i)) (DL.r (idx j)) (DL.shell _) (DL.shell _) (DL.buffer _) (DL.buffer _)
    q.raw q.exactPath q.start q.finish q.canonical q.chosen (phom_refl q.proper)
  have hTriv: PTriv q.path↔Trivial (⋃v,disk C.E v) Blk.compact:=
    actual_raw_trivial_iff_compact C.E O R hR hR1 hCore DL.T B (localMark M t C.E C.core_eq) DL.sub hB hSep
      q Blk.compact Blk.proper (phom_trans hPC hCh)
  have hTriv':PTriv (gapThin D γ hProper)↔Trivial (⋃v,disk C.E v) Blk.compact:=by
    rw[←hqPath];exact hTriv
  exact ⟨Blk.compact,⟨Blk.proper,R,hR,hR1,hCore,idx i,idx j,q,Blk.start,Blk.finish,hCh,hLeft,hRight,hLowL,hLowR,hMid',Tq⟩,
    hqRaw,rfl,rfl,rfl,rfl,Blk.injective,hTriv',by change PTriv q.path ↔ PTriv (gapThin D γ hProper); exact ⟨fun h=>hqPath ▸ h,fun h=>hqPath.symm ▸ h⟩,Blk.raw_eq,Blk.left_stub,Blk.right_stub,
    fun z hz=>by rw [hqVal];exact hCL z hz,fun z hz=>by rw [hqVal];exact hCR z hz⟩
end GeneralMultibrot.ActualPrimitiveAnyCrossingFactory
#print axioms GeneralMultibrot.ActualPrimitiveAnyCrossingFactory.actual_any_crossing
