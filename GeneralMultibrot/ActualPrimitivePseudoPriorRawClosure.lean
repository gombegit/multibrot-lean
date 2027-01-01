/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPriorPlaneGeometry
public import GeneralMultibrot.ActualPrimitivePseudoPriorWholeClass
public import GeneralMultibrot.ActualPrimitivePseudoPriorCoarseSameWalk
public import GeneralMultibrot.ActualPrimitivePlaneAlignmentFull
public import GeneralMultibrot.ActualPrimitiveRawMeasuredPlaneFull
public import GeneralMultibrot.ActualPrimitivePseudoRawFlowExact
public import GeneralMultibrot.ActualPrimitiveCenterPhaseParts
public import GeneralMultibrot.ActualPrimitiveNewCoreDifference
public import GeneralMultibrot.ActualPrimitivePseudoPriorBaseBands
public import GeneralMultibrot.ActualPrimitivePseudoPriorCompletedFill
public import GeneralMultibrot.ActualPrimitiveMeasuredBaseCompression
public import GeneralMultibrot.ActualPrimitivePseudoPriorFiniteTransfer
public import GeneralMultibrot.ActualPrimitiveNestedPhysicalConc
public import GeneralMultibrot.ActualPrimitiveCompletedBlockFill
public import GeneralMultibrot.ActualPrimitivePrunedLiteralSlice
public import GeneralMultibrot.ActualPrimitiveFiniteGenerationFromContours
public import GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
public import GeneralMultibrot.ActualPrimitiveOldLevelRetention
public import GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings
public import GeneralMultibrot.ActualPrimitiveLiteralBaseOrientation
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramRows
public import GeneralMultibrot.ActualPrimitiveCertifiedCoarseCrossing
public import GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
public import GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
public import GeneralMultibrot.ActualPrimitivePseudoInverseJordan
public import GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.ActualPlanarLevelArch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
open GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff GeneralMultibrot.ActualPrimitivePseudoRefinement
open GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitivePseudoInverseJordan
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
open GeneralMultibrot.ActualPrimitivePartTowerOldLabels GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitivePseudoPriorCrossingLevel GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily GeneralMultibrot.ActualPrimitiveOlderBlockIndices
open GeneralMultibrot.ActualPrimitiveCertifiedCoarseCrossing GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitiveNormalizedLeaf
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveLiteralBaseOrientation GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
open GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings
open GeneralMultibrot.ActualPrimitiveFiniteGenerationFromContours GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitivePseudoPriorFiniteTransfer
open GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
open GeneralMultibrot.ActualPrimitiveNestedPhysicalConc GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
open GeneralMultibrot.ActualPrimitiveCompletedBlockFill GeneralMultibrot.ActualPrimitivePhysicalConcDetour
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry (newCore fineCore)
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitivePseudoPriorBaseBands GeneralMultibrot.ActualPrimitivePseudoPriorCompletedFill
open GeneralMultibrot.ActualPrimitivePseudoPriorNestedConc GeneralMultibrot.ActualPrimitiveMeasuredBaseCompression
open GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
open GeneralMultibrot.ActualPrimitivePseudoPriorWholeClass GeneralMultibrot.ActualPrimitivePseudoPriorCoarseSameWalk
open GeneralMultibrot.ActualPrimitiveCenterPhaseParts GeneralMultibrot.ActualPrimitiveNewCoreDifference
open GeneralMultibrot.ActualPrimitivePlaneAlignmentFull GeneralMultibrot.ActualPrimitiveRawMeasuredPlaneFull
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitivePseudoRawFlowExact
open GeneralMultibrot.PrimitiveWalkRetentionFull GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.PrimitiveActualOneStepSheets (actual_criticalIter_proper)
open GeneralMultibrot.ActualPrimitivePseudoPriorPlaneGeometry GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks (baseArc baseArc_spec)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorRawClosure
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
variable {d p τ:ℕ}[NeZero p]{a c:ℂ}{φ:ℂ≃ₜℂ}
local notation "F" => criticalIter d a
local notation "G" => criticalIter d c∘φ
local notation "N" => τ*p
variable (hd:2≤d){U:Set ℂ}{K:Fin p→Set ℂ}(C:PhysicalHoles U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (ψ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{arcs:Fin m→Arc P h}(D:MeasuredCanonicalFamily H arcs)
variable {κ Λ w Wout Cerr:ℝ}(B:Arcs p κ w Wout Cerr)(b:B.Arc→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
local notation "Kc"=>GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a
local notation "Kt"=>⋃i,K i
variable (Pc:PartTower (criticalIter d a) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a))(Qc:PartTower (criticalIter d c ∘ φ) (⋃ i:Fin p,K i))
variable (MH:MarkedParts (criticalIter d a) (criticalIter d c ∘ φ) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a) (⋃ i:Fin p,K i) Pc Qc)
variable (Q:PreparedWithPrior (τ:=τ) (Λ:=Λ) (c:=c) (φ:=φ) hd C H hExt hUE Ex D B b hneq Pc Qc MH)
variable {hd C H hExt hUE Ex D B b hneq Pc Qc MH}
local notation "Prep"=>Q.prep
local notation "Prior"=>Q.prior
local notation "It"=>Fin (N+1)
local notation "Utop"=>G^[N]⁻¹'U
local notation "Leaf"=>Q.prep.W.data.Leaf
local notation "Wm"=>Q.prep.W
local notation "g"=>Q.prep.W.data.g
local notation "KT"=>fun i:Fin Q.prep.q₀=>closure (Q.prep.e i).val
local notation "Old"=>oldSet Q
variable {D₀:ℕ}(hDeg:d^τ≤D₀)
local notation "Bbase"=>PseudoPrepared.base hd C H D B b hneq Q.prep hDeg
variable (Ret:Set Q.prep.W.data.Leaf)(CL:Levels Q)
variable (v:∀l:Q.prep.W.data.Leaf,l∈Ret→Fin Q.prep.q₀)(hV:∀l hl,v l hl∈Q.prep.e ⁻¹' range ((Q.prep.M.actualTower hd).prim (τ*p)))
variable (hEnd:∀l hl,(Q.prep.W.cert l).W.tgt (lastIdx (Q.prep.W.cert l))=some (v l hl))
variable (hPre:(criticalIter d c ∘ φ)⁻¹'U⊆U)
local notation "BL"=>blockLen Q Ret v
local notation "AC"=>allActualCrossings Q Ret CL v hV hEnd hPre
local notation "E0"=>(CL.level 0 (Nat.zero_le _)).E
local notation "B0"=>(CL.crossing 0 (Nat.zero_le _)).B
local notation "At"=>baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE
variable (ca:IsCenter d a p)(GC:MarkedCoordinates d p a)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint
    (closure (GeneralMultibrot.CenterPrimitiveHull.U d a i)) (closure (GeneralMultibrot.CenterPrimitiveHull.U d a j)))
variable (row:B.Arc→Fin m)(forward:B.Arc→Bool)
variable (hRep:∀α,b α=if forward α then arcs (row α) else (arcs (row α)).rev H.pos)
variable (hRev:∀α,row (B.rev α)=row α∧forward (B.rev α)= !(forward α))
variable (hPos:∀α,0<D.X (row α))
variable (hDist:∀i j,i≠j→¬(arcs i).Rel H.pos (arcs j))
variable (hComp:∀c:Arc P h,c.e≠none→c.f≠none→2<c.wid→∃α,c.Eqv (b α)∧B.X α=c.wid-2)
variable (hL:∀α,(b α).e=some (phase (B.asrc α)))(hR:∀α,(b α).f=some (phase (B.atgt α)))
local notation "Marks"=>OrientedMarks MH U At E0 (fun α=>relabelArc (Equiv.optionCongr Q.prior.base) (b α))
    B.X B.rev (fun α=>Q.prior.base.symm (phase (B.asrc α))) (fun α=>Q.prior.base.symm (phase (B.atgt α)))
local notation "arc"=>baseArc Q row forward hRep hRev hDist hComp
variable (hp:2≤p)(hRet:Ret.Nonempty)(hΛ:1≤Λ)
include CL v hV hEnd hPre hDis hRep hRev hDist hComp hPos hL hR hp hRet hΛ in
/-- Exact source candidate for all corrected retained measurements on
the SAME prepared Base. Only source-center Kahn classes are used for
topological packing; every test area/velocity and QR projection is
the actual corrected physical one. No global MRMT or scalar bound. -/
theorem actual_prepared_raw_measured_segments:
    ∃G₀:RetainedPlaneGeometry (d:=d) (c:=a) (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).toArcs N Ret,
      Nonempty (RawMeasuredSegments Bbase
        (actual_plane_segment_alignment hd ca GC hDis hp (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).toArcs N Ret G₀ hRet) Ret):=by
  obtain ⟨OM,G₀,hMark,hArc,hLen,hSeg⟩:=actual_prepared_plane_geometry Q Ret CL v hV hEnd hPre
    ca GC hDis row forward hRep hRev hPos hDist hComp hL hR
  have hRaw:RawFamily MH U κ Utop N Ret G₀.len G₀.seg g:=by
    rw[hLen,hSeg]
    exact preparedRawFamily Q Ret CL v hV hEnd hPre
  have hForward:∀l∈Ret,forward (G₀.arc l)=true:=by
    intro l hl
    rw[hArc]
    exact (baseArc_spec Q row forward hRep hRev hDist hComp l).2.1
  have hSame:∀t≤N,∀l∈Ret,∀l'∈Ret,(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk l'=(PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).walk l→
      G₀.len t l'=G₀.len t l∧∀k<G₀.len t l,Hom (preDiskUnion d p a t) (G₀.seg t l' k) (G₀.seg t l k):=by
    intro t ht l hl l' hl' hw
    have hS:=actual_same_walk_retained Q hDeg Ret CL v hV hEnd hPre l' hl' t ht l hl hw
    rw[hLen,hSeg]
    refine ⟨hS.1,fun k hk=>?_⟩
    rw[←actual_center_levels_eq Q CL ca GC t ht]
    exact hS.2 k (hk.trans_eq hS.1.symm)
  have hGeo:BaseGeometry MH U (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).X G₀.mark:=by
    rw[hMark]
    exact OM.geom
  refine ⟨G₀,?_⟩
  exact actual_raw_measured_plane_full hd ca GC hDis hp Bbase Ret G₀ hRet MH U rfl
    (actual_criticalIter_proper hd a) (actual_pseudo_proper_for_parts hd c φ).continuous
    hGeo forward (fun α=>(hRev α).2) hForward hSame g Utop hRaw
    (physicalCoord Prep hDeg) (actual_coordinate_meas Prep hDeg) (actual_base_measure_le Prep hDeg hΛ)
    Q.prep.W.data.smooth (actual_base_leaf_position Prep hDeg) (actual_base_leaf_velocity Prep hDeg)
include CL hPre ca GC hDis hRep hRev hDist hComp hPos hL hR hp hRet hΛ in
/-- The terminal datum cannot be presumed fixed across walks; extract
it from the actual retained-end condition. The center and physical
level charts are all fixed before R is supplied. -/
theorem actual_nonempty_retained_alignment {C' r:ℕ}{c₀ am:ℝ}
    (hR₀:Retained Bbase C' r c₀ am Ret):
    ∃A:SegmentAlign (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).toArcs (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).Leaf N,Nonempty (RawMeasuredSegments Bbase A Ret):=by
  choose v₀ hv he using fun (l:Leaf)(hl:l∈Ret)=>actual_retained_terminal Q hDeg Ret hR₀ l hl
  obtain ⟨L,hL₀⟩:=actual_prepared_raw_measured_segments Q hDeg Ret CL v₀ hv he hPre
    ca GC hDis row forward hRep hRev hPos hDist hComp hL hR hp hRet hΛ
  exact ⟨actual_plane_segment_alignment hd ca GC hDis hp (PseudoPrepared.base hd C H D B b hneq Q.prep hDeg).toArcs N Ret L hRet,hL₀⟩
end GeneralMultibrot.ActualPrimitivePseudoPriorRawClosure
