/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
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
open GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks (baseArc baseArc_spec)
open GeneralMultibrot.ActualPrimitiveAllRawBlocks (older)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorPlaneGeometry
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
local notation "Bbase"=>Q.prep.base hDeg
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
variable (R:OrientedMarks MH U (baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE)
    (CL.level 0 (Nat.zero_le _)).E (fun α=>relabelArc (Equiv.optionCongr Q.prior.base) (b α))
    B.X B.rev (fun α=>Q.prior.base.symm (phase (B.asrc α))) (fun α=>Q.prior.base.symm (phase (B.atgt α))))
include ca GC in
theorem actual_center_levels_eq(t:ℕ)(ht:t≤N):
    fineCore (CL.level t ht).E=preDiskUnion d p a t:=by
  have he:ActualPrimitiveFiniteMarkedPartMap.core (criticalIter d a) (Kc) t=fineCore (CL.level t ht).E:=by
    simpa only[Nat.zero_add,fineCore] using (CL.level t ht).core_eq
  rw[←he,ActualPrimitiveFiniteMarkedPartMap.core,←preDiskUnion_eq hd ca GC]
include ca GC in
theorem actual_prepared_new_core(n r:ℕ)(hn:n+r≤N):
    newCore (CL.level (n+r) hn).E (range (olderAt Pc n r))=
      preDiskUnion d p a (n+r)\preDiskUnion d p a n:=by
  rw[actual_new_core_eq_difference Pc n r (CL.level n (show n≤N from by omega)).E
    (CL.level (n+r) hn).E
    (actual_center_chart Q CL n (by omega))
    (actual_center_chart Q CL (n+r) hn),
    actual_center_levels_eq Q CL ca GC,
    actual_center_levels_eq Q CL ca GC]

local notation "len"=>retainedLen MH U κ Utop N Ret BL g AC
local notation "seg"=>retainedSeg MH U κ Utop N Ret BL g AC
variable (ℓ:Q.prep.W.data.Leaf)(hl:ℓ∈Ret)
local notation "Wc"=>Q.prep.W.cert ℓ
local notation "Vert"=>fun t=>older Wc (v ℓ hl) (Old t)
variable (t:ℕ)(ht:t≤τ*p)(k:ℕ)(hk:k<retainedLen MH U κ ((criticalIter d c ∘ φ)^[τ*p]⁻¹'U) (τ*p) Ret (blockLen Q Ret v)
    Q.prep.W.data.g (allActualCrossings Q Ret CL v hV hEnd hPre) t ℓ)
local notation "ri"=>retainedIdx MH U κ Utop N Ret BL g AC t ht ℓ hl ⟨k,hk⟩
local notation "CC"=>ActualPrimitiveAllCrossingsFamily.completeAt MH U κ Utop N Ret BL g AC t ht ℓ hl (ri).val (ri).isLt
include ca GC hl ht hk in
theorem actual_retained_seg_proper:Proper (preDiskUnion d p a t) (seg t ℓ k):=by
  rw[←actual_center_levels_eq Q CL ca GC t ht,
    retainedSeg_eq MH U κ Utop N Ret BL g AC t ht ℓ hl k hk]
  exact (CC).raw.proper
include ca GC hl ht hk in
theorem actual_retained_seg_nontriv:¬Trivial (preDiskUnion d p a t) (seg t ℓ k):=by
  rw[←actual_center_levels_eq Q CL ca GC t ht,
    retainedSeg_eq MH U κ Utop N Ret BL g AC t ht ℓ hl k hk]
  exact fun h=>actual_retained_nontrivial MH U κ Utop N Ret BL g AC t ht ℓ hl ⟨k,hk⟩
    ((CC).raw_trivial_iff.2 ((CC).trivial_iff.2 h))
include hl ht hk in
theorem actual_retained_seg_inj:Injective (seg t ℓ k):=by
  rw[retainedSeg_eq MH U κ Utop N Ret BL g AC t ht ℓ hl k hk]
  exact (CC).inj

include ca GC hl ht hk in
theorem actual_retained_cut(ht':t<N):
    ∃L b,(∀x∈L,∃i<len (t+1) ℓ,x=seg (t+1) ℓ i)∧
      Conc (preDiskUnion d p a (t+1)\preDiskUnion d p a t) L b∧
      Hom (preDiskUnion d p a t) b (seg t ℓ k):=by
  let i:Fin (count (Vert t)):=⟨(ri).val,by simpa[blockLen,hl] using (ri).isLt⟩
  have he:(compactAt Q Ret CL v hV hEnd hPre ℓ hl t ht i).a=seg t ℓ k:=
    (retainedSeg_eq MH U κ Utop N Ret BL g AC t ht ℓ hl k hk).symm
  have hN:¬Trivial (fineCore (CL.level t ht).E) (compactAt Q Ret CL v hV hEnd hPre ℓ hl t ht i).a:=by
    rw[he,actual_center_levels_eq Q CL ca GC]
    exact actual_retained_seg_nontriv Q Ret CL v hV hEnd hPre ca GC ℓ hl t ht k hk
  have hNext:t+1≤N:=Nat.succ_le_of_lt ht'
  obtain ⟨Z,bh,hC,hH⟩:=actual_prepared_pruned_fill Q Ret CL v hV hEnd hPre ℓ hl t 1 hNext i hN
  rw[actual_prepared_slice_prune_eq Q Ret CL v hV hEnd hPre ℓ hl t 1 hNext i Z,
    actual_prepared_new_core Q CL ca GC t 1 hNext] at hC
  rw[actual_center_levels_eq Q CL ca GC,he] at hH
  refine ⟨_,bh,?_,hC,hH⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩:=List.mem_map.1 hx
  exact ⟨j.val,j.isLt,rfl⟩

include ca GC hDis in
theorem actual_mark_phase(α:B.Arc):
    R.mark α 0∈closure (GeneralMultibrot.CenterPrimitiveHull.U d a (B.asrc α).val):=by
  have hp:=R.start α
  have hLink(i:Fin p):ActualPrimitiveMarkedCollapse.EndTo (closure (GeneralMultibrot.CenterPrimitiveHull.U d a i.val)) (K i) (MH.h 0):=by
    exact Q.phaseEnd i
  have transport (L:Set ℂ) (hL:L=ActualPrimitiveCenterBeforeRefinement.Kcenter d p a)
      (Pc':PartTower (criticalIter d a) L)
      (MH':MarkedParts (criticalIter d a) (criticalIter d c ∘ φ) L Kt Pc' Qc)
      (hE:∀i:Fin p,ActualPrimitiveMarkedCollapse.EndTo
        (closure (GeneralMultibrot.CenterPrimitiveHull.U d a i.val)) (K i) (MH'.h 0))
      (i:Fin p) : (Pc'.P 0).E ((MH'.e 0).symm (Q.prior.base.symm i)) =
        closure (GeneralMultibrot.CenterPrimitiveHull.U d a i.val) := by
    subst L
    exact actual_center_base_phase hd ca GC hDis MH' K Q.prior.base Q.prior.base_eq hE i
  have he:=transport Kc actual_center_phase_union.symm Pc MH hLink (phase (B.asrc α))
  rw[←actual_center_chart Q CL 0 (Nat.zero_le _),he] at hp
  simpa only [phase_val] using hp

include ca GC hRep hRev hDist hComp hl ht in
theorem actual_whole_to_selected_mark:
    ∃w:C(unitInterval,ℂ),Conc (preDiskUnion d p a t\preDiskUnion d p a 0)
      (List.range (len t ℓ) |>.map (seg t ℓ)) w∧Hom (preDiskUnion d p a 0) w (R.mark (arc ℓ)):=by
  have hRef:relabelArc (Equiv.optionCongr Q.prior.base)
      (arcs (horiz Q ℓ).val)=(show Arc (At).P (At).h from by
        rw[←R.baseAtlas];exact R.geom.ref (arc ℓ)):=by
    have he:=R.ref_eq (arc ℓ)
    rw[(baseArc_spec Q row forward hRep hRev hDist hComp ℓ).2.2] at he
    have back : ∀ (A : ActualPrimitiveOriginalAtlasFamily.Atlas Qc 0 U) (e : R.geom.atlas = A) (y : Arc A.P A.h),
        R.geom.ref (arc ℓ) = (by rw [e]; exact y) →
        y = (by rw [←e]; exact R.geom.ref (arc ℓ)) := by
      intro A e y hy
      subst A
      exact hy.symm
    exact back At R.baseAtlas _ he
  obtain ⟨w,hC,hH⟩:=actual_prepared_whole_all_levels Q Ret CL v hV hEnd hPre ℓ hl
    R.mark R.geom R.baseAtlas (arc ℓ) hRef t (by simpa only[Nat.zero_add] using ht) (R.nontrivial (arc ℓ))
  rw[actual_prepared_new_core Q CL ca GC 0 t (by simpa only[Nat.zero_add] using ht),
    Nat.zero_add] at hC
  rw[actual_center_levels_eq Q CL ca GC] at hH
  exact ⟨w,by simpa only[Nat.zero_add] using hC,hH⟩

include ca GC hDis hRep hRev hDist hComp hPos hL hR in
theorem actual_prepared_plane_geometry:
    ∃R:Marks,∃Geo:RetainedPlaneGeometry (d:=d) (c:=a) B N Ret,
      Geo.mark=R.mark∧Geo.arc=arc∧Geo.len=len∧Geo.seg=seg:=by
  obtain ⟨MM⟩:=GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks.actual_oriented_marks Q CL row forward hRep hRev hPos hComp hL hR
  let Geo:RetainedPlaneGeometry (d:=d) (c:=a) B N Ret:={
    mark:=MM.mark
    mark_proper:=fun α=>by rw[←actual_center_levels_eq Q CL ca GC 0 (Nat.zero_le _)];exact MM.proper α
    mark_nontriv:=fun α=>by rw[←actual_center_levels_eq Q CL ca GC 0 (Nat.zero_le _)];exact MM.nontrivial α
    mark_inj:=MM.injective
    mark_src:=actual_mark_phase Q CL ca GC hDis MM
    rev_ne:=MM.reverse_ne
    mark_rev:=MM.reverse_eq
    mark_disj:=MM.disjoint
    «arc»:=arc
    «len»:=len
    «seg»:=seg
    seg_proper:=fun t ht l hl k hk=>actual_retained_seg_proper Q Ret CL v hV hEnd hPre ca GC l hl t ht k hk
    seg_nontriv:=fun t ht l hl k hk=>actual_retained_seg_nontriv Q Ret CL v hV hEnd hPre ca GC l hl t ht k hk
    seg_inj:=fun t ht l hl k hk=>actual_retained_seg_inj Q Ret CL v hV hEnd hPre l hl t ht k hk
    cut:=fun t ht l hl k hk=>actual_retained_cut Q Ret CL v hV hEnd hPre ca GC l hl t ht.le k hk ht
    whole:=fun t ht l hl=>actual_whole_to_selected_mark Q Ret CL v hV hEnd hPre ca GC row forward hRep hRev hDist hComp MM l hl t ht }
  exact ⟨MM,Geo,rfl,rfl,rfl,rfl⟩
end GeneralMultibrot.ActualPrimitivePseudoPriorPlaneGeometry
