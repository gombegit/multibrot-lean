/- Actual center oriented marked arcs over the literal corrected
measured source diagram and the same preselected base Atlas. The
source row of a retained leaf is the exact canonical forward row.
SOURCE ONLY. -/
module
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
namespace GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks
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
local notation "It"=>Fin (N+1)
variable (CL:Levels Q)
variable (idx:B.Arc→Fin m)(forward:B.Arc→Bool)
variable (hRep:∀α,b α=if forward α then arcs (idx α) else (arcs (idx α)).rev H.pos)
variable (hRev:∀α,idx (B.rev α)=idx α∧forward (B.rev α)= !(forward α))
variable (hPos:∀α,0<D.X (idx α))
variable (hDist:∀i j,i≠j→¬(arcs i).Rel H.pos (arcs j))
variable (hComp:∀x:Arc P h,x.e≠none→x.f≠none→2<x.wid→∃α,x.Eqv (b α)∧B.X α=x.wid-2)
variable (hL:∀α,(b α).e=some (phase (B.asrc α)))(hR:∀α,(b α).f=some (phase (B.atgt α)))
local notation "At"=>baseAtlas Qc Q.prior.base Q.prior.base_eq C H Ex hExt hUE
local notation "E0"=>(CL.level 0 (Nat.zero_le _)).E
local notation "J0"=>CL.crossing 0 (Nat.zero_le _)
local notation "Marks"=>OrientedMarks MH U At E0 (fun α=>relabelArc (Equiv.optionCongr Q.prior.base) (b α))
    B.X B.rev (fun α=>Q.prior.base.symm (phase (B.asrc α))) (fun α=>Q.prior.base.symm (phase (B.atgt α)))

include CL hRep hRev hPos hComp hL hR in
theorem actual_oriented_marks:Nonempty Marks:=by
  have hSwapL(α:B.Arc):phase (B.asrc (B.rev α))=phase (B.atgt α):=congrArg phase (B.asrc_rev α)
  have hSwapR(α:B.Arc):phase (B.atgt (B.rev α))=phase (B.asrc α):=by rw[←B.asrc_rev (B.rev α),B.rev_rev]
  have hO:U=(J0).O ''ball 0 1:=by simpa only[iterate_zero,preimage_id] using (J0).outer
  have hCore:GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.core F Kc 0=⋃i,disk E0 i:=by simpa only[Nat.zero_add] using (CL.level 0 (Nat.zero_le _)).core_eq
  exact actual_oriented_geometry_literal_base MH Q.prior.base Q.prior.base_eq C H Ex hExt hUE
    (J0).O hO E0 hCore (J0).disk_eq (J0).B (J0).B_pos (J0).B_sep D B b idx forward hRep hRev hPos hneq
    (fun α=>phase (B.asrc α)) (fun α=>phase (B.atgt α)) hL hR hSwapL hSwapR hComp

local notation "Leaf"=>Q.prep.W.data.Leaf
/-- The source row and positive rectangle position are directly
read from the actual measured source coordinate. -/
theorem actual_leaf_row(l:Leaf):
    let j:=(Q.prep.W.coord l).val.1
    (arcs j).e≠none∧(arcs j).f≠none∧0<D.X j:=by
  let x:=Q.prep.W.coord l
  obtain ⟨k,hk⟩:=mem_iUnion.1 x.property
  obtain ⟨hkJ,hxk⟩:=mem_iUnion.1 hk
  have he:x.val.1=k:=by simpa using hxk.1
  change (arcs x.val.1).e≠none∧(arcs x.val.1).f≠none∧0<D.X x.val.1
  rw[he]
  have hj:k∈Finset.univ.filter (fun j=>(arcs j).e≠none∧(arcs j).f≠none):=Q.prep.W.Jexact ▸ hkJ
  exact ⟨(Finset.mem_filter.1 hj).2.1,(Finset.mem_filter.1 hj).2.2,hxk.2.1.1.trans hxk.2.1.2⟩

include hRep hRev hDist hComp in
theorem actual_forward_arc_exists(l:Leaf):
    ∃α:B.Arc,idx α=(Q.prep.W.coord l).val.1∧forward α=true∧b α=arcs (Q.prep.W.coord l).val.1:=by
  obtain ⟨he,hf,hp⟩:=actual_leaf_row Q l
  obtain ⟨α,hα,_⟩:=actual_literal_forward_row H D B b idx forward hRep hRev hDist hComp hneq
    (Q.prep.W.coord l).val.1 he hf hp
  exact ⟨α,hα⟩
include hRep hRev hDist hComp in
def baseArc(l:Leaf):B.Arc:=(actual_forward_arc_exists Q idx forward hRep hRev hDist hComp l).choose
include hRep hRev hDist hComp in
theorem baseArc_spec(l:Leaf):
    idx (baseArc Q idx forward hRep hRev hDist hComp l)=(Q.prep.W.coord l).val.1∧
    forward (baseArc Q idx forward hRep hRev hDist hComp l)=true∧
    b (baseArc Q idx forward hRep hRev hDist hComp l)=arcs (Q.prep.W.coord l).val.1:=
  (actual_forward_arc_exists Q idx forward hRep hRev hDist hComp l).choose_spec
end GeneralMultibrot.ActualPrimitivePseudoPriorBaseMarks
