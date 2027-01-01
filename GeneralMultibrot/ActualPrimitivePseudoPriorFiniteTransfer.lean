/- Corrected actual same prior/fine data support finite retained
generation and new positive-boundary transfer. No global conjugacy. -/
module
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
namespace GeneralMultibrot.ActualPrimitivePseudoPriorFiniteTransfer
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
def oldCore(i:Fin Q.prep.q₀):Set ℂ:=pseudoOriginalCore (τ:=τ) (Q.eold (Q.oldToFine.symm i))
local notation "Wtop" => fun i:Fin Q.prep.q₀=>(Q.prep.e i).val
def selectedLabel(t:ℕ)(ht:t≤N)(i:Fin (Qc.P t).n):Fin Q.prep.q₀:=oldFine Q ⟨t,Nat.lt_succ_of_le ht⟩ i

theorem selectedLabel_contour(t:ℕ)(ht:t≤N)(i:Fin (Qc.P t).n):
    Wtop (selectedLabel Q t ht i)=(CL.crossing t ht).W i:=by
  rw[CL.literalW]
  rfl
theorem selectedLabel_core(t:ℕ)(ht:t≤N)(i:Fin (Qc.P t).n):
    oldCore Q (selectedLabel Q t ht i)=(Qc.P t).E i:=by
  unfold oldCore selectedLabel oldFine
  rw[Q.oldToFine.symm_apply_apply]
  exact (actual_old_label_core Q ⟨t,Nat.lt_succ_of_le ht⟩ i).symm
theorem actual_top_core_eq(i:Fin Q.prep.q₀):
    oldCore Q i=(Qc.P N).E (Q.prior.top (Q.oldToFine.symm i)):=Q.prior.top_eq _
theorem actual_top_core_nonempty(i:Fin Q.prep.q₀):(oldCore Q i).Nonempty:=by
  rw[actual_top_core_eq]
  exact (Qc.P N).nonempty _
theorem actual_top_core_disjoint:Pairwise (Disjoint on oldCore Q):=by
  intro i j hij
  change Disjoint (oldCore Q i) (oldCore Q j)
  rw[actual_top_core_eq,actual_top_core_eq]
  exact (Qc.P N).disj ((Q.prior.top.injective.comp Q.oldToFine.symm.injective).ne hij)
theorem actual_top_core_inside(i:Fin Q.prep.q₀):oldCore Q i⊆Wtop i:=by
  let k:=(oldLabel Q ⟨N,Nat.lt_succ_self _⟩ ⟨i,by rw[oldSet_top_eq];exact mem_univ _⟩)
  have he:oldFine Q ⟨N,Nat.lt_succ_self _⟩ k=i:=oldLabel_exact Q _ _
  have hSel:selectedLabel Q N le_rfl k=i:=he
  have hEq:oldCore Q i=(Qc.P N).E k:=hSel ▸ selectedLabel_core Q N le_rfl k
  have hIn:(Qc.P N).E k⊆Wtop (selectedLabel Q N le_rfl k):=
    actual_old_core_positive Q ⟨N,Nat.lt_succ_self _⟩ k
  exact hEq.symm ▸ (hSel ▸ hIn)
theorem actual_top_jordan(i:Fin Q.prep.q₀):TauCeti.IsJordanDomain (Wtop i):=
  actual_pseudo_marked_fine_inverse_jordan (by omega:0<d) Q.prep.M Q.prep.fineJordan Q.prep.fineDisj _
theorem actual_top_closed_disjoint:Pairwise (Disjoint on fun i=>closure (Wtop i)):=fun _ _ hne=>Q.prep.Cs.disj _ _ hne
include CL in
theorem actual_center_count(t:ℕ)(ht:t≤N):2≤(Pc.P t).n:=by
  have he:Fintype.card (Fin (Pc.P t).n)=Fintype.card (Fin (Qc.P t).n):=Fintype.card_congr (MH.e t)
  simp only[Fintype.card_fin] at he
  rw[he]
  exact (CL.level t ht).atlas.holes.two
theorem actual_center_chart(t:ℕ)(ht:t≤N)(i:Fin (Pc.P t).n):
    (Pc.P t).E i=disk (CL.level t ht).E i:=((CL.crossing t ht).disk_eq i).symm
theorem actual_center_buffer(t:ℕ)(ht:t≤N)(i:Fin (Qc.P t).n):
    MapsTo (MH.k t) (closure (Wtop (selectedLabel Q t ht i))\(Qc.P t).E i)
      ((CL.level t ht).E ((MH.e t).symm i) ''ball 0 ((CL.crossing t ht).B ((MH.e t).symm i))):=by
  rw[selectedLabel_contour Q CL t ht i]
  simpa only[Nat.zero_add] using (CL.crossing t ht).buffer i

theorem actual_endpoint_label(t:ℕ)(ht:t≤N)(i:Fin (Qc.P t).n)(j:Fin Q.prep.q₀)
    (he:closure (Wtop j)=closure ((CL.crossing t ht).W i)):
    selectedLabel Q t ht i=j:=by
  by_contra hne
  obtain ⟨x,hx⟩:=actual_top_core_nonempty Q j
  have hW:x∈closure (Wtop j):=subset_closure (actual_top_core_inside Q j hx)
  have hV:x∈closure (Wtop (selectedLabel Q t ht i)):=by
    rw[selectedLabel_contour Q CL t ht i,←he];exact hW
  exact disjoint_left.1 (actual_top_closed_disjoint Q hne) hV hW

theorem actual_same_old_label(n r:ℕ)(hn:n+r≤N)(i:Fin (Qc.P n).n)(j:Fin (Qc.P (n+r)).n)
    (he:selectedLabel Q n (by omega) i=selectedLabel Q (n+r) hn j):
    j=olderAt Qc n r i:=by
  have hEq:(Qc.P (n+r)).E j=(Qc.P (n+r)).E (olderAt Qc n r i):=by
    rw[olderAt_eq,←selectedLabel_core Q n (by omega) i,←selectedLabel_core Q (n+r) hn j,he]
  by_contra hn'
  obtain ⟨z,hz⟩:=(Qc.P (n+r)).nonempty j
  exact disjoint_left.1 ((Qc.P (n+r)).disj hn') hz (hEq ▸ hz)

theorem actual_retained_collar(n r:ℕ)(hn:n+r≤N)(i:Fin (Qc.P n).n){z:ℂ}
    (hz:z∈closure ((CL.crossing n (by omega)).W i)\(Qc.P n).E i):
    z∈lev G Kt (n+r)∧
      MH.k (n+r) z∈broad (CL.level (n+r) hn).E (CL.crossing (n+r) hn).B
        ((MH.e (n+r)).symm (olderAt Qc n r i)):=by
  rw[←selectedLabel_contour Q CL n (by omega) i] at hz
  exact actual_retained_collar_transfer MH n r (oldCore Q) Wtop
    (actual_top_core_nonempty Q) (actual_top_core_disjoint Q)
    (selectedLabel Q n (by omega)) (selectedLabel Q (n+r) hn)
    (selectedLabel_core Q n (by omega)) (selectedLabel_core Q (n+r) hn)
    (actual_top_core_inside Q) (actual_top_closed_disjoint Q)
    (CL.level (n+r) hn).E (CL.crossing (n+r) hn).B
    (actual_center_buffer Q CL (n+r) hn) i hz

include CL in
theorem actual_generation(n r:ℕ)(hn:n+r≤N)(i:Fin (Qc.P n).n):
    (MH.e (n+r)).symm (olderAt Qc n r i)=olderAt Pc n r ((MH.e n).symm i):=by
  exact actual_finite_generation_of_contours Q.tower MH Q.matchF
    (actual_center_count Q CL) (fun t ht=>(CL.level t ht).E) (actual_center_chart Q CL)
    (fun t ht=>(CL.crossing t ht).B) (fun t ht=>(CL.crossing t ht).B_pos) (fun t ht=>(CL.crossing t ht).B_sep)
    (oldCore Q) Wtop (actual_top_core_nonempty Q) (actual_top_core_disjoint Q)
    (selectedLabel Q) (selectedLabel_core Q) (actual_top_core_inside Q)
    (actual_top_jordan Q) (actual_top_closed_disjoint Q) (actual_center_buffer Q CL)
    n r hn i

theorem actual_new_boundary(n r:ℕ)(hn:n+r≤N):
    Nonempty (Transfer MH n r Wtop (selectedLabel Q n (by omega)) (selectedLabel Q (n+r) hn)
      (CL.level (n+r) hn).E (CL.crossing (n+r) hn).B):=by
  exact actual_new_positive_boundary_transfer MH n r (oldCore Q) Wtop
    (actual_top_core_nonempty Q) (actual_top_core_disjoint Q)
    (selectedLabel Q n (by omega)) (selectedLabel Q (n+r) hn)
    (selectedLabel_core Q n (by omega)) (selectedLabel_core Q (n+r) hn)
    (actual_top_jordan Q) (actual_top_core_inside Q) (actual_top_closed_disjoint Q)
    (CL.level (n+r) hn).E (CL.crossing (n+r) hn).B
    (actual_center_buffer Q CL (n+r) hn) (actual_generation Q CL n r hn)
end GeneralMultibrot.ActualPrimitivePseudoPriorFiniteTransfer
