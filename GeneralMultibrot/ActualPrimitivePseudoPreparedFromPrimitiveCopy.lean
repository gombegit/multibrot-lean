/- Exact primitive-copy membership for the same linked center supplies
its closure disjointness before the single actual marked preparation.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
public import GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelDynamics
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedFromPrimitiveCopy
set_option autoImplicit false
set_option maxHeartbeats 4800000

variable {d p τ:ℕ}[NeZero p]{acenter c Z:ℂ}
variable (hd:2≤d)(hp:2≤p)
variable (Src:AdmissibleSource d p c){K:Set ℂ}{bth ε:ℝ}(T:ActualCycle d p c Src Z K bth ε)
variable (hA0:(0:ℂ)∈(fun z:ℂ=>Z*z) ''K)
variable (hLink:∀W:Set ℂ,IsOpen W→(fun z:ℂ=>Z*z) ''K⊆W→Linked d p c W acenter)
variable (hε0:0≤ε)(hε1:ε<1)
variable (Copy:PrimitiveCopyMember (p:=p) hd acenter)

variable {V:Set ℂ}(C:PhysicalHoles V (correctedPhase T))
variable {β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic T.φ β₀)
variable (hVb:IsBounded V)(hVs:IsSimplyConnected V)(hReg:interior (closure V)=V)
variable (hO:((criticalIter d c∘T.φ)^[(τ*p)])⁻¹'V⊆V)
variable (hFd:ContDiff ℝ 1 ((criticalIter d c∘T.φ)^[(τ*p)]))
variable {Λ:ℝ}(hΛ:0<Λ)
variable (hDer:∀z,((criticalIter d c∘T.φ)^[(τ*p)]) z∉actualPseudoValues (criticalIter d c∘T.φ) (τ*p)→
  ∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt ((criticalIter d c∘T.φ)^[(τ*p)]) (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
variable (Cout:ℝ→ℂ)(hCoutd:∀t,DifferentiableAt ℝ Cout t)(hCoutm:∀t,Cout t∈frontier V)(hCoutf:Cout '' Icc 0 1=frontier V)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain V (correctedPhase T)) (physicalF V (correctedPhase T)) P h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (correctedPhase T i) (ψ i) (θ i))
variable (hUEnd:∀i,UniversalEnd (physicalDomain V (correctedPhase T)) (𝓝ˢ (correctedPhase T i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=V) (K:=correctedPhase T) P h)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {κ w Wout Cerr:ℝ}(hκ:Λ≤κ)(hκ1:1≤κ)(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hWt:∀α,A.X α=(b α).wid-2)
    (hB:∀α,(b α).e=some (phase (A.asrc α)))(hB1:∀α,(b α).f=some (phase (A.atgt α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))(hWidth:∀i,w/(d:ℝ)≤A.lw i)
    (hMass:A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j)
variable (hJoint:∀i,JointEnds (h (a i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ)

include hA0 hLink hε0 hε1 Copy hQC hVb hVs hReg hO hFd hΛ hDer
  Cout hCoutd hCoutm hCoutf hκ hκ1 hWt hB hB1 hLw hWidth hMass hJoint in
/-- The defining-center geometry and the prepared measured source
are both for the literal corrected actual cycle T. One linked
tower, one measured family, one Prior, and one fine cutoff. -/
theorem actual_pseudo_prepared_from_actual_primitive_copy:
    ∃hDisj:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d acenter i)) (closure (U d acenter j)),
    ∃hc:IsCenter d acenter p,∃MC:MarkedCoordinates d p acenter,
      ∃Pc:PartTower (criticalIter d acenter) (phaseDisks d p acenter),
      (∀t i,∃V₀∈prePhases d p acenter t,(Pc.P t).E i=closure V₀∧
        ∃e:ℂ≃ₜℂ,e '' closedBall 0 1=(Pc.P t).E i)∧
      Nonempty (Kahn (centerSys hd hc MC hDisj hp))∧
      ∃Qc:PartTower (criticalIter d c∘T.φ) (⋃i,correctedPhase T i),
      (∀i:Fin p,∃! j:Fin (Qc.P 0).n,(Qc.P 0).E j=correctedPhase T i)∧
      ∃MH:MarkedParts (criticalIter d acenter) (criticalIter d c∘T.φ)
        (phaseDisks d p acenter) (⋃i,correctedPhase T i) Pc Qc,
      Nonempty (PreparedWithPrior (τ:=τ) (Λ:=Λ) hd C H hExt hUEnd Ex D A b hneq Pc Qc MH):=by
  have hLinked0:Linked d p c (univ:Set ℂ) acenter:=
    hLink univ isOpen_univ (subset_univ _)
  have hDisj:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d acenter i)) (closure (U d acenter j)):=
    (actual_linked_primitive_copy_center_data hd hp hLinked0 Copy).2
  refine ⟨hDisj,?_⟩
  exact actual_pseudo_prepared_from_actual_linked (τ:=τ) (Λ:=Λ)
    (hd:=hd) (hp:=hp) (Src:=Src) (T:=T) (hA0:=hA0) (hLink:=hLink)
    (hε0:=hε0) (hε1:=hε1) (hDisj:=hDisj) (C:=C) (hQC:=hQC)
    (hVb:=hVb) (hVs:=hVs) (hReg:=hReg) (hO:=hO) (hFd:=hFd) (hΛ:=hΛ) (hDer:=hDer)
    (Cout:=Cout) (hCoutd:=hCoutd) (hCoutm:=hCoutm) (hCoutf:=hCoutf)
    (H:=H) (hExt:=hExt) (hUEnd:=hUEnd) (Ex:=Ex) (D:=D)
    (hκ:=hκ) (hκ1:=hκ1) (A:=A) (b:=b) (hneq:=hneq) (hWt:=hWt)
    (hB:=hB) (hB1:=hB1) (hLw:=hLw) (hWidth:=hWidth) (hMass:=hMass) (hJoint:=hJoint)
end GeneralMultibrot.ActualPrimitivePseudoPreparedFromPrimitiveCopy
