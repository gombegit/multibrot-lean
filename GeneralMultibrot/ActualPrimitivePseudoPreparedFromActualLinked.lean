/- Actual linked corrected Cycle -> actual one-cutoff prepared measured
source. This does not postulate an arbitrary marked partition: the
defining primitive center, exact compact phases, real Kahn model and
coherent physical marked tower are produced by LinkedProjection.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection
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
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
set_option autoImplicit false
set_option maxHeartbeats 4800000

/-- The literal physical corrected orbit phase; the source D is
implicit, inferred from the one actual cycle. -/
def correctedPhase {d p:ℕ}{c Z:ℂ}{Src:AdmissibleSource d p c}
    {K:Set ℂ}{bth ε:ℝ}(T:ActualCycle d p c Src Z K bth ε)(i:Fin p):Set ℂ:=
  ((criticalIter d c∘T.φ)^[i.val]) ''((fun z:ℂ=>Z*z) ''K)

variable {d p τ:ℕ}[NeZero p]{acenter c Z:ℂ}
variable (hd:2≤d)(hp:2≤p)
variable (Src:AdmissibleSource d p c){K:Set ℂ}{bth ε:ℝ}(T:ActualCycle d p c Src Z K bth ε)
variable (hA0:(0:ℂ)∈(fun z:ℂ=>Z*z) ''K)
variable (hLink:∀W:Set ℂ,IsOpen W→(fun z:ℂ=>Z*z) ''K⊆W→Linked d p c W acenter)
variable (hε0:0≤ε)(hε1:ε<1)
variable (hDisj:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d acenter i)) (closure (U d acenter j)))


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

include hA0 hLink hε0 hε1 hDisj hQC hVb hVs hReg hO hFd hΛ hDer
  Cout hCoutd hCoutm hCoutf hκ hκ1 hWt hB hB1 hLw hWidth hMass hJoint in
/-- The defining-center geometry and the prepared measured source
are both for the literal corrected actual cycle T. One linked
tower, one measured family, one Prior, and one fine cutoff. -/
theorem actual_pseudo_prepared_from_actual_linked:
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
  obtain ⟨hc,MC,Pc,hPC,hKahn,Qc,hQ,MH,hPhaseEnd,linkedTower,hMatchF,hMatchB⟩:=
    actual_corrected_linked_kahn_tower hd hp Src T hA0 hLink hε0 hε1 hDisj
  obtain ⟨M⟩:=actual_pseudo_cycle_mark_data hd hp T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val)
    (fun i=>T.phaseFull i.val i.isLt) (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j hij=>T.phaseDisjoint i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij))
    T.returnEq T.complete
  have hChart:∀t:Fin (τ*p+1),∀i:Fin (Pc.P t).n,∃E:ℂ≃ₜℂ,E ''closedBall 0 1=(Pc.P t).E i:=by
    intro t i
    obtain ⟨V₀,memV,he,E,hE⟩:=hPC t.val i
    exact ⟨E,hE⟩
  have hConn:∀i,IsPreconnected (correctedPhase T i):=fun i=>T.phaseConnected i.val
  have hFull:∀i,IsPreconnected (correctedPhase T i)ᶜ:=fun i=>T.phaseFull i.val i.isLt
  have hNon:∀i,(correctedPhase T i).Nontrivial:=fun i=>T.phaseNontrivial i.val i.isLt
  refine ⟨hc,MC,Pc,hPC,hKahn,Qc,hQ,MH,?_⟩
  have hKM:∀i:Fin p,correctedPhase T i=
      ((criticalIter d c∘T.φ)^[i.val]) ''((fun z:ℂ=>Z*z) ''K):=fun _=>rfl
  exact actual_pseudo_prepared_with_prior (τ:=τ) (Λ:=Λ)
    (hd:=hd) (hp:=hp) (M:=M) (hφ0:=T.fix) (hQC:=hQC) (hKM:=hKM)
    (C:=C) (hUb:=hVb) (hUs:=hVs) (hReg:=hReg) (hO:=hO)
    (hFd:=hFd) (hΛ:=hΛ) (hDer:=hDer) (Cout:=Cout)
    (hCoutd:=hCoutd) (hCoutm:=hCoutm) (hCoutf:=hCoutf)
    (hConn:=hConn) (hFull:=hFull) (hNon:=hNon)
    (H:=H) (hExt:=hExt) (hUEnd:=hUEnd) (Ex:=Ex) (D:=D)
    (hκ:=hκ) (hκ1:=hκ1) (A:=A) (b:=b) (hneq:=hneq) (hWt:=hWt)
    (hB:=hB) (hB1:=hB1) (hLw:=hLw) (hWidth:=hWidth) (hMass:=hMass)
    (Pc:=Pc) (Qc:=Qc) (MH:=MH) (hChart:=hChart) (hJoint:=hJoint)
    (linkedTower:=linkedTower) (hMatchF:=hMatchF) (hPhaseEnd:=hPhaseEnd) (hMatchB:=hMatchB)
end GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
