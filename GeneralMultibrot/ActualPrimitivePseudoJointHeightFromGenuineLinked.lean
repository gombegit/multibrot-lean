/- End-to-end source candidate for a genuine corrected finite-horizon
linked-center height with supplied disjoint basin closures. One defining center, one linked tower, one
joint rectangle family, one prior, one common fine cutoff. The actual
Cover and RawMeasuredSegments both concern the SAME physical Base.
No global MRMT or scalar width hypothesis. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
public import GeneralMultibrot.ActualPrimitivePseudoPriorRawClosure
public import GeneralMultibrot.ActualPrimitivePseudoHeightFromNonemptyAlignment
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramJointRows
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
public import GeneralMultibrot.ActualPrimitivePseudoFiniteFactor
public import GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
public import GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.PrimitiveWalkRetentionFull GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
open GeneralMultibrot.ActualPrimitivePseudoFiniteFactor
open GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
open GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked

open GeneralMultibrot.ActualPrimitivePseudoPreparedSource
open GeneralMultibrot.ActualPrimitivePseudoPriorAllCrossings GeneralMultibrot.ActualPrimitivePseudoPriorRawClosure
open GeneralMultibrot.ActualPrimitivePseudoActualCoverExists GeneralMultibrot.ActualPrimitivePseudoHeightFromNonemptyAlignment
namespace GeneralMultibrot.ActualPrimitivePseudoJointHeightFromGenuineLinked
set_option autoImplicit false
set_option maxHeartbeats 7000000

/-- The finite support correction cap and the common width
amplification constant depend only on the fixed degree d. The
defining exact linked center has disjoint periodic basin closures; the actual
joint chart/metric data need no further width estimate. -/
theorem actual_uniform_joint_height_on_genuine_linked_diagram (d:ℕ)(hd:2≤d):
    ∃ν:ℝ,0<ν∧
    ∀ {p:ℕ}[NeZero p](hp:2≤p){acenter c Z:ℂ}
      (Src:AdmissibleSource d p c){K:Set ℂ}{bth ε:ℝ}(T:ActualCycle d p c Src Z K bth ε)
      (hA0:(0:ℂ)∈(fun z:ℂ=>Z*z) ''K)
      (hLink:∀W:Set ℂ,IsOpen W→(fun z:ℂ=>Z*z) ''K⊆W→Linked d p c W acenter)
      (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint
        (closure (CenterPrimitiveHull.U d acenter i)) (closure (CenterPrimitiveHull.U d acenter j)))(hε0:0≤ε)(hCap:ε≤correctionCap d)
      {V:Set ℂ}(C:PhysicalHoles V (correctedPhase T))
      (hVJ:TauCeti.IsJordanDomain V)(hReg:interior (closure V)=V)
      (hPre:(criticalIter d c∘T.φ)⁻¹'V⊆V)
      {β:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic T.φ β)
      (Cout:ℝ→ℂ)(hCoutd:∀t,DifferentiableAt ℝ Cout t)
      (hCoutm:∀t,Cout t∈frontier V)(hCoutf:Cout '' Icc 0 1=frontier V)
      {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
      (H:Sys (physicalDomain V (correctedPhase T)) (physicalF V (correctedPhase T)) P h)
      {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (correctedPhase T i) (ψ i) (θ i))
      (hUE:∀i,UniversalEnd (physicalDomain V (correctedPhase T)) (𝓝ˢ (correctedPhase T i))
          (θ i) (P (some i)) (h (some i)))
      (Ex:EndExhaustion (U:=V) (K:=correctedPhase T) P h)
      {m:ℕ}{arcs:Fin m→Arc P h}(D:MeasuredCanonicalFamily H arcs)
      (B:Arcs p (((1+ε)^2/(1-2*ε))^correctionHorizon d)
        ((1/h (some (phase 0)))/((1+ε)^2/(1-2*ε))) (1/h none) 53)
      (b:B.Arc→Arc P h)(row:B.Arc→Fin m)(forward:B.Arc→Bool)
      (hneq:∀α β,α≠β→¬(b α).Eqv (b β))
      (hRep:∀α,b α=if forward α then arcs (row α) else (arcs (row α)).rev H.pos)
      (hRev:∀α,row (B.rev α)=row α∧forward (B.rev α)= !(forward α))
      (hPos:∀α,0<D.X (row α))
      (hDist:∀i j,i≠j→¬(arcs i).Rel H.pos (arcs j))
      (hWt:∀α,B.X α=(b α).wid-2)
      (hB:∀α,(b α).e=some (phase (B.asrc α)))(hB1:∀α,(b α).f=some (phase (B.atgt α)))
      (hLw:∀i,B.lw i=1/h (some (phase i)))
      (hWidth:∀i,((1/h (some (phase 0)))/((1+ε)^2/(1-2*ε)))/(d:ℝ)≤B.lw i)
      (hComp:∀u:Arc P h,u.e≠none→u.f≠none→2<u.wid→∃α,u.Eqv (b α)∧B.X α=u.wid-2)
      (hMass:B.horiz=∑j,if (arcs j).e=none∨(arcs j).f=none then 0 else D.X j)
      (hJoint:∀i,JointEnds (h (arcs i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ)
      (hOut:1/h none≤(2*Real.pi)/Real.log 2),
      ν≤h (some (phase 0)):=by
  obtain ⟨ν,hν,hHeight⟩:=actual_uniform_height_from_nonempty_upper d hd
  refine ⟨ν,hν,?_⟩
  intro p _ hp acenter c Z Src K bth ε T hA0 hLink hDis hε0 hCap V C hVJ hReg hPre β hQC Cout hCoutd hCoutm hCoutf P h H ψ θ hExt hUE Ex m arcs D B b row forward hneq hRep hRev hPos hDist hWt hB hB1 hLw hWidth hComp hMass hJoint hOut
  let κ:ℝ:=(1+ε)^2/(1-2*ε)
  let Λ:ℝ:=κ^correctionHorizon d
  have hCapData:=actual_degree_only_correction_bound d hε0 hCap
  obtain ⟨he1000,hκ,hΛpos,hΛ2,hΛ400,hΛ105⟩:=hCapData
  have hεhalf:ε<1/2:=by linarith
  have hp0:0<p:=by omega
  have hΛ1:1≤Λ:=one_le_pow₀ hκ
  have hκ105:κ≤1.05:=by
    have hκΛ:κ≤Λ:=by
      change κ≤κ^correctionHorizon d
      exact le_self_pow₀ hκ (actual_correction_horizon_pos d).ne'
    exact hκΛ.trans hΛ105
  have hPreN:((criticalIter d c∘T.φ)^[horizon d*p])⁻¹'V⊆V:=
    by simpa only[iterate_zero,preimage_id] using
      GeneralMultibrot.ActualPrimitivePseudoPriorCrossingLevel.actual_preimage_nesting hPre (Nat.zero_le (horizon d*p))
  obtain ⟨hFd,hDer⟩:=actual_pseudo_target_regular_horizon hd hp0 Src
    T.compact.isClosed T.source T.smooth T.eq T.fix T.off hε0 hεhalf T.derivative
    (correctionHorizon d) (horizon d*p) (Nat.mul_le_mul_right p (le_max_right _ _))
  obtain ⟨hc,GC,Pc,_,_,Qc,_,MH,⟨Q⟩⟩:=
    actual_pseudo_prepared_from_actual_linked (τ:=horizon d) (Λ:=Λ)
      (hd:=hd) (hp:=hp) (Src:=Src) (T:=T) (hA0:=hA0) (hLink:=hLink)
      (hε0:=hε0) (hε1:=by linarith) (hDisj:=hDis) (C:=C) (hQC:=hQC)
      (hVb:=hVJ.isBounded) (hVs:=hVJ.isSimplyConnected) (hReg:=hReg) (hO:=hPreN)
      (hFd:=hFd) (hΛ:=hΛpos) (hDer:=hDer) (Cout:=Cout) (hCoutd:=hCoutd)
      (hCoutm:=hCoutm) (hCoutf:=hCoutf) (H:=H) (hExt:=hExt) (hUEnd:=hUE) (Ex:=Ex) (D:=D)
      (hκ:=le_rfl) (hκ1:=hΛ1) (A:=B) (b:=b) (hneq:=hneq) (hWt:=hWt)
      (hB:=hB) (hB1:=hB1) (hLw:=hLw) (hWidth:=hWidth) (hMass:=hMass) (hJoint:=hJoint)
  obtain ⟨CL⟩:=actual_chosen_levels Q hPre hVJ Src hp0 T.compact.isClosed T.source
    T.smooth T.eq T.off hε0 hεhalf T.derivative (correctionHorizon d) (le_max_right _ _) le_rfl
  have hUpper:NonemptyRetainedUpper Q.prep:=by
    intro C' r c₀ am R hR hNE _
    have he:=actual_nonempty_retained_alignment
      (Q:=Q) (hDeg:=actual_horizon_degree_bound d) (Ret:=R) (CL:=CL) (hPre:=hPre)
      (ca:=hc) (GC:=GC) (hDis:=hDis) (row:=row) (forward:=forward)
      (hRep:=hRep) (hRev:=hRev) (hPos:=hPos) (hDist:=hDist) (hComp:=hComp)
      (hL:=hB) (hR:=hB1) (hp:=hp) (hRet:=hNE) (hΛ:=hΛ1) hR
    rw [Nat.mul_comm p (horizon d)]
    exact he
  exact hHeight hp Q.prep Ex hUpper rfl hOut κ hκ hκ105 rfl
end GeneralMultibrot.ActualPrimitivePseudoJointHeightFromGenuineLinked
