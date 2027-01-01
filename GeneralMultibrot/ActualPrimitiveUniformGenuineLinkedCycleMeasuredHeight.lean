/- The degree-only uniform central height candidate for the ACTUAL corrected
cycle. No marked rectangle/metric/census/width hypothesis survives:
choose the complete joint physical diagram on the literal corrected
orbit in the supplied round host, then apply the same-diagram
height amplification and retain those very exterior ends. The
correction is controlled only on the actual finite horizon. SOURCE ONLY: new linked-height adapter. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoJointHeightFromGenuineLinked
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramJointRows
public import GeneralMultibrot.ActualPrimitiveNearClassActualCycle
public import GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
public import GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
public import GeneralMultibrot.RigidityLocalQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical ENNReal BigOperators
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
open GeneralMultibrot.ActualPrimitivePseudoJointHeightFromGenuineLinked
open GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramJointRows
open GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveUniformGenuineLinkedCycleMeasuredHeight
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_uniform_corrected_cycle_measured_height_linked (d:ℕ)(hd:2≤d):
    ∃ν:ℝ,0<ν∧
    ∀{p:ℕ}[NeZero p](hp:2≤p){c Z acenter:ℂ}
      (Src:AdmissibleSource d p c){K:Set ℂ}{b ε:ℝ}
      (T:ActualCycle d p c Src Z K b ε)
      (hA0:(0:ℂ)∈(fun z:ℂ=>Z*z) ''K)
      (hLink:∀W:Set ℂ,IsOpen W→(fun z:ℂ=>Z*z) ''K⊆W→Linked d p c W acenter)
      (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint
        (closure (CenterPrimitiveHull.U d acenter i)) (closure (CenterPrimitiveHull.U d acenter j)))(hε0:0≤ε)(hCap:ε≤correctionCap d)
      (R:ℝ)(hR:2≤R)
      (hKR:∀i:Fin p,correctedPhase T i⊆closedBall (0:ℂ) R)
      (hCR:T.C⊆closedBall (0:ℂ) R)
      (hPre:(criticalIter d c∘T.φ)⁻¹'ball (0:ℂ) (2*R)⊆ball 0 (2*R)),
      let V:=ball (0:ℂ) (2*R)
      let Kp:=correctedPhase T
      ∃(P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys (physicalDomain V Kp) (physicalF V Kp) P h)
      (ψ θ:Fin p→ℂ→ℂ),
        (∀i,ExteriorPair (Kp i) (ψ i) (θ i))∧
        (∀i,UniversalEnd (physicalDomain V Kp) (𝓝ˢ (Kp i)) (θ i) (P (some i)) (h (some i)))∧
        EndExhaustion (U:=V) (K:=Kp) P h∧
        IsPreconnected (⋃i:Fin p,Kp i)ᶜ∧ν≤h (some (phase 0)):=by
  classical
  obtain ⟨ν,hν,hWidth⟩:=actual_uniform_joint_height_on_genuine_linked_diagram d hd
  refine ⟨ν,hν,?_⟩
  intro p _ hp c Z acenter Src K b ε T hA0 hLink hDis hε0 hCap R hR hKR hCR hPre V Kp
  obtain ⟨hε1,hκ,hΛ0,hΛ2,hΛ400,hΛ105⟩:=actual_degree_only_correction_bound d hε0 hCap
  have hε4:ε≤1/4:=hε1.trans (by norm_num)
  obtain ⟨M⟩:=actual_pseudo_cycle_mark_data hd hp T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val)
    (fun i=>T.phaseFull i.val i.isLt) (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j hij=>T.phaseDisjoint i.val i.isLt j.val j.isLt (fun he=>hij (Fin.ext he)))
    T.returnEq T.complete
  obtain ⟨β,hβ⟩:=qc_smallPerturbation T.smooth (fun z=>(T.derivative z).trans hε4)
  have hQC:IsQCAnalytic T.φ β:=by
    convert hβ using 1
    funext z
    exact T.eq z
  have hAllFull:IsPreconnected (⋃i:Fin p,Kp i)ᶜ:=by
    let Lall:PhysicalHoles (univ:Set ℂ) Kp:=⟨hp,isOpen_univ,M.compact,fun _=>subset_univ _,fun i j h=>M.disjoint h⟩
    have he:(⋃i,Kp i)ᶜ=physicalDomain univ Kp:=by ext z;simp[physicalDomain]
    rw[he]
    exact physical_domain_preconnected Lall (convex_univ.isSimplyConnected univ_nonempty) M.connected M.full M.nontriv
  obtain ⟨L,P,h,H,ψ,θ,m,arcs,C,A',mark,row,forward,Ex,hExt,hUE,hOut,hLower,hRep,hRev,hMass,
    hSrc,hTgt,hLw,hComp,hDistinct,hPos,hDist,hJoint,hSum⟩:=
    actual_pseudo_complete_measured_diagram_at_radius_QR_joint_rows hd hp Src M hQC T.fix T.compact T.source
      T.smooth T.eq T.off hε0 hε1 T.derivative hΛ2 hΛ105 R hR hKR hCR hPre
  have hR0:0<2*R:=by linarith
  obtain ⟨hReg,hRoundD,hRoundM,hRoundF⟩:=actual_round_host_trace hR0
  have hVJ:TauCeti.IsJordanDomain V:=TauCeti.isJordanDomain_ball 0 hR0
  have hHeight:ν≤h (some (phase 0)):=
    hWidth hp Src T hA0 hLink hDis hε0 hCap L hVJ hReg hPre hQC
      (roundTrace (2*R)) hRoundD hRoundM hRoundF H hExt hUE Ex C A' mark row forward
      hDistinct hRep hRev hPos hDist (fun i=>(hMass i).2) hSrc hTgt hLw hLower hComp hSum hJoint hOut
  exact ⟨P,h,H,ψ,θ,hExt,hUE,Ex,hAllFull,hHeight⟩


/-- The near-class correction theorem produces precisely this
round radius 8. Fix the equality of radii BEFORE consuming the
existential marked data, so every dependent diagram has the
literal domain expected by physical funnel recovery. -/
theorem actual_uniform_corrected_cycle_measured_height_linked_eight (d:ℕ)(hd:2≤d):
    ∃ν:ℝ,0<ν∧
    ∀{p:ℕ}[NeZero p](hp:2≤p){c Z acenter:ℂ}
      (Src:AdmissibleSource d p c){K:Set ℂ}{b ε:ℝ}
      (T:ActualCycle d p c Src Z K b ε)
      (hA0:(0:ℂ)∈(fun z:ℂ=>Z*z) ''K)
      (hLink:∀W:Set ℂ,IsOpen W→(fun z:ℂ=>Z*z) ''K⊆W→Linked d p c W acenter)
      (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint
        (closure (CenterPrimitiveHull.U d acenter i)) (closure (CenterPrimitiveHull.U d acenter j)))(hε0:0≤ε)(hCap:ε≤correctionCap d)
      (hKR:∀i:Fin p,correctedPhase T i⊆closedBall (0:ℂ) 4)
      (hCR:T.C⊆closedBall (0:ℂ) 4)
      (hPre:(criticalIter d c∘T.φ)⁻¹'ball (0:ℂ) 8⊆ball 0 8),
      let V:=ball (0:ℂ) 8
      let Kp:=correctedPhase T
      ∃(P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys (physicalDomain V Kp) (physicalF V Kp) P h)
      (ψ θ:Fin p→ℂ→ℂ),
        (∀i,ExteriorPair (Kp i) (ψ i) (θ i))∧
        (∀i,UniversalEnd (physicalDomain V Kp) (𝓝ˢ (Kp i)) (θ i) (P (some i)) (h (some i)))∧
        EndExhaustion (U:=V) (K:=Kp) P h∧
        IsPreconnected (⋃i:Fin p,Kp i)ᶜ∧ν≤h (some ⟨0,by omega⟩):=by
  obtain ⟨ν,hν,hH⟩:=actual_uniform_corrected_cycle_measured_height_linked d hd
  refine ⟨ν,hν,?_⟩
  intro p _ hp c Z acenter Src K b ε T hA0 hLink hDis hε0 hCap hKR hCR hPre V Kp
  have he:(2:ℝ)*4=8:=by norm_num
  have hPhase:(phase (0:ZMod p))=(⟨0,by omega⟩:Fin p):=by
    apply Fin.ext
    rw[phase_val,ZMod.val_zero]
  have h:=hH hp Src T hA0 hLink hDis hε0 hCap 4 (by norm_num) hKR hCR (by simpa only[he] using hPre)
  simpa only[he,hPhase] using h

end GeneralMultibrot.ActualPrimitiveUniformGenuineLinkedCycleMeasuredHeight
