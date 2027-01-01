/- Corrected finite-horizon actual physical measured Base/LeafExtra preparation. The linked Prior is chosen ONCE before selecting a single k≥prior.bound together with every actual regular-source and QR metric test. The final record preserves the same corrected source, exact old and fine equivalence, and linked coherent tower. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRefiningContours
public import GeneralMultibrot.ActualPrimitivePseudoTrimmedTarget
public import GeneralMultibrot.ActualPrimitivePseudoUniformFineSetup
public import GeneralMultibrot.ActualPrimitivePseudoUniformFineSetupAfter
public import GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement
public import GeneralMultibrot.ActualPrimitiveCoherentRootStep
public import GeneralMultibrot.ActualPrimitiveCoherentMarkTower
public import GeneralMultibrot.ActualPrimitivePseudoChosenFineSource
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredMetrics
public import GeneralMultibrot.ActualPrimitivePseudoPreparedSource
public import GeneralMultibrot.ActualPrimitivePseudoFixedOuter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoRefiningContours GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
open GeneralMultibrot.ActualPrimitivePseudoUniformFineSetup GeneralMultibrot.ActualPrimitivePseudoThinSourceHoles
open GeneralMultibrot.ActualPrimitivePseudoSourceContours GeneralMultibrot.ActualPrimitivePseudoTrimmedTarget
open GeneralMultibrot.ActualPrimitivePseudoChosenFineSource GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoMeasuredMetrics GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
open GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveGapFlowLength GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoAllEndTests GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoBaseSetup
open GeneralMultibrot.ActualPrimitivePseudoCoreParts GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
open GeneralMultibrot.ActualPrimitivePseudoUniformFineSetupAfter GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement
open GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
open GeneralMultibrot.ActualPrimitiveCoherentRootStep GeneralMultibrot.ActualPrimitiveMarkedCollapse
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}

variable (hd:2≤d)(hp:2≤p){U C₀:Set ℂ}{K:Fin p→Set ℂ}
variable (M:CycleData d p c φ C₀)(hφ0:φ 0=0){β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)
variable (hKM:∀i,K i=((criticalIter d c∘φ)^[i.val]) '' C₀)
variable (C:PhysicalHoles U K)(hUb:IsBounded U)(hUs:IsSimplyConnected U)(hReg:interior (closure U)=U)
variable (hO:((criticalIter d c∘φ)^[(τ*p)])⁻¹'U⊆U)(hFd:ContDiff ℝ 1 ((criticalIter d c∘φ)^[(τ*p)]))
variable {Λ:ℝ}(hΛ:0<Λ)(hDer:∀z,((criticalIter d c∘φ)^[(τ*p)]) z∉actualPseudoValues (criticalIter d c∘φ) (τ*p)→∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt ((criticalIter d c∘φ)^[(τ*p)]) (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
variable (Cout:ℝ→ℂ)(hCoutd:∀t,DifferentiableAt ℝ Cout t)(hCoutm:∀t,Cout t∈frontier U)(hCoutf:Cout '' Icc 0 1=frontier U)
variable (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (ψ i) (θ i))
variable (hUEnd:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {κ w Wout Cerr:ℝ}(hκ:Λ≤κ)(hκ1:1≤κ)(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hWt:∀α,A.X α=(b α).wid-2)
    (hB:∀α,(b α).e=some (phase (A.asrc α)))(hB1:∀α,(b α).f=some (phase (A.atgt α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))(hWidth:∀i,w/(d:ℝ)≤A.lw i)
    (hMass:A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j)

variable {acenter:ℂ}
variable (Pc:PartTower (criticalIter d acenter) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p acenter))
variable (Qc:PartTower (criticalIter d c∘φ) (⋃i,K i))
variable (MH:MarkedParts (criticalIter d acenter) (criticalIter d c∘φ)
  (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p acenter) (⋃i,K i) Pc Qc)
variable (hChart:∀t:Fin ((τ*p)+1),∀i:Fin (Pc.P t).n,∃E:ℂ≃ₜℂ,E '' closedBall 0 1=(Pc.P t).E i)
variable (hJoint:∀i,JointEnds (h (a i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ)

variable (linkedTower:GeneralMultibrot.ActualPrimitiveCoherentMarkTower.Tower d (criticalIter d acenter) (criticalIter d c∘φ)
  (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p acenter)ᶜ (⋃i,K i)ᶜ)
variable (hMatchF:∀t z,z∈GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.lev (criticalIter d acenter) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p acenter) t→
  MH.h t z=extend (linkedTower.H t) z)
variable (hPhaseEnd:∀i:Fin p,EndTo (closure (GeneralMultibrot.CenterPrimitiveHull.U d acenter i.val)) (K i) (MH.h 0))
variable (hMatchB:∀t z,z∈GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.lev (criticalIter d c∘φ) (⋃i,K i) t→MH.k t z=extend (linkedTower.H t).symm z)

structure PreparedWithPrior where
  prep:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq
  qold:ℕ
  eold:Fin qold≃(prep.T 0).level (τ*p)
  prior:Prior (τ:=τ) prep.refinement C Pc Qc MH H hExt hUEnd Ex D eold
  after:prior.bound≤prep.chosen
  oldJordan:∀i,TauCeti.IsJordanDomain ((prep.T 0).B i)
  oldDisj:Pairwise (Disjoint on fun i=>closure ((prep.T 0).B i))
  oldInside:∀i,closure ((prep.T 0).B i)⊆U
  oldToFine:Fin qold≃Fin prep.q₀
  oldToFine_eq:∀j,∀x (hx:x∈pseudoOriginalCore (τ:=τ) (eold j)),
    closure (pseudoRefinedDisk (τ:=τ) prep.refinement (eold j) x hx prep.chosen).val=closure (prep.e (oldToFine j)).val
  tower:GeneralMultibrot.ActualPrimitiveCoherentMarkTower.Tower d (criticalIter d acenter) (criticalIter d c∘φ)
    (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p acenter)ᶜ (⋃i,K i)ᶜ
  matchF:∀t z,z∈GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.lev (criticalIter d acenter) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p acenter) t→
    MH.h t z=extend (tower.H t) z
  phaseEnd:∀i:Fin p,EndTo (closure (GeneralMultibrot.CenterPrimitiveHull.U d acenter i.val)) (K i) (MH.h 0)
  matchB:∀t z,z∈GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.lev (criticalIter d c∘φ) (⋃i,K i) t→MH.k t z=extend (tower.H t).symm z

include M C hd hp hφ0 hQC hKM hUb hUs hReg hO hFd hΛ hDer hCoutd hCoutm hCoutf hConn hFull hNon hExt hUEnd Ex hneq hWt hB hB1 hLw hWidth hMass hκ hκ1 hChart hJoint linkedTower hMatchF hPhaseEnd hMatchB in
/-- The actual canonical physical diagram admits a measured retained
Base and its primitive leaf-extra. All fine contours, regular
polynomial source holes, sheet counts, leaf mass, and physical energy
metrics are constructed. The canonical Arc width data are unchanged. -/
theorem actual_pseudo_prepared_with_prior:
    Nonempty (PreparedWithPrior (τ:=τ) (Λ:=Λ) (c:=c) (φ:=φ) hd C H hExt hUEnd Ex D A b hneq Pc Qc MH):=by
  classical
  let y:Fin p→ℝ:=fun i=>h (some i)/4
  have hy(i:Fin p):0<y i∧y i<h (some i)/2:=by dsimp [y];constructor<;>linarith [H.pos (some i)]
  obtain ⟨Tm,Out,hOut,R,hTm,hCsub,hCdis⟩:=actual_pseudo_refining_all_marked_contours M hφ0 hQC hKM C hUb hUs hFull hNon H hExt hUEnd y hy
  let Om:∀k,Outer (Tm k):=fun k=>outerFixed (Out k) U (hOut k)
  letI:Finite ((Tm 0).level (τ*p)):=(Tm 0).actual_level_finite hd (τ*p)
  letI:Fintype ((Tm 0).level (τ*p)):=Fintype.ofFinite _
  let qOld:=Fintype.card ((Tm 0).level (τ*p))
  let Eold:Fin qOld≃(Tm 0).level (τ*p):=(Fintype.equivFin _).symm
  let JP:Prior (τ:=τ) R C Pc Qc MH H hExt hUEnd Ex D Eold:=
    (actual_pseudo_joint_atlas_before_refinement (τ:=τ) R hd C (fun i=>(hTm 0 i).1) Pc Qc MH H hExt hUEnd Ex D Eold
      hConn hFull hNon (fun i=>(hTm 0 i).2.1) (hCdis 0) hUb hUs hChart hJoint).some
  have hOriginal:=actual_all_pseudo_original_end_models (τ:=τ) R hd hp (Om 0)
    (fun i=>(hTm 0 i).2.1) (hCdis 0) (hCsub 0) (fun i=>(hTm 0 i).1) H C hUEnd hΛ hFd hDer
  let DM:∀Y:(Tm 0).level (τ*p),PseudoEndModel (((criticalIter d c∘φ)^[(τ*p)]) ⁻¹' physicalDomain U K) (pseudoOriginalCore Y)
    (P (some (phase ((Tm 0).over Y)))) ((criticalIter d c∘φ)^[(τ*p)]) (h (some (phase ((Tm 0).over Y)))) Λ (((Tm 0).actualTower hd).deg d (τ*p) Y):=fun Y=>(hOriginal Y).some
  obtain ⟨L,Lsmall,hL,l,r,ε,δ,hδ,hδH,hδE,hJ,hFar,hMid,η,hη,hη1,hηCost,O,hOpenSeed,hSeeds,k,hk,hkPrior,hkSmall,hRef⟩:=
    actual_pseudo_uniform_final_fine_setup_after (τ:=τ) R hd C H Ex hΛ A b hneq hWt hB hLw DM y (fun i=>(hy i).1) JP.bound
  let z:Fin p→ℝ:=fun i=>y i/((k:ℝ)+1)
  have hz(i:Fin p):0<z i:=div_pos (hy i).1 (by positivity)
  have hzL(i:Fin p):z i<L.k (some i)/2:=(hkSmall i).trans_le (min_le_left _ _)
  have hzS(i:Fin p):z i<Lsmall.k (some i):=(hkSmall i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzη(i:Fin p):z i<η*h (some i):=(hkSmall i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let r₀:Option (Fin p)→ℝ:=cut z
  have hr₀(i:Option (Fin p)):0≤r₀ i∧r₀ i<L.k i/2:=by cases i with|none=>exact ⟨le_rfl,half_pos (L.pos _)⟩|some i=>exact ⟨(hz i).le,hzL i⟩
  have hrSmall(i:Option (Fin p)):r₀ i<Lsmall.k i:=by cases i with|none=>exact Lsmall.pos _|some i=>exact hzS i
  have hCompact:∀C₀:Set ℂ,IsCompact C₀→C₀⊆physicalDomain U K→∀i,C₀ᶜ∈physicalF U K i:=
    fun _ hC hSub=>actual_pseudo_compact_avoids_ends hC hSub
  have hPhase(i:ZMod p):(Tm k).K i=K (phase i)∧(Tm k).B i=(Tm k).K i∪P (some (phase i)) '' S (z (phase i))∧
      frontier ((Tm k).B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(z (phase i):ℂ)*I)) '' Icc 0 1:=
    ⟨(hTm k i).1,(hTm k i).2.2.1,by simpa [z] using (hTm k i).2.2.2⟩
  have hCloseOld(i:ZMod p):closure ((Tm k).B i)⊆(Tm 0).B i:=by
    have hk':k-1+1=k:=by omega
    rw [←hk']
    exact (R.refine_closed (k-1) i).trans (B_antitone R i (Nat.zero_le _))
  have hLowOld(i:ZMod p):P (some (phase i)) '' S (L.k (some (phase i)))⊆(Tm 0).B i:=by
    have hB0:(Tm 0).B i=(Tm 0).K i∪P (some (phase i)) '' S (y (phase i)):=by simpa using (hTm 0 i).2.2.1
    rw [hB0]
    exact (image_mono (S_mono (hL _).le)).trans subset_union_right
  obtain ⟨E,q₀,e₀,Cs,Ps,hs,Hs,Es,Ls,nQ,Q,hE,hEi,hV,hFr,hVreg,hXY,he,⟨Buf⟩,hQd,hQsrc,hQout⟩:=
    actual_pseudo_chosen_fine_source (τ:=τ) (O:=Om k) (O':=Om 0) (hd:=hd) (hp:=hp)
      (C:=C) (H:=H) (L:=L) (hO:=hO) (hJ:=fun i=>(hTm k i).2.1)
      (hClosed:=hCdis k) (hSub:=hCsub k) (hOeq:=rfl) (hOldK:=R.cores k)
      (hOldB:=hCloseOld) (z:=z) (hz:=fun i=>⟨hz i,hzL i⟩) (hPhase:=hPhase)
      (hFd:=hFd) (hDer:=fun v hv=>by obtain ⟨E,hE,_⟩:=hDer v hv;exact ⟨E,hE⟩)
      (Cout:=Cout) (hCoutd:=hCoutd) (hCoutm:=hCoutm) (hCoutf:=hCoutf)
  obtain ⟨Wdata⟩:=actual_pseudo_certified_measured_walk_data (τ:=τ) (O:=Om k) (hd:=hd) (H:=H) (L:=L) (C:=C) (D:=D) (e:=e₀) (Hₛ:=Hs) (Ex:=Es) (Lₛ:=Ls)
    (hReg:=hReg) (hJ:=fun i=>(hTm k i).2.1) (hClosed:=hCdis k) (hSub:=hCsub k) (hK:=fun i=>(hTm k i).1)
    (hKconn:=hConn) (hKfull:=hFull) (hKnon:=hNon) (Q:=Q) (hQd:=hQd) (hQsrc:=hQsrc) (hQout:=hQout) Buf (Z:=((criticalIter d c∘φ)^[(τ*p)]) ⁻¹' actualPseudoValues (criticalIter d c∘φ) (τ*p))
      (actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega:0<d) (τ*p) ((Set.finite_Icc 1 (τ*p)).image _)) hXY
  let W:=Wdata.data
  let Pr:=literalProj hd H L r₀ (E:=E) e₀ Hs Ls he A b hneq C.openDomain
  have hMarks:=actual_literal_projection_marks hd H L Ex r₀ hr₀ hz hEi hV hFr e₀ Hs Ls he A b hneq C.openDomain hB hB1
  have hCard:=actual_literal_projection_card hd H L Ex r₀ hr₀ hz hEi hV hFr e₀ Hs Ls he A b hneq C.openDomain
    hQC hCloseOld (fun i=>by rw [(hTm k i).1];exact hNon _) hVreg (fun C' hC' i=>hCompact _ (hC'.image continuous_subtype_val) (by rintro _ ⟨x,_,rfl⟩;exact x.property) i) hLowOld hE
  have hSelMetric:=actual_measured_selected_metric (τ:=τ) (O₀:=Om k) (hd:=hd) (hΛ:=hΛ) (C:=C) (H:=H) (L:=L) (Ex:=Ex)
    (r₀:=r₀) (hr₀:=hr₀) (hrPos:=hz) (E:=E) (hE:=hE) (hEi:=hEi) (hV:=hV) (hFr:=hFr) (e₀:=e₀)
    (Hs:=Hs) (Ls:=Ls) (Es:=Es) (he:=he) (A:=A) (b:=b) (hneq:=hneq) (hY:=C.openDomain) (hWt:=hWt)
    (hB1:=hB1) (hCompact:=hCompact) (η:=η) (hη1:=hη1) (hηCost:=hηCost) (hηr:=hzη) (D:=D) (W:=W) (DM:=DM)
    (O:=O) (hO:=fun Y=>(hOpenSeed Y).1) (ε:=ε) (hSeeds:=hSeeds) (hRef:=hRef)
  have hEndMetric:=actual_measured_end_metric (τ:=τ) (O₀:=Om k) (hd:=hd) (hQC:=hQC) (hFd:=hFd) (C:=C) (H:=H) (L:=L) (Lsmall:=Lsmall) (Ex:=Ex)
    (r₀:=r₀) (hr₀:=hr₀) (hrSmall:=hrSmall) (hrZero:=rfl) (hrPos:=hz) (E:=E) (hEi:=hEi) (hFr:=hFr)
    (e₀:=e₀) (Hs:=Hs) (Ls:=Ls) (Es:=Es) (he:=he) (A:=A) (b:=b) (hneq:=hneq) (hY:=C.openDomain)
    (hB:=hB) (hVreg:=hVreg) (hCompact:=hCompact) (D:=D) (W:=W) (DM:=DM) (O:=O) (hO:=fun Y=>(hOpenSeed Y).1)
    (l:=l) (r:=r) (ε:=ε) (δ:=δ) (hδ:=hδ) (hδH:=hδH) (hδE:=hδE) (hJ:=hJ) (hFar:=hFar) (hMiddle:=hMid)
    (hSeeds:=hSeeds) (hRef:=hRef)
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  have hMass':A.horiz-1≤W.μ.real univ:=by rw [hMass,←W.mass];linarith
  have hTarget:∀α,∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (A.X α+3)∧
      ∀β:J→trimmed H L r₀,AdmissibleTarget H L r₀ (E:=E) (b α) β→∀f v:ℝ→ℂ,(∀t:J,f t=(β t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
    intro α
    obtain ⟨Rα⟩:=exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (b α)
    obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_uniform_target_class_metric H L C Ex r₀ hr₀ C.openDomain hCompact hE hEi (b α) Rα η
      (by rw [hB];exact hzη _) (by rw [hB1];exact hzη _) hη1 (hηCost α)
    have heq:A.X α+3=(b α).wid+1:=by rw [hWt];ring
    exact ⟨ρ,hρ,heq.symm ▸ hArea,hTest⟩
  have hWidth':∀i,w/((d:ℝ)*κ)≤A.lw i:=by
    intro i
    have hdR:0<(d:ℝ):=by exact_mod_cast (by omega:0<d)
    exact (div_le_div_of_nonneg_left A.w_pos.le hdR (by nlinarith [hκ1])).trans (hWidth i)
  let Oproof:PseudoFixedOuter (Tm k) U:=⟨(Om k).β,(Om k).qc,(Om k).Uopen,(Om k).Ubounded,(Om k).Uconn,(Om k).Ufull,(Om k).inside⟩
  let Pp:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq:={
    M := Tm k
    O := Oproof
    regularOuter := hReg
    preOuter := hO
    smoothF := hFd
    Λpos := hΛ
    Λle := hκ
    QRder := hDer
    T := Tm
    refinement := R
    chosen := k
    sameFine := rfl
    fineJordan := fun i=>(hTm k i).2.1
    fineDisj := hCdis k
    fineSub := hCsub k
    fineCore := fun i=>(hTm k i).1
    L := L
    r := r₀
    hr := hr₀
    hrPos := hz
    hrZero := rfl
    E := E
    hV := hV
    hFr := hFr
    q₀ := q₀
    e := e₀
    Cs := Cs
    Ps := Ps
    hs := hs
    Hs := Hs
    Ls := Ls
    Es := Es
    he := he
    W := Wdata
    src := fun s α hSel=>(hMarks s α hSel).1
    tgt := fun s α hSel=>(hMarks s α hSel).2
    card := hCard
    mass := hMass'
    width := hWidth'
    end_metric := hEndMetric
    selected_metric := hSelMetric
    target_metric := hTarget }
  obtain ⟨Eref,hEref⟩:=actual_pseudo_refined_equiv (τ:=τ) R hd (fun i=>(hTm 0 i).2.1) (hCdis 0) k
  let ofine:Fin qOld≃Fin q₀:=Eold.trans (Eref.trans e₀.symm)
  have hfine(j:Fin qOld)(x:ℂ)(hx:x∈pseudoOriginalCore (τ:=τ) (Eold j)):
      closure (pseudoRefinedDisk (τ:=τ) R (Eold j) x hx k).val=closure (e₀ (ofine j)).val:=by
    rw[hEref (Eold j) x hx]
    simp only[ofine,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ⟨⟨Pp,qOld,Eold,JP,hkPrior,fun i=>(hTm 0 i).2.1,hCdis 0,hCsub 0,ofine,hfine,linkedTower,hMatchF,hPhaseEnd,hMatchB⟩⟩
end GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
