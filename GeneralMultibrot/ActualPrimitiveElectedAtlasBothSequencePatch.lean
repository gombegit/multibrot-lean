/- The complete selected finite boundary atlas local patch adapter.
Both hSelectSeq and hTransSeq are constructed using the same actual
Good charts, selected marked regular boundary frames, common recovered
frame and literal physical scalar packets. The only inputs from the
global heterogeneous weighted census are candidate membership and
STRICT root order. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveSelectedPhysicalLabelSequence
public import GeneralMultibrot.ActualPrimitiveSelectedPhysicalFrontierSequence
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalStrictPatchBudget
public import GeneralMultibrot.ActualPrimitiveCommonDegreeRobustPerturbationAtlas
public import GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open scoped Classical
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveSelectedPhysicalLabelSequence
open GeneralMultibrot.ActualPrimitiveSelectedPhysicalFrontierSequence
open GeneralMultibrot.ActualPrimitiveElectedPhysicalStrictPatchBudget
open GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
open GeneralMultibrot.ActualPrimitiveCopyCorridorFitStrictEligible
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveLinkedPaths (Linked)
namespace GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
set_option maxHeartbeats 10000000

theorem actual_elected_atlas_both_sequence_patch
    {d:ℕ}(hd:2≤d){S:Type*}{y:ℂ}(hy:y∈frontier (multibrotSet d))(hy0:y≠0)
    {b B C ρ floor Δ ξ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    (hΔ:1≤Δ)(hξ:0<ξ)(R: PerturbationRoom (d:=d) b B ρ Δ ξ)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)(hBY:frontier (multibrotSet d)⊆Y)
    (hClass:∀v∈Y,v∈frontier (multibrotSet d)∨∃u:ℂ,criticalIter d v u=u∧‖(d:ℂ)*u^(d-1)‖<1)
    (hHybrid:CorridorHybridFactory d b B C ρ Δ ξ)
    {η:ℝ}(hη:0<η)
    (A:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Nonempty (RobustReverseBoundaryScalarDatum X.toCopyCorridorRoomChart Δ ξ)})
    (hAtlas:∀F:CorridorFrame d Y b B C ρ,dist F.a y<η→∃X∈A,JetCorridorFits F.L X.val)
    (hRecover:(∀ (hy:y∈Y) {G₀ G:ℂ→ℂ}{K₀ U₀:Set ℂ}(X:ModelChart G₀ K₀ U₀)
    {Lcap:ℝ}{Up:Set ℂ}(hUp:IsOpen Up)(hG:ContinuousOn G Up)
    (h0:(0:ℂ)∈Up)(hβ:G 0≠0)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hK0:(0:ℂ)∈K)(hK1:(1:ℂ)∈K)
    (hKUp:((fun z:ℂ=>G 0*z) ''K)⊆Up)(hKQ:MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.Q)
    {O:Set ℂ}(hO:IsOpen O)(hKO:((fun z:ℂ=>G 0*z) ''K)⊆O)(hOUp:O⊆Up)
    (H:ℂ≃ₜℂ)(β:BeltramiCoeff)(hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hHImg:H ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d y)
    (hConj:∀z∈O,H (G z)=criticalIter d y (H z))
    (hAE:∀ᵐ z:ℂ,z∈((fun z:ℂ=>G 0*z) ''K)→DifferentiableAt ℂ H z)
    {n:ℕ→ℕ}(hp:∀j,3≤n j+1){c σ a:ℕ→ℂ}
    (hσ:∀j,σ j^(d-1)=(d:ℂ)^(n j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=n j+1) hd (a j)))
    (hc:∀j,c j∈closure (X.openClass d (n j+1) (coeffScale d (n j) (σ j)) Lcap Up (a j)))
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Up),
    ∃Z∈A,∃s:ℕ→ℕ,Tendsto s atTop atTop∧∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧
      ∃F:CorridorFrame d Y b B C ρ,
        F.a=y∧fill F.L=(fun z:ℂ=>G 0*z) ''K∧
        EqOn F.P G (F.L.U∩Up)∧F.J=H∧
        JetCorridorFits F.L Z.val∧
        TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j))) F.P l F.L.U∧
      ∀ᶠ j in l,c (s j)∈Z.val.model.openClass d (n (s j)+1) (coeffScale d (n (s j)) (σ (s j)))
        Z.val.cap Z.val.Up (a (s j))∧jetError Z.val (actualReturn d (n (s j)) (σ (s j)) (c (s j)))<1))
    (n:S→ℕ)(hp:∀u,3≤n u+1)(σ a:S→ℂ)
    (hσ:∀u,(σ u)^(d-1)=(d:ℂ)^(n u))
    (Copy:∀u,PrimitiveCopyMember (p:=n u+1) hd (a u))
    (L:S→ℝ)(hCap:∀u,∀X∈A,X.val.cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (Disk:∀u,DiskCoordinates (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)) (a u))
    (hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)))
    (hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (T:S→Type*)(label:∀u,T u→ℂ)(point:∀u,T u→ℂ)
    (hPointM:∀u z,point u z∈multibrotSet d)
    (hPointU:∀u z,point u z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))
    (hFrame:∀u (z:T u),∃F:CorridorFrame d Y b B C ρ,∃R':MarkedReturnData d (n u+1) (point u z),
      let α:=(scalePolynomial d (n u) (σ u)).eval (point u z)
      α≠0∧F.P=actualReturn d (n u) (σ u) (point u z)∧F.a=label u z∧
      F.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧
      fill F.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧R'.L.V⊆ball (0:ℂ) 8∧
      (∀i,0 < i → i<n u+1→Disjoint ((criticalIter d (point u z))^[i] ''R'.L.U) R'.L.V)∧
      (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n u+1) (point u z) U (a u))):
    let I:Type:={X // X∈A}
    let X:I→JetChart d hd:=fun i=>i.val.val
    ∃D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ,
    ∃P:∀u i,PhysicalScalarPacket (n:=n u) (X i) (D i).datum (σ u) (a u) (L u) Y,
      ∀(Cand:S→Finset ℂ)(m:ℕ),
      (∀u z,z∈Cand u→z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))→
      (∀u,(Cand u).card≤m)→
      (∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
        (P u i).Ψ z=0→z∈Cand u)→
      (∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
        (P u i).Ψ z=0→∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m)→
    ∃V:Set ℂ,IsOpen V∧y∈V∧∀u,
      ∃C':Finset ℂ,C'.card≤m∧(∀z∈C',z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))∧
      ∀z:T u,label u z∈V→∃v∈C',‖φ ((Disk u).ψ v) ((Disk u).ψ (point u z))‖≤1/2:=by
  classical
  let I:Type:={X // X∈A}
  let X:I→JetChart d hd:=fun i=>i.val.val
  let D(i:I):RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ:=
    Classical.choice i.val.property.2.2
  have hX(i:I):(X i).a=y:=i.val.property.1
  have hCap'(u:S)(i:I):(X i).cap/2<L u:=hCap u i.val i.property
  let P(u:S)(i:I):PhysicalScalarPacket (n:=n u) (X i) (D i).datum (σ u) (a u) (L u) Y:=
    Classical.choice (actual_elected_physical_scalar_packet hd (hp u) (X i) (D i) hFactory hHybrid
      (σ u) (a u) (hσ u) (Copy u) (hCap' u i) (ha u) (hU u)
      ((hX i).symm ▸ hBY hy) hYM)
  refine ⟨D,P,?_⟩
  intro Cand m hCandU hCandCard hCand hStrict
  have hEntry:∀u (z:T u),dist (label u z) y<η→∃i:I,
      ∃F:CorridorFrame d Y b B C ρ,F.a=label u z∧F.P=actualReturn d (n u) (σ u) (point u z)∧
      JetCorridorFits F.L (X i)∧point u z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u):=by
    intro u z hz
    obtain ⟨F,R',hScale,hFP,hFL,hImg,hFill,hRoom,hPhase,hLink⟩:=hFrame u z
    obtain ⟨j,hj,hFit⟩:=hAtlas F (hFL.symm ▸ hz)
    let i:I:=⟨j,hj⟩
    have hc4:‖point u z‖<4:=(mem_closedBall_zero_iff.1
      (multibrotSet_subset_closedBall hd (hPointM u z))).trans_lt (by norm_num)
    obtain ⟨hOO,_,_⟩:=actual_frame_jet_fit_is_physical_eligible hd (hp u) hYM hc4
      (hPointU u z) hScale R' hRoom hPhase hLink F hFP hImg hFill (X i) hFit
    exact ⟨i,F,hFL,hFP,hFit,hOO⟩
  have hSelect:=actual_selected_physical_label_sequence hd X hy0 hX
    hΔ hξ (fun i=>(D i).datum) (fun i=>(D i).reverse) hY hYM hClass hb hB hC hρ hρ1 (hHybrid hYM)
    n σ a L hp hσ hCap' ha hU (fun u i=>(P u i).q)
    (fun u i c hc=>(P u i).eqReturn c ((P u i).room hc))
    (fun u i=>(P u i).Ψ) (fun u i=>(P u i).literal) T label point hη hEntry
  have hPow:Continuous (fun r:ℝ=>r^d):=continuous_id.pow d
  have hrPow:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),ρ<r^d:=
    (hPow.continuousAt.eventually (Ioi_mem_nhds (show ρ<(1:ℝ)^d by simpa using hρ1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hρr⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1))).and hrPow).exists
  have hTrans:=actual_selected_physical_frontier_sequence hd X hy hy0 hX D
    (r:=r) (Y:=Y) (b:=b) (B:=B) (C:=C) (ρ:=ρ) (ρ₀:=R.ρ₀) (s:=R.σ) (b₀:=R.b₀) (M₀:=R.M₀)
    hr.1 hr.2 hρ hρr hρ1 R.rhoNonneg R.sigmaHalf R.sigmaLt R.rhoSmall R.bPos R.MPos
    (fun L hCut _ hSrc hTar=>R.compactFrame L hCut hSrc hTar) (R.resew ((isClosed_multibrotSet d).frontier_subset hy))
    n σ a L hp hσ hCap' ha hU Copy
    (fun u i=>(P u i).q) (fun u i=>(P u i).W) (fun u i=>(P u i).openW) (fun u i=>(P u i).room)
    (fun u i=>(P u i).eqReturn) (fun u i=>(P u i).Ψ) (fun u i=>(P u i).literal)
    (by
      intro i u c G hG hβ K O H β hK hKc hKf hKn hK0 hK1 hKUp hKQ hO hKO hOUp hH hH0 hMap hConj hAE hc hConv
      have h0:(0:ℂ)∈(X i).Up:=(X i).Wsub (subset_closure ((X i).model.HW (subset_closure (X i).model.zero)))
      obtain ⟨j,hj,t,ht,l,hl,F,hFL,hFill,hEq,hJ,hFit,hConvP,hEnter⟩:=hRecover
        (hBY hy) (X i).model (X i).Upopen hG.continuousOn h0 hβ hK hKc hKf hKn hK0 hK1 hKUp hKQ
        hO hKO hOUp H β hH hH0 ((hX i) ▸ hMap) ((hX i) ▸ hConj) hAE
        (fun k=>hp (u k)) (fun k=>hσ (u k)) (Eventually.of_forall fun k=>⟨Copy (u k)⟩) hc hConv
      exact ⟨⟨j,hj⟩,t,ht,l,hl,F,hFL.trans (hX i).symm,hFill,hEq,hJ,hFit,hConvP,hEnter⟩)
  exact actual_elected_physical_strict_patch_budget hd X D n hp σ a Copy L hCap' ha Disk hU
    P Cand m hCandU hCandCard hCand hStrict T label point y hTrans hSelect

end GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
