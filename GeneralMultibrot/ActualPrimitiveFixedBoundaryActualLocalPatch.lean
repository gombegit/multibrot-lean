/- The complete selected finite boundary atlas local patch adapter.
Both hSelectSeq and hTransSeq are constructed using the same actual
Good charts, selected marked regular boundary frames, common recovered
frame and literal physical scalar packets. The only inputs from the
global heterogeneous weighted census are candidate membership and
STRICT root order. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveUniversalSampleCapElection
public import GeneralMultibrot.ActualPrimitiveElectedAtlasCensusInputs
public import GeneralMultibrot.ActualPrimitiveRegularMarkedPhysicalFrameSamples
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
open GeneralMultibrot.ActualPrimitiveUniversalRegularPhysicalSamples
open GeneralMultibrot.ActualPrimitiveUniversalSampleCapElection
open GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
open GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
open GeneralMultibrot.ActualPrimitiveElectedAtlasCensusInputs
open GeneralMultibrot.ActualPrimitiveRegularMarkedPhysicalFrameSamples
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
open GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches
open GeneralMultibrot.ActualPrimitiveCenterRadius
open scoped BigOperators
open GeneralMultibrot.ActualPrimitiveLinkedPaths (Linked)
namespace GeneralMultibrot.ActualPrimitiveFixedBoundaryActualLocalPatch
set_option maxHeartbeats 10000000

theorem actual_fixed_boundary_actual_local_patch
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))(hy0:y≠0)
    {b B C ρ floor Δ ξ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    (hΔ:1≤Δ)(hξ:0<ξ)(R:PerturbationRoom (d:=d) b B ρ Δ ξ)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)(hBY:frontier (multibrotSet d)⊆Y)
    (hClass:∀v∈Y,v∈frontier (multibrotSet d)∨∃u:ℂ,criticalIter d v u=u∧‖(d:ℂ)*u^(d-1)‖<1)
    (hHybrid:CorridorHybridFactory d b B C ρ Δ ξ)
    (hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (hMarked:(∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ y:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y (n+1)‖)
      {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(n+1))=phaseAngle A)
      (M:GlobalMarkedModel (y:=y) hd R A)(hM:M.a∈Ymodel),
      ∃T:CorridorFrame d Ymodel b B C ρ,∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=M.a∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a)))
    {η:ℝ}(hη:0<η)
    (S:Finset RoomEntry)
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
    (hCensus:
      let I:Type:={X // X∈A}
      let X:I→JetChart d hd:=fun i=>i.val.val
      let rooms:=adjoinedRooms S A Subtype.val
      let G (n:ℕ)(σ a:ℂ)(L:ℝ):=modelFirstGraph (roomAtlasGraph d n (fun j:↥rooms=>j.val) σ a L Y) Y
      let y':Y:=⟨y,hBY hy⟩
      ∀{n:ℕ}(hp:3≤n+1)(σ a:ℂ)(hs:σ^(d-1)=(d:ℂ)^n)(ha:IsCenter d a (n+1))
        (Copy:PrimitiveCopyMember (p:=n+1) hd a)
        (L:ℝ)(hCap:∀j:↥rooms,j.val.cap/2<L)
        (haL:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
        (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
        (D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ)
        (P:∀i,PhysicalScalarPacket (n:=n) (X i) (D i).datum σ a L Y),
        ∃m:Y→ℂ→ℕ,
          (Fiber (G n σ a L) y').Finite∧(Fiber (G n σ a L) y').ncard≤(d-1)^2∧
          (∑ᶠ c∈Fiber (G n σ a L) y',m y' c)≤(d-1)^2∧
          ∀i z,z∈physicalOO (n:=n) (X i) σ a L→(P i).Ψ z=0→
            analyticOrderAt (P i).Ψ z=m y' z):
    ∃V:Set ℂ,∃m:ℕ,∃Lmin:ℝ,IsOpen V∧y∈V∧∀L≥Lmin,AllActualRegularPatches hd L V m:=by
  classical
  obtain ⟨L₀,hL₀,hDomain⟩:=actual_regular_physical_sample_domain hd
  obtain ⟨Lmin,hLmin,hRoomCap,hACap⟩:=actual_finite_room_cap_election S A Subtype.val L₀
  let U:=RegularPhysicalSample hd Lmin
  let n:U→ℕ:=fun u=>u.n
  let σ:U→ℂ:=fun u=>u.σ
  let a:U→ℂ:=fun u=>u.H.center
  let L:U→ℝ:=fun u=>u.L
  let T:U→Type:=fun u=>u.T
  let labels:∀u,T u→ℂ:=fun u=>u.label
  let point:∀u,T u→ℂ:=fun u=>u.point
  have hp:∀u,3≤n u+1:=fun u=>u.hp
  have hs:∀u,(σ u)^(d-1)=(d:ℂ)^(n u):=fun u=>u.hs
  let Copy:∀u,PrimitiveCopyMember (p:=n u+1) hd (a u):=fun u=>u.Copy
  let rooms:=adjoinedRooms S A Subtype.val
  have hCap:∀u,∀X∈A,X.val.cap/2<L u:=fun u X hX=>(hACap X hX).trans_le u.hL
  have hRoom:∀u (j:↥rooms),j.val.cap/2<L u:=fun u j=>(hRoomCap j.val j.property).trans_le u.hL
  have hGeom(u:U):=hDomain (show 2≤u.n+1 by have:=u.hp;omega) u.H u.hs u.Copy (hLmin.trans u.hL)
  have ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u:=fun u=>(hGeom u).2.2.1
  have hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)):=fun u=>(hGeom u).1
  have hPointM:∀u z,point u z∈multibrotSet d:=fun u z=>(hGeom u).2.2.2.2.1 z.property.1
  have hPointU:∀u z,point u z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u):=
    fun u z=>(hGeom u).2.2.2.2.2 z.property.1
  have hFrame:=actual_regular_marked_physical_frame_samples hd hMarked n
    (fun u=>show 2≤n u+1 from (show 2≤3 by omega).trans (hp u)) σ a hs Copy T point hPointM
    (fun u z=>u.labels z) hBY
  obtain ⟨D,P,hPatch⟩:=actual_elected_atlas_both_sequence_patch hd hy hy0 hb hB hC hρ hρ1 hΔ hξ R
    hY hYM hBY hClass hHybrid hη A hAtlas hRecover n hp σ a hs Copy L hCap ha (fun u=>u.Disk) hU
    hFactory T labels point hPointM hPointU hFrame
  let I:Type:={X // X∈A}
  let X:I→JetChart d hd:=fun i=>i.val.val
  let y':Y:=⟨y,hBY hy⟩
  have hC(u:U):=hCensus (hp u) (σ u) (a u) (hs u) u.H.center_exact (Copy u) (L u) (hRoom u)
    (ha u) (hU u) D (P u)
  choose m hFin hCard hSum hWeight using hC
  have hGraph:∀u i,chartGraph (n:=n u) (X i) (σ u) (a u) (L u) Y⊆
      roomAtlasGraph d (n u) (fun j:↥rooms=>j.val) (σ u) (a u) (L u) Y:=
    fun u i=>actual_adjoined_jet_chart_graph_subset S A Subtype.val i.property (σ u) (a u) (L u) Y
  obtain ⟨Cand,hCandU,hCandCard,hCand,hStrict⟩:=actual_elected_atlas_census_inputs hd X D
    (fun j:↥rooms=>j.val) y' (fun i=>i.val.property.1) n hp σ a L hRoom ha P hGraph m
    hFin hCard hSum hWeight
  obtain ⟨V,hVo,hyV,hVP⟩:=hPatch Cand ((d-1)^2) hCandU hCandCard hCand hStrict
  exact actual_universal_regular_samples_to_all_patches hd hVo hyV hVP

end GeneralMultibrot.ActualPrimitiveFixedBoundaryActualLocalPatch
