/- Heterogeneous finite atlas of true parameter charts: a chart may
be a robust nonzero jet chart or the genuine zero-model room chart.
The eligible graph counts each physical parameter/label pair once.
Its strict-margin representative is always an actual member of the
same finite union, before any scalar germ or multiplicity is chosen. -/
module
public import GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
public import GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCopyChartDomainContainment
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
set_option maxHeartbeats 5000000

structure RoomEntry where
  G:ℂ→ℂ
  K:Set ℂ
  U:Set ℂ
  X:ModelChart G K U
  Up:Set ℂ
  cap:ℝ
  upCompact:IsCompact (closure Up)
  upZero:(0:ℂ)∈closure Up

def ofJetChart {d:ℕ}{hd:2≤d}(X:JetChart d hd):RoomEntry:=
  ⟨X.G,(fun z:ℂ=>X.G 0*z) ''X.K,X.N,X.model,X.Up,X.cap,X.Upcompact,
    subset_closure (X.Wsub (subset_closure (X.model.HW (subset_closure X.model.zero))))⟩

def roomOO (d n:ℕ)(X:RoomEntry)(σ a:ℂ)(L:ℝ):Set ℂ:=
  X.X.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a∩
  domain (normalizedCriticalPolynomial d n σ) L a

def roomGraph (d n:ℕ)(X:RoomEntry)(σ a:ℂ)(L:ℝ)(Y:Set ℂ):Set (ℂ × ℂ):=
    ActualEligibleGraph (d:=d) (n:=n) X.X σ X.cap X.Up a Y ∩
    Prod.fst ⁻¹' closure (roomOO d n X σ a L)

def roomAtlasGraph (d n:ℕ){I:Type*}(S:I→RoomEntry)(σ a:ℂ)(L:ℝ)(Y:Set ℂ):Set (ℂ × ℂ):=
    ⋃i,roomGraph d n (S i) σ a L Y

theorem actual_roomOO_closure_component {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (X:RoomEntry)(σ a:ℂ){L:ℝ}(hCap:X.cap/2<L)
    (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L):
    closure (roomOO d n X σ a L)⊆domain (normalizedCriticalPolynomial d n σ) L a:=by
  let S:=X.X.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a
  have hH:closure S⊆(normalizedCriticalPolynomial d n σ).eval ⁻¹' ball 0 L:=by
    intro c hc
    exact mem_ball_zero_iff.2 ((actual_copy_closed_OO_parameter_value_cap hd hp X.X σ X.upZero a c hc).trans_lt hCap)
  exact actual_closure_inter_component_subset (mem_ball_zero_iff.2 ha) hH

theorem actual_heterogeneous_room_atlas_union {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {I:Type*}[Finite I](S:I→RoomEntry)
    {b B C ρ:ℝ}(hFactory:CopyLinkedFrameFactory hd b B C ρ)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (hCover:∀T:CorridorFrame d Y b B C ρ,∃i,ModelRoomFits T.L (S i).X (S i).Up (S i).cap)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    (L:ℝ)(hCap:∀i,(S i).cap/2<L)
    (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L):
    IsCompact (roomAtlasGraph d n S σ a L Y)∧
    ∀c y,(c,y)∈roomAtlasGraph d n S σ a L Y→
      ∃i,c∈roomOO d n (S i) σ a L∧
        (c,y)∈ActualEligibleGraph (d:=d) (n:=n) (S i).X σ (S i).cap (S i).Up a Y:=by
  constructor
  · apply isCompact_iUnion
    intro i
    exact (actual_copy_eligible_graph_compact hd hp (S i).X σ hσ (S i).cap (S i).Up a Copy hY hYM hClass).inter_right
      (isClosed_closure.preimage continuous_fst)
  · intro c y hΓ
    obtain ⟨i,hi⟩:=mem_iUnion.1 hΓ
    have hUmem:c∈domain (normalizedCriticalPolynomial d n σ) L a:=
      actual_roomOO_closure_component hd hp (S i) σ a (hCap i) ha hi.2
    obtain ⟨hy,hcOld,Wc,R,hRU,hRV,hM,hSep,hLink,J,β,hJ,hJ0,hMap,U,hOp,hKU,hConj,hAE⟩:=hi.1
    obtain ⟨T,R',hSc,hPoly,hLabel,hFU,hFV,hFill,hSame,hRoom,hPhase,hLink'⟩:=
      hFactory (Ymodel:=Y) (by omega:2≤n+1) hσ hM R hSep hLink Copy hy J β hJ hJ0 hMap hOp hKU hConj hAE
    obtain ⟨k,hFit⟩:=hCover T
    have hc4:‖c‖<4:=(mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hM)).trans_lt (by norm_num)
    obtain ⟨hOO,hGraph⟩:=actual_generic_model_room_frame_fit_strict_eligible hd hp hYM hc4 hSc R'
      hRoom hPhase hLink' T hPoly hFU hFill (S k).X (S k).Up (S k).cap hFit
    exact ⟨k,⟨hOO,hUmem⟩,by rw[←show T.a=y from hLabel];exact hGraph⟩

end GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
