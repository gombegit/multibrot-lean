/- Additive literal full-global-monodromy Base variant. The RawMeasuredSegments fields in the pinned old and Full source are identical; no geometry is changed. This wrapper is SOURCE-ONLY until the actual Full retention/center cone is restored. -/
/- Literal final RawMeasuredSegments constructor on the actual Kahn
center sphere and genuine full-area flow. The projected/class metric
fields come from the *same* joint retained physical registration.
The remaining geometric inputs are the actual PhysicalSegments
realization, forward orientation selection and same-walk compact
block classes; no upper retention or desired metric bound assumed.
This final source remains unverified until the restored center /
retention actual dependency cone is available. -/
module
public import GeneralMultibrot.ActualPrimitiveRawProjectFieldFull
public import GeneralMultibrot.ActualPrimitiveJointRetainedRegistry
public import GeneralMultibrot.ActualPrimitiveRawFlowMap
@[expose] public section
noncomputable section
open Set Function Topology MeasureTheory ENNReal
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveAlignedGraph
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.CenterPrimitivePhysicalMarking
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveWalkRetentionFull
open GeneralMultibrot.PrimitiveSphereHorizontal (Sph inc)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitiveRawFlowMap
open GeneralMultibrot.ActualPrimitiveCenterSphereClasses GeneralMultibrot.ActualPrimitiveRawProjectFieldFull
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk)
namespace GeneralMultibrot.ActualPrimitiveRawMeasuredFromFamilyFull
set_option maxHeartbeats 5000000
variable {d p:ℕ}[NeZero p]{c:ℂ}(hd:2≤d)(hc:IsCenter d c p)(C:MarkedCoordinates d p c)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))(hp:2≤p)
variable {τ D:ℕ}{κ w Wout Cerr:ℝ}(B:GeneralMultibrot.PrimitiveWalkLossFull.Base p τ D κ w Wout Cerr)
variable {N:ℕ}(A:PhysicalSegments (d:=d) (c:=c) B.toArcs B.Leaf N)(Ret:Set B.Leaf)
variable {G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower (criticalIter d c) K}{Q:PartTower G L}
variable (M:MarkedParts (criticalIter d c) G K L P Q)(V:Set ℂ)
variable (hK:K=GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p c)(hF:IsProperMap (criticalIter d c))(hG:Continuous G)
variable (mark:B.Arc→C(unitInterval,ℂ))(seg:ℕ→B.Leaf→ℕ→C(unitInterval,ℂ))
variable (Bgeo:BaseGeometry M V B.X mark)
variable (hMark:∀α,A.mark α=inc.comp (mark α))
variable (hSeg:∀t≤N,∀l∈Ret,∀n<A.tlen t l,A.tseg t l n=inc.comp (seg t l n))
variable (forward:B.Arc→Bool)(hRev:∀α,forward (B.rev α)=!(forward α))(hForward:∀l∈Ret,forward (A.arc l)=true)
variable (hSame:∀t≤N,∀l∈Ret,∀l'∈Ret,B.walk l'=B.walk l→A.tlen t l'=A.tlen t l∧
  ∀n<A.tlen t l,Hom (preDiskUnion d p c t) (seg t l' n) (seg t l n))
variable (leaf:B.Leaf→ℝ→ℂ)(Utop:Set ℂ)(Raw:RawFamily M V κ Utop N Ret A.tlen seg leaf)
variable (q:B.UN→ℂ)(hq:Measurable q)(hAN:Measure.map q B.AN≤volume)
variable (hSmooth:∀l,DifferentiableOn ℝ (leaf l) (Ioo (0:ℝ) 1))
variable (hPos:∀(l:B.Leaf)(y:ℝ),y∈Ioo (0:ℝ) 1→leaf l y∈Utop→q (B.flow.pos (l,y))=leaf l y)
variable (hVel:∀(l:B.Leaf)(y:ℝ),y∈Ioo (0:ℝ) 1→leaf l y∈Utop→B.flow.speed (l,y)=‖deriv (leaf l) y‖ₑ)
include Raw Bgeo hK hF hG hMark hSeg hRev hForward hSame hq hAN hSmooth hPos hVel in
theorem actual_raw_measured_from_physical_family:
    Nonempty (RawMeasuredSegments B (actual_segment_alignment hd hc C hDis hp A) Ret):=by
  obtain ⟨Reg,Fam,hRaw,hTime⟩:=actual_joint_retained_registry M V κ Utop N Ret A.tlen seg leaf Raw
  have hK0:K=preDiskUnion d p c 0:=by rw [preDiskUnion_eq hd hc C 0];simpa [hK]
  let F₀:GeneralMultibrot.FoliatedRectangleFlow.Flow B.μ B.AN (ENNReal.ofReal κ):=
    ⟨B.flow.pos,B.flow.speed,B.flow.pos_meas,B.flow.speed_meas,B.flow.area_le⟩
  let Fp:=physicalFlow F₀ q hq
  have hTest:=actual_same_retained_metric_test Fam Fp hAN hSmooth hPos hVel
  refine ⟨{
    arc_or:=?_
    tpiece:=Fam.piece
    tpiece_meas:=Fam.piece_meas
    tpiece_sub:=Fam.piece_sub
    tpiece_disj:=Fam.piece_disj
    W:=Reg.weight
    W_nonneg:=Reg.weight_nonneg
    same:=?_
    project:=actual_raw_project_field hd hc C hDis hp B A Ret M V hK0 hF hG mark seg Bgeo Reg hMark hSeg
    test:=?_ }⟩
  · intro l hl l' hl' h
    have h':forward (A.arc l')=forward (B.rev (A.arc l)):=congrArg forward h
    rw [hForward l' hl',hRev,hForward l hl] at h'
    contradiction
  · intro t ht l hl l' hl' hw
    obtain ⟨he,hH⟩:=hSame t ht l hl l' hl' hw
    refine ⟨he,fun n hn=>?_⟩
    have hN':n<A.tlen t l':=he.symm ▸ hn
    change Hom ((centerSys hd hc C hDis hp).Fl t) (A.tseg t l' n) (A.tseg t l n)
    rw [hSeg t ht l' hl' n hN',hSeg t ht l hl n hn]
    exact actual_plane_to_sphere_class hd hc C hDis hp t _ _ (hH n hn)
  · intro t ht l hl n hn
    obtain ⟨ρ,hρ,hArea,hT⟩:=hTest t ht l hl n hn
    refine ⟨ρ∘q,hρ.comp hq,?_,?_⟩
    · rw [actual_physical_metric_area q hq ρ hρ]
      exact hArea
    · intro l' hl' n' hn' hHom
      change HomU ((centerSys hd hc C hDis hp).Fl t) (A.tseg t l' n') (A.tseg t l n) at hHom
      rw [hSeg t ht l' hl' n' hn',hSeg t ht l hl n hn] at hHom
      have hP:=actual_sphere_to_plane_class_unoriented hd hc C hDis hp t (seg t l' n') (seg t l n) hHom
      have he:⋃i,disk (Reg.level t ht).E i=preDiskUnion d p c t:=(Reg.level t ht).core_eq.symm.trans (by
        rw [core,Nat.zero_add,hK,←preDiskUnion_eq hd hc C])
      rw [←he] at hP
      exact hT l' hl' n' hn' hP
end GeneralMultibrot.ActualPrimitiveRawMeasuredFromFamilyFull
#print axioms GeneralMultibrot.ActualPrimitiveRawMeasuredFromFamilyFull.actual_raw_measured_from_physical_family
