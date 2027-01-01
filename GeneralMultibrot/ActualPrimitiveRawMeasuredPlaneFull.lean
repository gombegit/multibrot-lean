/- Exact Full RawMeasuredSegments record on the additive genuine plane
SegmentAlign. This uses the actual same RawFamily producer and its
literal compact center markings; all map/project and fixed reference
metric fields are derived. The nonempty retained set permits extending
its physical geometry outside R without affecting any measured test.
SOURCE-ONLY until actual center + Full retention restore. -/
module
public import GeneralMultibrot.ActualPrimitivePlaneAmplificationFull
public import GeneralMultibrot.ActualPrimitiveJointRetainedRegistry
public import GeneralMultibrot.ActualPrimitiveRawFlowMap
@[expose] public section
noncomputable section
open Set Function Topology MeasureTheory ENNReal
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveAlignedGraph
open GeneralMultibrot.CenterPrimitiveKahnSource
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveWalkRetentionFull GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.PrimitiveSphereHorizontal (Sph inc)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitiveRawFlowMap
open GeneralMultibrot.ActualPrimitiveCenterSphereClasses GeneralMultibrot.ActualPrimitivePlaneAlignmentFull
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk)
namespace GeneralMultibrot.ActualPrimitiveRawMeasuredPlaneFull
set_option maxHeartbeats 5000000
variable {d p:ℕ}[NeZero p]{c:ℂ}(hd:2≤d)(hc:IsCenter d c p)(C:MarkedCoordinates d p c)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))(hp:2≤p)
variable {τ D:ℕ}{κ w Wout Cerr:ℝ}(B:PrimitiveWalkLossFull.Base p τ D κ w Wout Cerr)
variable {N:ℕ}(Ret:Set B.Leaf)(A:RetainedPlaneGeometry (d:=d) (c:=c) B.toArcs N Ret)(hRet:Ret.Nonempty)
variable {G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower (criticalIter d c) K}{Q:PartTower G L}
variable (M:MarkedParts (criticalIter d c) G K L P Q)(V:Set ℂ)
variable (hK:K=GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p c)(hF:IsProperMap (criticalIter d c))(hG:Continuous G)
variable (Bgeo:BaseGeometry M V B.X A.mark)
variable (forward:B.Arc→Bool)(hRev:∀α,forward (B.rev α)=!(forward α))(hForward:∀l∈Ret,forward (A.arc l)=true)
variable (hSame:∀t≤N,∀l∈Ret,∀l'∈Ret,B.walk l'=B.walk l→A.len t l'=A.len t l∧
  ∀n<A.len t l,Hom (preDiskUnion d p c t) (A.seg t l' n) (A.seg t l n))
variable (leaf:B.Leaf→ℝ→ℂ)(Utop:Set ℂ)(Raw:RawFamily M V κ Utop N Ret A.len A.seg leaf)
variable (q:B.UN→ℂ)(hq:Measurable q)(hAN:Measure.map q B.AN≤volume)
variable (hSmooth:∀l,DifferentiableOn ℝ (leaf l) (Ioo (0:ℝ) 1))
variable (hPos:∀(l:B.Leaf)(y:ℝ),y∈Ioo (0:ℝ) 1 → leaf l y∈Utop → q (B.flow.pos (l,y))=leaf l y)
variable (hVel:∀(l:B.Leaf)(y:ℝ),y∈Ioo (0:ℝ) 1 → leaf l y∈Utop → B.flow.speed (l,y)=‖deriv (leaf l) y‖ₑ)
include Raw Bgeo hK hF hG hRev hForward hSame hq hAN hSmooth hPos hVel in
theorem actual_raw_measured_plane_full:
    Nonempty (RawMeasuredSegments B (actual_plane_segment_alignment hd hc C hDis hp B.toArcs N Ret A hRet) Ret):=by
  obtain ⟨Reg,Fam,hRaw,hTime⟩:=actual_joint_retained_registry M V κ Utop N Ret A.len A.seg leaf Raw
  let Al:=actual_plane_segment_alignment hd hc C hDis hp B.toArcs N Ret A hRet
  have hLen(t:ℕ)(l:B.Leaf)(hl:l∈Ret):Al.tlen t l=A.len t l:=actual_alignment_len_eq hd hc C hDis hp B.toArcs N Ret A hRet t l hl
  have hSeg(t:ℕ)(l:B.Leaf)(hl:l∈Ret)(n:ℕ):Al.tseg t l n=inc.comp (A.seg t l n):=actual_alignment_seg_eq hd hc C hDis hp B.toArcs N Ret A hRet t l hl n
  have hArc(l:B.Leaf)(hl:l∈Ret):Al.arc l=A.arc l:=by change A.arc (pick Ret hRet l)=A.arc l;rw [pick_of_mem Ret hRet hl]
  have heCore(t:ℕ)(ht:t≤N):⋃i,disk (Reg.level t ht).E i=preDiskUnion d p c t:=(Reg.level t ht).core_eq.symm.trans (by rw [core,Nat.zero_add,hK,←preDiskUnion_eq hd hc C])
  have heBase:⋃i,disk Bgeo.E i=preDiskUnion d p c 0:=Bgeo.core_eq.symm.trans (by rw [core,hK,←preDiskUnion_eq hd hc C])
  let F₀:GeneralMultibrot.FoliatedRectangleFlow.Flow B.μ B.AN (ENNReal.ofReal κ):=
    ⟨B.flow.pos,B.flow.speed,B.flow.pos_meas,B.flow.speed_meas,B.flow.area_le⟩
  let Fp:=physicalFlow F₀ q hq
  have hTest:=actual_same_retained_metric_test Fam Fp hAN hSmooth hPos hVel
  refine ⟨{
    arc_or:=?_
    tpiece:=Fam.piece
    tpiece_meas:=Fam.piece_meas
    tpiece_sub:=Fam.piece_sub
    tpiece_disj:=?_
    W:=Reg.weight
    W_nonneg:=Reg.weight_nonneg
    same:=?_
    project:=?_
    test:=?_ }⟩
  · intro l hl l' hl' h
    rw [hArc l hl,hArc l' hl'] at h
    have h':forward (A.arc l')=forward (B.rev (A.arc l)):=congrArg forward h
    rw [hForward l' hl',hRev,hForward l hl] at h'
    contradiction
  · intro t l n n' hn hn' hne
    by_cases hl:l∈Ret
    · rw [hLen t l hl] at hn hn'
      exact Fam.piece_disj t l n n' hn hn' hne
    · have he:Fam.piece t l n=∅:=by
        classical
        unfold Family.piece
        rw [dif_neg fun h=>hl h.2.1]
      rw [he];simp
  · intro t ht l hl l' hl' hw
    obtain ⟨he,hH⟩:=hSame t ht l hl l' hl' hw
    refine ⟨by rw [hLen t l hl,hLen t l' hl'];exact he,?_⟩
    intro n hn
    rw [hLen t l hl] at hn
    rw [hSeg t l hl n,hSeg t l' hl' n]
    exact actual_plane_to_sphere_class hd hc C hDis hp t _ _ (hH n hn)
  · intro l hl t ht n hn hW
    rw [hLen t l hl] at hn
    rcases actual_registered_family_project B.X A.mark Bgeo hF hG B.κ_ge Reg l hl t ht n hn hW with ⟨α,hC,hW'⟩|hs
    · rw [heBase] at hC
      have hC':Hom (preDiskUnion d p c 0) ((iterMap d c t).comp (A.seg t l n)) (A.mark α):=hC
      refine Or.inl ⟨α,?_,hW'⟩
      rw [hSeg t l hl n]
      exact actual_plane_project_to_sphere_class hd hc C hDis hp t (A.seg t l n) (A.mark α) hC'
    · exact Or.inr hs
  · intro t ht l hl n hn
    rw [hLen t l hl] at hn
    obtain ⟨ρ,hρ,hArea,hT⟩:=hTest t ht l hl n hn
    refine ⟨ρ∘q,hρ.comp hq,?_,?_⟩
    · rw [actual_physical_metric_area q hq ρ hρ];exact hArea
    · intro l' hl' n' hn' hHom
      rw [hLen t l' hl'] at hn'
      rw [hSeg t l hl n,hSeg t l' hl' n'] at hHom
      have hP:=actual_sphere_to_plane_class_unoriented hd hc C hDis hp t (A.seg t l' n') (A.seg t l n) hHom
      rw [←heCore t ht] at hP
      exact hT l' hl' n' hn' hP
end GeneralMultibrot.ActualPrimitiveRawMeasuredPlaneFull
#print axioms GeneralMultibrot.ActualPrimitiveRawMeasuredPlaneFull.actual_raw_measured_plane_full
