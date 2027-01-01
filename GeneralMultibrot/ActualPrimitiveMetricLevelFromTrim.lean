/- The fixed metric atlas at each original physical level is derived
from its literal positive source contours and the genuine prior marked
center buffer. The thin set, trim homeomorphism, source boundary
charts and separating shell radii are all obtained from the same
actual TrimFrame; no independent choice of test geometry. -/
module
public import GeneralMultibrot.ActualPrimitiveRegisteredMetric
public import GeneralMultibrot.ActualPrimitiveArbitraryRawShells
public import GeneralMultibrot.ActualPrimitiveArbitraryRawFactory
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRegisterRawProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveArbitraryRawShells
open GeneralMultibrot.ActualPrimitiveArbitraryRawFactory
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion)
open GeneralMultibrot.ActualPrimitiveTrimClassReflection (fullIncl)
namespace GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim
set_option maxHeartbeats 4500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (W:Fin (Q.P t).n→Set ℂ)(D:TrimFrame W (Q.P t).E ((G^[t])⁻¹'V))
variable (O:ℂ≃ₜℂ)(hO:(G^[t])⁻¹'V=O ''ball 0 1)
variable (hVo:IsOpen ((G^[t])⁻¹'V))
variable (B:Fin (P.P t).n→ℝ)(hB:∀i,1<B i)(hSep:Pairwise (Disjoint on broad C.E B))
variable (hBuf:∀i:Fin (Q.P t).n,MapsTo (M.k (0+t)) (closure (W i)\(Q.P t).E i)
  (C.E ((M.e t).symm i) ''ball 0 (B ((M.e t).symm i))))
theorem actual_core_union_eq:core G L (0+t)=coreUnion (Q.P t).E:=by
  rw [Nat.zero_add];exact (Q.P t).actual_whole_union

def localMarkUnion:↥((coreUnion (Q.P t).E)ᶜ)≃ₜext C.E:=
  (Homeomorph.setCongr (congrArg compl (actual_core_union_eq (Q:=Q) t).symm)).trans (localMark M t C.E C.core_eq)
theorem actual_local_mark_value(z:↥((core G L (0+t))ᶜ)):(localMark M t C.E C.core_eq z:ℂ)=M.k (0+t) z:=by
  exact (totalHomeo_apply (M.H (0+t)).symm (z:=(z:ℂ)) z.property).symm
theorem actual_local_mark_union_value(z:↥((coreUnion (Q.P t).E)ᶜ)):(localMarkUnion M V κ t C z:ℂ)=M.k (0+t) z:=by
  exact actual_local_mark_value M V κ t C _
include hO in
theorem actual_Y_eq: Y O (K:=core G L (0+t))=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E:=by
  calc
    _=Y O (K:=coreUnion (Q.P t).E):=congrArg (fun K=>Y O (K:=K)) (actual_core_union_eq (Q:=Q) t)
    _=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E:=by rw [Y,←hO];rfl

def trueThinIncl:D.F.thin⊆Y O (K:=core G L (0+t)):=by
  have he:Y O (K:=core G L (0+t))=Y O (K:=coreUnion (Q.P t).E):=congrArg (fun K=>Y O (K:=K)) (actual_core_union_eq (Q:=Q) t)
  rw [he]
  exact thinIncl D O hO

include hVo hBuf hO in
theorem actual_fixed_metric_shells:
    ∃r:Fin (P.P t).n→ℝ,(∀i,1<r i)∧
      (∀i,D.F.A (M.e t i) ''sphere 0 (r i)⊆D.F.thin)∧
      ∀i,∀z:D.F.thin,‖(D.F.A (M.e t i)).symm (z:ℂ)‖<r i→
        (markRaw O C.E (localMark M t C.E C.core_eq) (trueThinIncl (Q:=Q) V t W D O hO) z:ℂ)∈broad C.E B i:=by
  obtain ⟨r,hr,hS,hMap⟩:=actual_all_physical_shells D hVo C.E B (localMarkUnion M V κ t C) (M.k (0+t)) (M.e t).symm
    (actual_local_mark_union_value M V κ t C) hBuf
  refine ⟨r∘M.e t,fun i=>hr _,fun i=>hS _,?_⟩
  intro i z hz
  have h:=hMap (M.e t i) z z.property hz
  rw [Equiv.symm_apply_apply] at h
  have hv:(markRaw O C.E (localMark M t C.E C.core_eq) (trueThinIncl (Q:=Q) V t W D O hO) z:ℂ)=M.k (0+t) z:=
    actual_local_mark_value M V κ t C _
  rw [hv];exact h

/- Keep a literal field-level construction, not only existence of an
unrelated topologically equivalent atlas. -/
include hVo hBuf hB hSep hO in
theorem actual_metric_level_from_trim:
    ∃D₀:MetricLevel M V κ t C,D₀.O=O∧D₀.X=D.F.thin∧(∀i,D₀.A i=D.F.A (M.e t i))∧(∀i,1<D₀.r i)∧D₀.B=B∧
      ∀z:↥(Y D₀.O (K:=core G L (0+t))),(D₀.T z:ℂ)=(D.T ⟨z,D₀.Yeq.subset z.property⟩:ℂ):=by
  obtain ⟨r,hr,hS,hMap⟩:=actual_fixed_metric_shells M V κ t C W D O hO hVo B hBuf
  let hY:=actual_Y_eq (Q:=Q) V t O hO
  let T:↥(Y O (K:=core G L (0+t)))≃ₜD.F.thin:=(Homeomorph.setCongr hY).trans D.T
  let J:MetricLevel M V κ t C:=⟨O,hY,D.F.thin,T,trueThinIncl (Q:=Q) V t W D O hO,B,hB,hSep,
    fun i=>D.F.A (M.e t i),r,hS,hMap⟩
  exact ⟨J,rfl,rfl,fun _=>rfl,hr,rfl,fun _=>rfl⟩
end GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim
#print axioms GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim.actual_metric_level_from_trim
