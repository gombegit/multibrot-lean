/- Fix the genuine metric level literally once from its true positive
TrimFrame and the shells of the already verified physical theorem.
This noncomputable construction is kept definitional so the raw
factory's later type-valued records use exactly the same trim. -/
module
public import GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim
public import GeneralMultibrot.ActualPrimitiveRawRekeyAs
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRegisterRawProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveArbitraryRawFactory
open GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim
open GeneralMultibrot.ActualPrimitiveRawRekey
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion)
namespace GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
set_option maxHeartbeats 3000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (W:Fin (Q.P t).n→Set ℂ)(D:TrimFrame W (Q.P t).E ((G^[t])⁻¹'V))
variable (O:ℂ≃ₜℂ)(hO:(G^[t])⁻¹'V=O ''ball 0 1)
variable (B:Fin (P.P t).n→ℝ)(hB:∀i,1<B i)(hSep:Pairwise (Disjoint on broad C.E B))
variable (r:Fin (P.P t).n→ℝ)
variable (hS:∀i,D.F.A (M.e t i) ''sphere 0 (r i)⊆D.F.thin)
variable (hMap:∀i,∀z:D.F.thin,‖(D.F.A (M.e t i)).symm (z:ℂ)‖<r i→
  (markRaw O C.E (localMark M t C.E C.core_eq) (trueThinIncl (Q:=Q) V t W D O hO) z:ℂ)∈broad C.E B i)
def metricOfShell:MetricLevel M V κ t C:=by
  let hY:=actual_Y_eq (Q:=Q) V t O hO
  let T:↥(Y O (K:=core G L (0+t)))≃ₜD.F.thin:=(Homeomorph.setCongr hY).trans D.T
  exact ⟨O,hY,D.F.thin,T,trueThinIncl (Q:=Q) V t W D O hO,B,hB,hSep,fun i=>D.F.A (M.e t i),r,hS,hMap⟩
theorem actual_literal_rekey_trim:
    (metricOfShell M V κ t C W D O hO B hB hSep r hS hMap).T=
      rekeyTrim O (actual_core_union_eq (Q:=Q) t).symm (trimMap D O hO):=by
  ext z;rfl
theorem actual_literal_rekey_mark:
    localMark M t C.E C.core_eq=rekeyMark (actual_core_union_eq (Q:=Q) t).symm C.E (localMarkUnion M V κ t C):=by
  ext z;rfl
end GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
#print axioms GeneralMultibrot.ActualPrimitiveLiteralTrimMetric.actual_literal_rekey_trim
#print axioms GeneralMultibrot.ActualPrimitiveLiteralTrimMetric.actual_literal_rekey_mark
