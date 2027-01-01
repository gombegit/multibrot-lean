/- Construct the two linked registry cells (project and fixed metric)
from one actual raw physical crossing and its same chosen compact
center representative. No independent compatibility or metric-class
condition is introduced. -/
module
public import GeneralMultibrot.ActualPrimitiveRawRegisterLabels
public import GeneralMultibrot.ActualPrimitiveRegisteredMetric
@[expose] public section
noncomputable section
open Set Function Topology Filter Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRegisterRawProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveRawRegisterLabels
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
namespace GeneralMultibrot.ActualPrimitiveMetricCellRegistration
set_option maxHeartbeats 4000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)(D:MetricLevel M V κ t C)
variable (γ:C(I₀,ℂ))(hγ:Proper (⋃i,disk C.E i) γ)
variable (R:ℝ)(hR:0<R)(hR1:R<1)(hCore:core G L (0+t)⊆D.O ''ball 0 R)
variable (i j:Fin (P.P t).n)
variable (u:RawData D.O R D.T C.E D.B (localMark M t C.E C.core_eq) D.sub i j (D.A i) (D.A j) (D.r i) (D.r j))
variable (hStart:γ 0∈disk C.E i)(hFinish:γ 1∈disk C.E j)
variable (hChosen:PHom (markPath D.O C.E (localMark M t C.E C.core_eq) u.chosen.path) (actualGap C.E γ hγ))
variable (hNon:¬PTriv u.path)
variable (hLeft:∀W:Set ℂ,IsOpen W→(Q.P t).E (M.e t i)⊆W→∃δ>0,∀z:J,(z:ℝ)<δ→(u.canonical.path z:ℂ)∈W)
variable (hRight:∀W:Set ℂ,IsOpen W→(Q.P t).E (M.e t j)⊆W→∃δ>0,∀z:J,1-δ<(z:ℝ)→(u.canonical.path z:ℂ)∈W)
variable (hLow:∀z:J,(z:ℝ)≤1/3→(u.canonical.path z:ℂ)∈C.atlas.P (some (M.e t i)) '' S (C.atlas.lowPlan.low.k (some (M.e t i))))
variable (hHigh:∀z:J,2/3≤(z:ℝ)→(u.canonical.path z:ℂ)∈C.atlas.P (some (M.e t j)) '' S (C.atlas.lowPlan.low.k (some (M.e t j))))
variable (hMid:∀z:I₀,(u.canonical.path (middleAt z):ℂ)=u.raw z)
include hγ hR hR1 hCore hStart hFinish hChosen hNon hLeft hRight hLow hHigh hMid in
theorem actual_source_metric_cell_registration:
    ∃S₀:SourceDatum M t V C.atlas C.E C.core_eq γ,∃q:MetricCell M V κ t C D γ S₀,
      q.raw.raw=u.raw∧q.R=R∧q.i=i∧q.j=j:=by
  have hPC:=actual_attachment_pair D.O R C.E D.B (localMark M t C.E C.core_eq) D.sub D.B_pos D.sep i j
    (D.A i) (D.A j) (D.r i) (D.r j) (D.shell i) (D.shell j) (D.buffer i) (D.buffer j)
    u.raw u.exactPath u.start u.finish u.canonical u.chosen (phom_refl u.proper)
  obtain ⟨S₀,hL,hR',hPath⟩:=actual_register_raw_project_with_labels M t V C.atlas C.E C.core_eq γ D.O R D.Yeq
    D.T D.B D.sub u hγ (phom_trans hPC hChosen) hNon (M.e t i) (M.e t j) hLeft hRight
  have hE:S₀.arc.e=some (M.e t i):=S₀.e_eq.trans (congrArg some hL)
  have hF:S₀.arc.f=some (M.e t j):=S₀.f_eq.trans (congrArg some hR')
  exact ⟨S₀,⟨R,hR,hR1,hCore,i,j,u,hStart,hFinish,hChosen,hE,hF,hPath,hLow,hHigh,hMid⟩,rfl,rfl,rfl,rfl⟩
end GeneralMultibrot.ActualPrimitiveMetricCellRegistration
#print axioms GeneralMultibrot.ActualPrimitiveMetricCellRegistration.actual_source_metric_cell_registration
