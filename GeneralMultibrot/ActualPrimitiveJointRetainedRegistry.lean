/- Simultaneous construction of the projected and metric registration
from one literal family of actual retained raw crossings, on the
same fixed level Atlas and true inverse compact-center marking. Both
registries are chosen together; no independent compatibility premise
on their classes, widths, or time pieces is used. -/
module
public import GeneralMultibrot.ActualPrimitiveMetricCellRegistration
public import GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRegisterRawProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveRetainedMetricFamily GeneralMultibrot.ActualPrimitiveMetricCellRegistration
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
namespace GeneralMultibrot.ActualPrimitiveJointRetainedRegistry
set_option maxHeartbeats 5000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)(D:MetricLevel M V κ t C)
variable (γ:C(I₀,ℂ))(g:ℝ→ℂ)(U:Set ℂ)
structure RawCell where
  proper:Proper (⋃i,disk C.E i) γ
  R:ℝ
  R_pos:0<R
  R_lt:R<1
  coreSmall:core G L (0+t)⊆D.O ''ball 0 R
  i:Fin (P.P t).n
  j:Fin (P.P t).n
  raw:RawData D.O R D.T C.E D.B (localMark M t C.E C.core_eq) D.sub i j (D.A i) (D.A j) (D.r i) (D.r j)
  start:γ 0∈disk C.E i
  finish:γ 1∈disk C.E j
  chosenClass:PHom (markPath D.O C.E (localMark M t C.E C.core_eq) raw.chosen.path) (actualGap C.E γ proper)
  nontrivial:¬PTriv raw.path
  leftApproach:∀W:Set ℂ,IsOpen W→(Q.P t).E (M.e t i)⊆W→∃δ>0,∀z:J,(z:ℝ)<δ→(raw.canonical.path z:ℂ)∈W
  rightApproach:∀W:Set ℂ,IsOpen W→(Q.P t).E (M.e t j)⊆W→∃δ>0,∀z:J,1-δ<(z:ℝ)→(raw.canonical.path z:ℂ)∈W
  lowLeft:∀z:J,(z:ℝ)≤1/3→(raw.canonical.path z:ℂ)∈C.atlas.P (some (M.e t i)) '' S (C.atlas.lowPlan.low.k (some (M.e t i)))
  lowRight:∀z:J,2/3≤(z:ℝ)→(raw.canonical.path z:ℂ)∈C.atlas.P (some (M.e t j)) '' S (C.atlas.lowPlan.low.k (some (M.e t j)))
  middle:∀z:I₀,(raw.canonical.path (middleAt z):ℂ)=raw.raw z
  time:TimeCell raw.raw g U
variable {Λ:Type}(N:ℕ)(Ret:Set Λ)(len:ℕ→Λ→ℕ)(seg:ℕ→Λ→ℕ→C(I₀,ℂ))(leaf:Λ→ℝ→ℂ)
structure RawFamily where
  level:∀t≤N,LevelGeometry (P:=P) (Q:=Q) V κ t
  metricLevel:∀t(ht:t≤N),MetricLevel M V κ t (level t ht)
  cell:∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),RawCell M V κ t (level t ht) (metricLevel t ht) (seg t l n) (leaf l) U
  ordered:∀t(ht:t≤N) l(hl:l∈Ret) n n'(hn:n<len t l)(hn':n'<len t l),n<n'→
    (cell t ht l hl n hn).time.r≤(cell t ht l hl n' hn').time.l
variable (A:RawFamily M V κ U N Ret len seg leaf)
theorem actual_joint_retained_registry:
    ∃Reg:Registry M V κ N Ret len seg,∃Fam:Family Reg leaf U,
      (∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),(Fam.cell t ht l hl n hn).raw.raw=(A.cell t ht l hl n hn).raw.raw)∧
      ∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),Fam.piece t l n=Ioo (A.cell t ht l hl n hn).time.l (A.cell t ht l hl n hn).time.r:=by
  classical
  let hPick(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):=
    let p:=A.cell t ht l hl n hn
    actual_source_metric_cell_registration M V κ t (A.level t ht) (A.metricLevel t ht) (seg t l n)
      p.proper p.R p.R_pos p.R_lt p.coreSmall p.i p.j p.raw p.start p.finish p.chosenClass p.nontrivial
      p.leftApproach p.rightApproach p.lowLeft p.lowRight p.middle
  let Reg:Registry M V κ N Ret len seg:=⟨A.level,fun t ht l hl n hn=>(hPick t ht l hl n hn).choose⟩
  let qc(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):MetricCell M V κ t (Reg.level t ht) (A.metricLevel t ht)
      (seg t l n) (Reg.source t ht l hl n hn):=(hPick t ht l hl n hn).choose_spec.choose
  have hEq(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):
      (qc t ht l hl n hn).raw.raw=(A.cell t ht l hl n hn).raw.raw:=(hPick t ht l hl n hn).choose_spec.choose_spec.1
  let time(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):TimeCell (qc t ht l hl n hn).raw.raw (leaf l) U:=by
    let p:=(A.cell t ht l hl n hn).time
    refine ⟨p.l,p.r,p.positive,p.ordered,p.below,?_,?_⟩
    · intro z;rw [hEq];exact p.raw_eq z
    · rw [hEq];exact p.raw_range
  let Fam:Family Reg leaf U:=⟨A.metricLevel,qc,time,fun t ht l hl n n' hn hn' hlt=>A.ordered t ht l hl n n' hn hn' hlt⟩
  refine ⟨Reg,Fam,hEq,?_⟩
  intro t ht l hl n hn
  rw [Fam.piece_eq t ht l hl n hn]
end GeneralMultibrot.ActualPrimitiveJointRetainedRegistry
#print axioms GeneralMultibrot.ActualPrimitiveJointRetainedRegistry.actual_joint_retained_registry
