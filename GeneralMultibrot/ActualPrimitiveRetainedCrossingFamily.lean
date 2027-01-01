/- Construct the literal total retained RawFamily from actual ordered
positive-contour crossings. At every original level one fixed genuine
trim frame and its actual prior-center-buffer shells are chosen once.
Each retained compact path, raw canonical attachment, time interval,
nontrivial proper class, exact middle and endpoint stubs are produced
together. Values outside retained valid indices are irrelevant here;
the eventual PhysicalSegments wrapper may copy one retained family
there (or treat empty retained mass separately). -/
module
public import GeneralMultibrot.ActualPrimitiveRawCellFromCrossingFull
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveJointRetainedRegistry GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment (gapThin)
open GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
open GeneralMultibrot.ActualPrimitiveRawCellFromCrossingFull
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
set_option maxHeartbeats 6500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)
structure CrossingLevel where
  W:Fin (Q.P t).n→Set ℂ
  trim:TrimFrame W (Q.P t).E ((G^[t])⁻¹'V)
  O:ℂ≃ₜℂ
  outer:(G^[t])⁻¹'V=O ''ball 0 1
  openOuter:IsOpen ((G^[t])⁻¹'V)
  B:Fin (P.P t).n→ℝ
  B_pos:∀i,1<B i
  B_sep:Pairwise (Disjoint on broad C.E B)
  disk_eq:∀i,disk C.E i=(P.P t).E i
  jordan:∀i,TauCeti.IsJordanDomain (W i)
  low:∀i,closure (W i)⊆C.atlas.lowPlan.V i
  buffer:∀i:Fin (Q.P t).n,MapsTo (M.k (0+t)) (closure (W i)\(Q.P t).E i)
    (C.E ((M.e t).symm i) ''ball 0 (B ((M.e t).symm i)))
variable (D:CrossingLevel M V κ t C)
structure Shells where
  r:Fin (P.P t).n→ℝ
  pos:∀i,1<r i
  shell:∀i,D.trim.F.A (M.e t i) ''sphere 0 (r i)⊆D.trim.F.thin
  maps:∀i,∀z:D.trim.F.thin,‖(D.trim.F.A (M.e t i)).symm (z:ℂ)‖<r i→
    (markRaw D.O C.E (GeneralMultibrot.ActualPrimitiveRegisterRawProject.localMark M t C.E C.core_eq)
      (trueThinIncl (Q:=Q) V t D.W D.trim D.O D.outer) z:ℂ)∈broad C.E D.B i
theorem actual_crossing_shells:Nonempty (Shells M V κ t C D):=by
  obtain ⟨r,hr,hS,hMap⟩:=actual_fixed_metric_shells M V κ t C D.W D.trim D.O D.outer D.openOuter D.B D.buffer
  exact ⟨⟨r,hr,hS,hMap⟩⟩
variable (Sh:Shells M V κ t C D)
def literalLevel:MetricLevel M V κ t C:=metricOfShell M V κ t C D.W D.trim D.O D.outer D.B D.B_pos D.B_sep Sh.r Sh.shell Sh.maps
variable (g:ℝ→ℂ)(Utop:Set ℂ)
structure Crossing where
  i:Fin (Q.P t).n
  j:Fin (Q.P t).n
  γ:C(I₀,ℂ)
  start:γ 0∈frontier (D.W i)
  finish:γ 1∈frontier (D.W j)
  range:range γ⊆((G^[t])⁻¹'V)
  middle:∀u:I₀,u≠0→u≠1→∀k,γ u∉closure (D.W k)
  inj:Injective γ
  proper:Proper D.trim.F.thinᶜ γ
  nontrivial:¬PTriv (gapThin D.trim γ proper)
  time:TimeCell γ g Utop
variable (X:Crossing M V κ t C D g Utop)
structure CompletedCrossing where
  a:C(I₀,ℂ)
  raw:RawCell M V κ t C (literalLevel M V κ t C D Sh) a g Utop
  raw_eq:raw.raw.raw=X.γ
  time_l:raw.time.l=X.time.l
  time_r:raw.time.r=X.time.r
  left:raw.i=(M.e t).symm X.i
  right:raw.j=(M.e t).symm X.j
  inj:Injective a
  nontrivial:¬Trivial (⋃i,disk C.E i) a
  middle:∀u:I₀,a (clos (middleAt u))=M.k (0+t) (X.γ u)
  stubL:∀u:I₀,(u:ℝ)≤1/3→a u∈broad C.E D.B ((M.e t).symm X.i)
  stubR:∀u:I₀,2/3≤(u:ℝ)→a u∈broad C.E D.B ((M.e t).symm X.j)
  tailL:∀z:J,(z:ℝ)≤1/3→(raw.raw.canonical.path z:ℂ)∈closure (D.W X.i)\(Q.P t).E X.i
  tailR:∀z:J,2/3≤(z:ℝ)→(raw.raw.canonical.path z:ℂ)∈closure (D.W X.j)\(Q.P t).E X.j
theorem actual_completed_crossing:Nonempty (CompletedCrossing M V κ t C D Sh g Utop X):=by
  obtain ⟨a,q,he,hl,hr,hi,hj,hInj,hNon,hMid,hL,hR,hTL,hTR⟩:=
    actual_raw_cell_from_crossing_full M V κ t C D.W D.trim D.O D.outer D.B D.B_pos D.B_sep Sh.r Sh.pos Sh.shell Sh.maps
      D.disk_eq D.jordan D.low D.buffer X.i X.j X.γ X.start X.finish X.range X.middle X.inj X.proper X.nontrivial g Utop X.time
  exact ⟨⟨a,q,he,hl,hr,hi,hj,hInj,hNon,hMid,hL,hR,hTL,hTR⟩⟩
section family
variable {Λ:Type}(N:ℕ)(Ret:Set Λ)(len:ℕ→Λ→ℕ)(leaf:Λ→ℝ→ℂ)
structure Crossings where
  level:∀t≤N,LevelGeometry (P:=P) (Q:=Q) V κ t
  crossLevel:∀t(ht:t≤N),CrossingLevel M V κ t (level t ht)
  cross:∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),Crossing M V κ t (level t ht) (crossLevel t ht) (leaf l) Utop
  ordered:∀t(ht:t≤N) l(hl:l∈Ret) n n'(hn:n<len t l)(hn':n'<len t l),n<n'→
    (cross t ht l hl n hn).time.r≤(cross t ht l hl n' hn').time.l
variable (A:Crossings M V κ Utop N Ret len leaf)
def chooseShell (t:ℕ)(ht:t≤N):Shells M V κ t (A.level t ht) (A.crossLevel t ht):=
  (actual_crossing_shells M V κ t (A.level t ht) (A.crossLevel t ht)).some
def completeAt(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):
    CompletedCrossing M V κ t (A.level t ht) (A.crossLevel t ht) (chooseShell M V κ Utop N Ret len leaf A t ht) (leaf l) Utop (A.cross t ht l hl n hn):=
  (actual_completed_crossing M V κ t (A.level t ht) (A.crossLevel t ht) (chooseShell M V κ Utop N Ret len leaf A t ht) (leaf l) Utop (A.cross t ht l hl n hn)).some
def actualSeg(t:ℕ)(l:Λ)(n:ℕ):C(I₀,ℂ):=by
  classical
  exact if h:t≤N∧l∈Ret∧n<len t l then (completeAt M V κ Utop N Ret len leaf A t h.1 l h.2.1 n h.2.2).a else ContinuousMap.const _ 0
variable {M V κ Utop N Ret len leaf}
namespace Crossings
/-- This equality is literal and local to the actual retained valid
index; no arbitrary fallback ever enters the geometry. -/
theorem seg_eq(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):
    actualSeg M V κ Utop N Ret len leaf A t l n=(completeAt M V κ Utop N Ret len leaf A t ht l hl n hn).a:=by
  classical
  unfold actualSeg;rw[dif_pos ⟨ht,hl,hn⟩]
end Crossings
end family
end GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
#print axioms GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily.actual_completed_crossing
