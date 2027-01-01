/- Literal pair-local physical metric class registry. The original
level atlas and trim are fixed before the family. Each radius is a
compactness certificate for one raw path only; it never appears in
the canonical width or testing density. -/
module
public import GeneralMultibrot.ActualPrimitiveRegisteredProject
public import GeneralMultibrot.ActualPrimitiveMarkedHomUTestPath
@[expose] public section
noncomputable section
open Set Function Topology Filter Metric MeasureTheory ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad ext)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveAtlasProjection
open GeneralMultibrot.ActualPrimitiveLiteralProjectField
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveRegisterRawProject GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitivePairLocalClassLabels GeneralMultibrot.ActualPrimitiveMarkedHomUTestPath
open GeneralMultibrot.ActualPrimitiveAttachedClassMetric
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
namespace GeneralMultibrot.ActualPrimitiveRegisteredMetric
set_option maxHeartbeats 4500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)
structure MetricLevel where
  O:ℂ≃ₜℂ
  Yeq:Y O (K:=core G L (0+t))=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E
  X:Set ℂ
  T:↥(Y O (K:=core G L (0+t)))≃ₜX
  sub:X⊆Y O (K:=core G L (0+t))
  B:Fin (P.P t).n→ℝ
  B_pos:∀i,1<B i
  sep:Pairwise (Disjoint on broad C.E B)
  A:Fin (P.P t).n→ℂ≃ₜℂ
  r:Fin (P.P t).n→ℝ
  shell:∀i,A i ''sphere 0 (r i)⊆X
  buffer:∀i,∀z:X,‖(A i).symm (z:ℂ)‖<r i→
    (markRaw O C.E (localMark M t C.E C.core_eq) sub z:ℂ)∈broad C.E B i
variable (D:MetricLevel M V κ t C)
variable (γ:C(I₀,ℂ))(S:SourceDatum M t V C.atlas C.E C.core_eq γ)
structure MetricCell where
  R:ℝ
  R_pos:0<R
  R_lt:R<1
  coreSmall:core G L (0+t)⊆D.O ''ball 0 R
  i:Fin (P.P t).n
  j:Fin (P.P t).n
  raw:RawData D.O R D.T C.E D.B (localMark M t C.E C.core_eq) D.sub i j (D.A i) (D.A j) (D.r i) (D.r j)
  start:γ 0∈disk C.E i
  finish:γ 1∈disk C.E j
  chosenClass:PHom (markPath D.O C.E (localMark M t C.E C.core_eq) raw.chosen.path) (actualGap C.E γ S.proper)
  leftLabel:S.arc.e=some (M.e t i)
  rightLabel:S.arc.f=some (M.e t j)
  exactMarked:S.marked.path=Homeomorph.setCongr D.Yeq∘raw.canonical.path
  lowLeft:∀z:J,(z:ℝ)≤1/3→(raw.canonical.path z:ℂ)∈C.atlas.P (some (M.e t i)) '' GeneralMultibrot.CanonicalQuadCore.S (C.atlas.lowPlan.low.k (some (M.e t i)))
  lowRight:∀z:J,2/3≤(z:ℝ)→(raw.canonical.path z:ℂ)∈C.atlas.P (some (M.e t j)) '' GeneralMultibrot.CanonicalQuadCore.S (C.atlas.lowPlan.low.k (some (M.e t j)))
  middle:∀z:I₀,(raw.canonical.path (middleAt z):ℂ)=raw.raw z
variable (p:MetricCell M V κ t C D γ S)
variable (γ':C(I₀,ℂ))(S':SourceDatum M t V C.atlas C.E C.core_eq γ')
variable (q:MetricCell M V κ t C D γ' S')
include p in
/-- Both orientations of the very same physical compact Kahn class
are registered on the fixed reference Arc. The exact raw middle of q
and its true original low tails are retained. -/
theorem actual_metric_pair_marked_path(h:HomU (⋃i,disk C.E i) γ' γ):
    ∃A':MarkedPath (Y:=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E) S.arc,
    (∀z:J,(z:ℝ)≤1/3→(A'.path z:ℂ)∈C.atlas.P S.arc.e '' GeneralMultibrot.CanonicalQuadCore.S (C.atlas.lowPlan.low.k S.arc.e))∧
    (∀z:J,2/3≤(z:ℝ)→(A'.path z:ℂ)∈C.atlas.P S.arc.f '' GeneralMultibrot.CanonicalQuadCore.S (C.atlas.lowPlan.low.k S.arc.f))∧
    ((∀z:I₀,(A'.path (middleAt z):ℂ)=q.raw.raw z)∨(∀z:I₀,(A'.path (middleAt z):ℂ)=revp q.raw.raw z)):=by
  have h':HomU (⋃i,disk C.E i) γ γ':=by
    rcases h with h|h
    · exact Or.inl h.symm
    · have h0:=h.revp.symm;rw [revp_revp] at h0;exact Or.inr h0
  have hPair:=actual_pair_local_HomU_labelled_test D.O D.T C.E D.B (localMark M t C.E C.core_eq) D.sub
    p.R_pos p.R_lt q.R_lt p.coreSmall D.B_pos D.sep D.A D.r D.shell D.buffer p.raw q.raw γ γ'
    S.proper S'.proper p.start p.finish q.start q.finish p.chosenClass q.chosenClass h'
  exact actual_marked_HomU_test_path C.atlas.holes C.atlas.H C.atlas.Ex C.atlas.lowPlan.low D.O D.Yeq D.T C.E D.B
    (localMark M t C.E C.core_eq) D.sub (M.e t).symm p.raw q.raw S.arc S.marked p.leftLabel p.rightLabel
    p.exactMarked q.lowLeft q.lowRight q.middle hPair
end GeneralMultibrot.ActualPrimitiveRegisteredMetric
#print axioms GeneralMultibrot.ActualPrimitiveRegisteredMetric.actual_metric_pair_marked_path
