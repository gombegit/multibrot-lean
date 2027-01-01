/- Exact all-segment projection registry for the actual retained
physical family. The registered source path is the literal same
compact center segment and its actual original canonical Arc. Its
weight is computed from that Arc. The full projected support/class
field is derived, not built into any input record. -/
module
public import GeneralMultibrot.ActualPrimitiveRegisterRawProject
public import GeneralMultibrot.ActualPrimitiveOnePointClasses
@[expose] public section
noncomputable section
open Set Function Topology Filter Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveAtlasProjection
open GeneralMultibrot.ActualPrimitiveLiteralProjectField GeneralMultibrot.ActualPrimitiveLiteralProjectBoth
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveCompactKahnClass GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitiveRegisterRawProject
namespace GeneralMultibrot.ActualPrimitiveRegisteredProject
set_option maxHeartbeats 4600000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)
variable {β:Type}(X:β→ℝ)(mark:β→C(I₀,ℂ))
structure BaseGeometry where
  atlas:Atlas Q 0 V
  E:Fin (P.P 0).n→ℂ≃ₜℂ
  core_eq:core F K 0=⋃i,disk E i
  B:Fin (P.P 0).n→ℝ
  B_gt:∀i,1<B i
  sep:Pairwise (Disjoint on broad E B)
  ref:β→Arc atlas.P atlas.h
  refPath:∀u,MarkedPath (Y:=physicalDomain V (Q.P 0).E) (ref u)
  proper:∀u,Proper (⋃i,disk E i) (mark u)
  baseClass:∀u,PHom ((M.H 0).symm∘fullBaseIncl (Q:=Q) V∘(refPath u).path)
    (targetCoreHomeo E core_eq∘actualGap E (mark u) (proper u))
  complete:∀c:Arc atlas.P atlas.h,c.e≠none→c.f≠none→2<c.wid→∃u,c.Eqv (ref u)∧X u=c.wid-2
variable (κ:ℝ)
structure LevelGeometry (t:ℕ) where
  atlas:Atlas Q t ((G^[t])⁻¹'V)
  E:Fin (P.P t).n→ℂ≃ₜℂ
  core_eq:core F K (0+t)=⋃i,disk E i
  cover:IsCoveringMap (physicalMap Q t V).restrict
  analyticOrQR:DifferentiableOn ℂ (G^[t]) (physicalDomain ((G^[t])⁻¹'V) (Q.P t).E)∨
    (ContDiffOn ℝ 1 (G^[t]) (physicalDomain ((G^[t])⁻¹'V) (Q.P t).E)∧
      ∀z∈physicalDomain ((G^[t])⁻¹'V) (Q.P t).E,∃D:ℂ≃L[ℝ]ℂ,
        HasFDerivAt (G^[t]) (D:ℂ→L[ℝ]ℂ) z∧QR κ (D:ℂ→L[ℝ]ℂ))
variable (B:BaseGeometry M V X mark)(hF:IsProperMap F)(hG:Continuous G)(hκ:1≤κ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (γ:C(I₀,ℂ))(S:SourceDatum M t V C.atlas C.E C.core_eq γ)
include hF hG hκ in
theorem actual_registered_project (hW:0<max 0 (S.arc.wid-2)):
    (∃u,Hom (⋃i,disk B.E i) (projectedPath hF t γ) (mark u)∧
      max 0 (S.arc.wid-2)+2≤κ*(X u+2))∨max 0 (S.arc.wid-2)+2≤κ*2:=by
  rcases C.analyticOrQR with hD|⟨hD,hQr⟩
  · exact actual_literal_holomorphic_project M hF t V C.atlas B.atlas C.E B.E C.core_eq B.core_eq B.B B.B_gt B.sep
      γ S.proper S.arc S.marked S.sourceClass B.ref X B.refPath mark B.proper B.baseClass B.complete
      S.rectangle S.left S.right S.e_eq S.f_eq C.cover S.nontrivial hG hκ hD hW
  · exact actual_literal_QR_project M hF t V C.atlas B.atlas C.E B.E C.core_eq B.core_eq B.B B.B_gt B.sep
      γ S.proper S.arc S.marked S.sourceClass B.ref X B.refPath mark B.proper B.baseClass B.complete
      S.rectangle S.left S.right S.e_eq S.f_eq C.cover S.nontrivial hG hκ hD hQr hW
section all
variable {Λ:Type}(N:ℕ)(Ret:Set Λ)(len:ℕ→Λ→ℕ)(seg:ℕ→Λ→ℕ→C(I₀,ℂ))
structure Registry where
  level:∀t≤N,LevelGeometry (P:=P) (Q:=Q) V κ t
  source:∀t(ht:t≤N) l,l∈Ret→∀n,n<len t l→SourceDatum M t V (level t ht).atlas
    (level t ht).E (level t ht).core_eq (seg t l n)
variable {M V κ N Ret len seg}
variable (A:Registry M V κ N Ret len seg)
namespace Registry
def weight (t:ℕ)(l:Λ)(n:ℕ):ℝ:=by
  classical
  exact if h:t≤N∧l∈Ret∧n<len t l then max 0 ((A.source t h.1 l h.2.1 n h.2.2).arc.wid-2) else 0
theorem weight_nonneg(t:ℕ)(l:Λ)(n:ℕ):0≤A.weight t l n:=by
  classical
  unfold weight;split_ifs
  · exact le_max_left _ _
  · exact le_rfl
theorem weight_eq(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):
    A.weight t l n=max 0 ((A.source t ht l hl n hn).arc.wid-2):=by
  classical
  unfold weight;rw [dif_pos ⟨ht,hl,hn⟩]
end Registry
include hF hG hκ in
theorem actual_registered_family_project:
    ∀l∈Ret,∀t≤N,∀n<len t l,0<A.weight t l n→
    (∃u,Hom (⋃i,disk B.E i) (projectedPath hF t (seg t l n)) (mark u)∧A.weight t l n+2≤κ*(X u+2))∨
      A.weight t l n+2≤κ*2:=by
  intro l hl t ht n hn hW
  rw [A.weight_eq t ht l hl n hn] at hW ⊢
  exact actual_registered_project M V X mark κ B hF hG hκ t (A.level t ht) (seg t l n) (A.source t ht l hl n hn) hW
end all
end GeneralMultibrot.ActualPrimitiveRegisteredProject
#print axioms GeneralMultibrot.ActualPrimitiveRegisteredProject.actual_registered_family_project
