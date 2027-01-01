/- Exact literal projected field for both genuine holomorphic and real finite QR physical covers. -/
module
public import GeneralMultibrot.ActualPrimitiveLiteralProjectField
public import GeneralMultibrot.ActualPrimitiveInnerClassFullPush
public import GeneralMultibrot.ActualPrimitiveProjectedSupportClass
public import GeneralMultibrot.ActualPrimitiveProjectedCompactClass
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveAtlasProjection
open GeneralMultibrot.ActualPrimitiveMarkedIterateClass
open GeneralMultibrot.ActualPrimitiveInnerClassFullPush
open GeneralMultibrot.ActualPrimitiveProjectedSupportClass
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitiveLiteralProjectField
open GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveLiteralProjectBoth
set_option maxHeartbeats 4000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(hF:IsProperMap F)
variable (t:ℕ)(V:Set ℂ)
variable (At:Atlas Q t ((G^[t])⁻¹'V))(A₀:Atlas Q 0 V)
variable {η ξ:Type*}{β:Type}(E:η→ℂ≃ₜℂ)(E₀:ξ→ℂ≃ₜℂ)
variable (hE:core F K (0+t)=⋃i,disk E i)(hE₀:core F K 0=⋃i,disk E₀ i)
variable (B₀:ξ→ℝ)(hB₀:∀i,1<B₀ i)(hDis:Pairwise (Disjoint on broad E₀ B₀))
variable (γ:C(I₀,ℂ))(hγ:Proper (⋃i,disk E i) γ)
variable (a:Arc At.P At.h)(A:MarkedPath (Y:=physicalDomain ((G^[t])⁻¹'V) (Q.P t).E) a)
variable (hSource:PHom ((M.H (0+t)).symm∘fullSourceIncl (Q:=Q) t V∘A.path)
    (sourceCoreHomeo t E hE∘actualGap E γ hγ))
variable (ref:β→Arc A₀.P A₀.h)(X:β→ℝ)
variable (refPath:∀u:β,MarkedPath (Y:=physicalDomain V (Q.P 0).E) (ref u))
variable (mark:β→C(I₀,ℂ))(hMark:∀u,Proper (⋃i,disk E₀ i) (mark u))
variable (hBase:∀u,PHom ((M.H 0).symm∘fullBaseIncl (Q:=Q) V∘(refPath u).path)
    (targetCoreHomeo E₀ hE₀∘actualGap E₀ (mark u) (hMark u)))
variable (hComplete:∀c:Arc A₀.P A₀.h,c.e≠none→c.f≠none→2<c.wid→∃u,c.Eqv (ref u)∧X u=c.wid-2)

variable (R:Rec a)(i j:Fin (Q.P t).n)(he:a.e=some i)(hf:a.f=some j)
variable (hCov:IsCoveringMap (physicalMap Q t V).restrict)(hNon:¬PTriv A.path)
variable (hG:Continuous G)
variable {κ:ℝ}(hκ:1≤κ)
include hF hγ hB₀ hDis hSource hBase hComplete hG hκ he hf hCov hNon R in
theorem actual_literal_holomorphic_project
    (hD:DifferentiableOn ℂ (G^[t]) (physicalDomain ((G^[t])⁻¹'V) (Q.P t).E))
    (hW:0<max 0 (a.wid-2)):
    (∃u:β,Hom (⋃i,disk E₀ i) (projectedPath hF t γ) (mark u)∧max 0 (a.wid-2)+2≤κ*(X u+2))∨
      max 0 (a.wid-2)+2≤κ*2:=by
  obtain ⟨b,B,he',hf',hP,hWidth⟩:=actual_atlas_holomorphic_projection Q hG t V A₀ At a A R i j he hf hCov hNon hD
  have hPos:0≤b.wid:=by
    by_contra! hb
    have ha:a.wid-2≤0:=by linarith
    rw [max_eq_left ha] at hW
    exact lt_irrefl 0 hW
  have hW':a.wid≤κ*b.wid:=hWidth.trans (le_mul_of_one_le_left hPos hκ)
  exact actual_literal_project_field M hF t V At A₀ E E₀ hE hE₀ B₀ hB₀ hDis γ hγ a A hSource ref X refPath mark hMark hBase hComplete
    (zero_le_one.trans hκ) b B _ _ he' hf' hP hW' hW
include hF hγ hB₀ hDis hSource hBase hComplete hG hκ he hf hCov hNon R in
theorem actual_literal_QR_project
    (hD:ContDiffOn ℝ 1 (G^[t]) (physicalDomain ((G^[t])⁻¹'V) (Q.P t).E))
    (hQR:∀z∈physicalDomain ((G^[t])⁻¹'V) (Q.P t).E,∃E:ℂ≃L[ℝ]ℂ,
      HasFDerivAt (G^[t]) (E:ℂ→L[ℝ]ℂ) z∧QR κ (E:ℂ→L[ℝ]ℂ))
    (hW:0<max 0 (a.wid-2)):
    (∃u:β,Hom (⋃i,disk E₀ i) (projectedPath hF t γ) (mark u)∧max 0 (a.wid-2)+2≤κ*(X u+2))∨
      max 0 (a.wid-2)+2≤κ*2:=by
  obtain ⟨b,B,he',hf',hP,hWidth⟩:=actual_atlas_QR_projection Q hG t V A₀ At a A R i j he hf hCov hNon
    (zero_lt_one.trans_le hκ) hD hQR
  exact actual_literal_project_field M hF t V At A₀ E E₀ hE hE₀ B₀ hB₀ hDis γ hγ a A hSource ref X refPath mark hMark hBase hComplete
    (zero_le_one.trans hκ) b B _ _ he' hf' hP hWidth hW
end GeneralMultibrot.ActualPrimitiveLiteralProjectBoth
#print axioms GeneralMultibrot.ActualPrimitiveLiteralProjectBoth.actual_literal_holomorphic_project
#print axioms GeneralMultibrot.ActualPrimitiveLiteralProjectBoth.actual_literal_QR_project
