/- The literal upper retained projected-segment field (plane version)
for an actual original source marked Arc and the SAME compact center
representative. The analytic/real finite QR width comparison is
converted to a complete selected oriented base class; physical
projection is passed through the same marked square and yields a
compact Kahn Hom. There is no arbitrary outer radius in this step.
The complete raw-family constructor must feed these actual per-segment
inputs, not merely assume this conclusion. -/
module
public import GeneralMultibrot.ActualPrimitiveAtlasProjection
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
namespace GeneralMultibrot.ActualPrimitiveLiteralProjectField
set_option maxHeartbeats 4000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(hF:IsProperMap F)
variable (t:ℕ)(V:Set ℂ)
variable (At:Atlas Q t ((G^[t])⁻¹'V))(A₀:Atlas Q 0 V)
def fullSourceIncl:↥(physicalDomain ((G^[t])⁻¹'V) (Q.P t).E)→↥(lev G L (0+t)):=fun z=>
  ⟨z,by
    change (z:ℂ)∉core G L (0+t)
    rw [Nat.zero_add]
    intro hz
    exact z.property.2 ((Q.P t).actual_whole_union.subset hz)⟩
def fullBaseIncl:↥(physicalDomain V (Q.P 0).E)→↥(lev G L 0):=fun z=>
  ⟨z,by
    change (z:ℂ)∉core G L 0
    intro hz
    exact z.property.2 ((Q.P 0).actual_whole_union.subset hz)⟩
theorem actual_original_projection_full_square:
    levelProj G L 0 t∘fullSourceIncl (Q:=Q) t V=
      fullBaseIncl (Q:=Q) V∘(physicalMap Q t V).restrict:=by
  funext z
  exact Subtype.ext rfl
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
variable {κ:ℝ}(hκ:0≤κ)
variable (b:Arc A₀.P A₀.h)(B:MarkedPath (Y:=physicalDomain V (Q.P 0).E) b)
variable (i j:Fin (Q.P 0).n)(he:b.e=some i)(hf:b.f=some j)
variable (hPath:B.path=(physicalMap Q t V).restrict∘A.path)
variable (hWidth:a.wid≤κ*b.wid)
include hF hγ hB₀ hDis hSource hBase hComplete hκ he hf hPath hWidth in
theorem actual_literal_project_field
    (hW:0<max 0 (a.wid-2)):
    (∃u:β,Hom (⋃i,disk E₀ i) (projectedPath hF t γ) (mark u)∧max 0 (a.wid-2)+2≤κ*(X u+2))∨
      max 0 (a.wid-2)+2≤κ*2:=by
  rcases actual_projected_support_class A₀.H ref X refPath hComplete (actual_base_compact_ends Q V)
      b B (by rw [he];simp) (by rw [hf];simp) hκ hW hWidth with ⟨u,hU,hw⟩|h
  · have hFull:=actual_inner_class_full_push A₀.holes A₀.H A₀.Ex b B i j he hf (refPath u).path hU
    let eFull:↥((⋃i,(Q.P 0).E i)ᶜ)≃ₜ↥(lev G L 0):=
      Homeomorph.setCongr (congrArg compl (Q.P 0).actual_whole_union.symm)
    have hP:=phom_map_homeo eFull hFull
    have hP':PHom (fullBaseIncl (Q:=Q) V∘B.path) (fullBaseIncl (Q:=Q) V∘(refPath u).path):=hP
    have hSq:levelProj G L 0 t∘fullSourceIncl (Q:=Q) t V∘A.path=fullBaseIncl (Q:=Q) V∘B.path:=by
      funext z
      rw [hPath]
      exact congrFun (actual_original_projection_full_square (Q:=Q) t V) (A.path z)
    rw [←hSq] at hP'
    exact Or.inl ⟨u,actual_projected_compact_Kahn_class M hF t E E₀ hE hE₀ γ hγ (mark u) (hMark u)
      (fullSourceIncl (Q:=Q) t V∘A.path) (fullBaseIncl (Q:=Q) V∘(refPath u).path)
      hSource (hBase u) hP' B₀ hB₀ hDis,hw⟩
  · exact Or.inr h
end GeneralMultibrot.ActualPrimitiveLiteralProjectField
#print axioms GeneralMultibrot.ActualPrimitiveLiteralProjectField.actual_literal_project_field
