/- Literal marked center compact projection class. The actual source
arc and actual base reference are related through their true physical
proper classes and the SAME coherent marking square. The output is
the compact Kahn Hom of the actual center iterate path, not merely a
scalar projected width or an auxiliary proper class. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedIterateClass
public import GeneralMultibrot.ActualPrimitivePhysicalRawData
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveMarkedIterateClass
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitivePhysicalRawData
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
namespace GeneralMultibrot.ActualPrimitiveProjectedCompactClass
set_option maxHeartbeats 3500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(hF:IsProperMap F)
variable (j:ℕ)
variable {ι η:Type*}(E:ι→ℂ≃ₜℂ)(E₀:η→ℂ≃ₜℂ)
variable (hE:core F K (0+j)=⋃i,disk E i)(hE₀:core F K 0=⋃i,disk E₀ i)
def sourceCoreHomeo : ↥(ext E)≃ₜ↥(lev F K (0+j)):=
  Homeomorph.setCongr (congrArg compl hE.symm)
def targetCoreHomeo : ↥(ext E₀)≃ₜ↥(lev F K 0):=
  Homeomorph.setCongr (congrArg compl hE₀.symm)
variable (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a)
variable (b:C(I₀,ℂ))(hb:Proper (⋃i,disk E₀ i) b)
variable (α:J→lev G L (0+j))(β:J→lev G L 0)
variable (hA:PHom ((M.H (0+j)).symm∘α) (sourceCoreHomeo (j:=j) E hE∘actualGap E a ha))
variable (hB:PHom ((M.H 0).symm∘β) (targetCoreHomeo E₀ hE₀∘actualGap E₀ b hb))
variable (hProj:PHom (levelProj G L 0 j∘α) β)
def projectedPath:C(I₀,ℂ):=(⟨F^[j],hF.continuous.iterate j⟩:C(ℂ,ℂ)).comp a
include hF ha hE hE₀ in
theorem actual_projected_compact_proper:Proper (⋃i,disk E₀ i) (projectedPath hF j a):=by
  have he:(F^[j])⁻¹'(⋃i,disk E₀ i)=⋃i,disk E i:=by
    rw [←hE,←hE₀]
    simp [core]
  refine ⟨?_,?_,?_⟩
  · change F^[j] (a 0)∈⋃i,disk E₀ i
    exact show a 0∈(F^[j])⁻¹'(⋃i,disk E₀ i) from he.symm ▸ ha.1
  · change F^[j] (a 1)∈⋃i,disk E₀ i
    exact show a 1∈(F^[j])⁻¹'(⋃i,disk E₀ i) from he.symm ▸ ha.2.1
  · intro t ht ht' h
    exact ha.2.2 t ht ht' (he ▸ h)
variable (B₀:η→ℝ)(hB₀:∀i,1<B₀ i)(hDis:Pairwise (Disjoint on broad E₀ B₀))
include hF ha hb hA hB hProj hB₀ hDis in
theorem actual_projected_compact_Kahn_class:
    Hom (⋃i,disk E₀ i) (projectedPath hF j a) b:=by
  let E1:=sourceCoreHomeo (j:=j) E hE
  let E2:=targetCoreHomeo E₀ hE₀
  let a':=projectedPath hF j a
  have ha':Proper (⋃i,disk E₀ i) a':=actual_projected_compact_proper hF j E E₀ hE hE₀ a ha
  have hPath: (levelProj F K 0 j∘E1∘actualGap E a ha)=E2∘actualGap E₀ a' ha':=by
    funext t;apply Subtype.ext;rfl
  have hClass:=actual_project_same_proper_class M hF 0 j hA
  rw[hPath] at hClass
  have hBase:=phom_map_homeo (M.H 0).symm hProj
  have hFull:=phom_trans (phom_symm hClass) (phom_trans hBase hB)
  have hOpen:=phom_map_homeo E2.symm hFull
  have hEq₀:E2.symm∘(E2∘actualGap E₀ a' ha')=actualGap E₀ a' ha':=by
    funext t;exact E2.symm_apply_apply _
  have hEq₁:E2.symm∘(E2∘actualGap E₀ b hb)=actualGap E₀ b hb:=by
    funext t;exact E2.symm_apply_apply _
  rw[hEq₀,hEq₁] at hOpen
  obtain ⟨i,hi⟩:=mem_iUnion.1 ha'.1
  obtain ⟨k,hk⟩:=mem_iUnion.1 ha'.2.1
  have hi0:=actual_endpoint_on_circle E₀ a' ha' i 0 hi interior_near_zero
  have hk1:=actual_endpoint_on_circle E₀ a' ha' k 1 hk interior_near_one
  exact (actual_compact_kahn_open_equivalence E₀ B₀ hB₀ hDis a' b i k hi0 hk1 ha' hb).2 hOpen
end GeneralMultibrot.ActualPrimitiveProjectedCompactClass
#print axioms GeneralMultibrot.ActualPrimitiveProjectedCompactClass.actual_projected_compact_Kahn_class
