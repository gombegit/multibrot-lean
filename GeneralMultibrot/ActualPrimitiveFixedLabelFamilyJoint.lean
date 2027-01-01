/- Exact joint forward/inverse limits of all physical maps of one
constructed fixed-label projector. The first-exit reference never
moves; actual pointwise coefficient continuity and the checked
strong principal stability apply without any null-Julia premise.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalInterpolationJoint
public import GeneralMultibrot.ActualPrimitiveNormalizedMarkedJoint
public import GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
public import GeneralMultibrot.ActualPrimitiveFixedTowerPrincipalJoint
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
open GeneralMultibrot.ActualPrimitiveFixedTowerPrincipalJoint
open GeneralMultibrot.ActualPrimitivePhysicalInterpolationJoint
open GeneralMultibrot.ActualPrimitiveNormalizedMarkedJoint
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveFixedLabelFamilyJoint
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_fixed_label_family_joint
    {d:ℕ}(hd:2≤d){y:ℂ}{H:ℂ≃ₜℂ}(hH0:H 0=0)
    {b c h:ℝ}
    {P:Set E}{p₀:E}(hP:IsOpen P)(hp₀:p₀∈P)
    {C W:Set ℂ}(hC:IsCompact C)(hW:IsOpen W)(hCW:C⊆W)
    {M:E × ℂ→ℂ}(hM:AnalyticOnNhd ℂ M (P×ˢW))
    (hId:∀z∈W,M (p₀,z)=z)
    {χ:ℂ→ℝ}(hχ:∀z,χ z∈Icc (0:ℝ) 1)(hχ0:∀z∉C,χ z=0)
    {Φ D J:E→ℂ≃ₜℂ}{β:E→BeltramiCoeff}{u:E→ℂ}
    (hΦ:∀p∈P,∀z,Φ p z=z+χ z •(M (p,z)-z))
    (hD:∀p∈P,IsPrincipalSolution (β p) (D p))
    (hD0:D p₀=Homeomorph.refl ℂ)
    (hu:ContinuousAt u p₀)(hu0:u p₀=1)(hUn:∀p∈P,u p≠0)
    (hJ:∀p∈P,∀z,J p z=u p*(D p (H z)-D p (H 0)))
    (hSupp:∀p∈P,∀z∉{z:ℂ|matedGreen d y H z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β p).μ z=0):
    let B:={z:ℂ|matedGreen d y H z∈Icc b c}
    letI:CompactSpace B:=isCompact_iff_compactSpace.1 (isCompact_matedGreenSet hd y H isCompact_Icc)
    ∀{μ:E→C(B,ℂ)},ContinuousAt μ p₀→(∀p∈P,‖μ p‖≤1/3)→
      (∀p∈P,Tower (conjugateIter d y H) {z:ℂ|matedGreen d y H z<h}
        (refRotation (conjugateIter d y H)) (seedExt (μ p)) (β p).μ)→
      ∀{p:ℕ→E},(∀j,p j∈P)→Tendsto p atTop (𝓝 p₀)→
      (∀z,Joint (fun j=>⇑(Φ (p j))) id z)∧
      (∀z,Joint (fun j=>⇑(Φ (p j)).symm) id z)∧
      (∀z,Joint (fun j=>⇑(J (p j))) H z)∧
      ∀z,Joint (fun j=>⇑(J (p j)).symm) H.symm z:=by
  dsimp only
  let B:={z:ℂ|matedGreen d y H z∈Icc b c}
  have hBc:IsCompact B:=isCompact_matedGreenSet hd y H isCompact_Icc
  letI:CompactSpace B:=isCompact_iff_compactSpace.1 hBc
  intro μ hμ hμB hTower p hp hLim
  have hβB:∀q∈P,(β q).normInf≤(1/3:ℝ):=fun q hq=>
    (actual_fixed_tower_normBound hBc (μ q) (hTower q hq)).trans (hμB q hq)
  let L:={z:ℂ|matedGreen d y H z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  have hL:IsCompact L:=isCompact_matedGreenSet hd y H (isCompact_Icc.union isCompact_Icc)
  obtain ⟨R,hR⟩:=hL.isBounded.exists_norm_le
  have hOut:∀q∈P,∀z,R<‖z‖→(β q).μ z=0:=by
    intro q hq z hz
    apply hSupp q hq
    exact fun hLz=>hz.not_ge (hR z hLz)
  obtain ⟨hDU,hDJ,hDI⟩:=actual_fixed_seed_principal_joint
      hBc (by norm_num:0≤(1/3:ℝ)) (by norm_num:(1/3:ℝ)<1)
      (fun j=>hβB _ (hp j)) (hβB _ hp₀) (fun j=>hOut _ (hp j)) (hOut _ hp₀)
      (fun j=>hD _ (hp j)) (hD _ hp₀) (hμ.tendsto.comp hLim)
      (fun j=>hTower _ (hp j)) (hTower _ hp₀)
  rw[hD0] at hDJ hDI
  obtain ⟨hJu,hJi⟩:=actual_normalized_marked_joint hH0 hDJ hDI
    (by simpa [hu0] using! hu.tendsto.comp hLim) (fun j=>hUn _ (hp j)) (fun j=>hJ _ (hp j))
  obtain ⟨_,hΦJ,hΦI⟩:=actual_physical_interpolation_joint hP hp₀ hC hW hCW hM hId hχ hχ0
    hp hLim (fun j=>hΦ _ (hp j))
  exact ⟨hΦJ,hΦI,hJu,hJi⟩
end GeneralMultibrot.ActualPrimitiveFixedLabelFamilyJoint
