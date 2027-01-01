/- Fixed LABEL and fixed genuine inverse tower: varying the
analytic physical seed gives pointwise coefficient convergence
everywhere. The checked strong MRMT principal stability upgrades
it to both-direction joint convergence at an arbitrary parameter
of the common ball, not merely at its undeformed base. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
public import GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
open GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveFixedTowerPrincipalJointAtPoint
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_fixed_tower_difference_bound
    {Q:ℂ→ℂ}{A K:Set ℂ}(hK:IsCompact K)
    {β₁ β₂:BeltramiCoeff}:
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀(ν₁ ν₂:C(K,ℂ)),
      Tower Q A (refRotation Q) (seedExt ν₁) β₁.μ→
      Tower Q A (refRotation Q) (seedExt ν₂) β₂.μ→
      ∀z,‖β₁.μ z-β₂.μ z‖≤‖ν₁-ν₂‖:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro ν₁ ν₂ h₁ h₂
  have hSeed(z:ℂ):‖seedExt ν₁ z-seedExt ν₂ z‖≤‖ν₁-ν₂‖:=by
    by_cases hz:z∈K
    · change ‖seedExt ν₁ (⟨z,hz⟩:K)-seedExt ν₂ (⟨z,hz⟩:K)‖≤_
      rw[seedExt_mem,seedExt_mem]
      exact (ν₁-ν₂).norm_coe_le_norm _
    · rw[seedExt_out _ hz,seedExt_out _ hz,sub_self,norm_zero]
      exact norm_nonneg _
  have hFin:∀n z,Q^[n] z∉A→‖β₁.μ z-β₂.μ z‖≤‖ν₁-ν₂‖:=by
    intro n
    induction n with
    | zero=>intro z hz;rw[h₁.out z hz,h₂.out z hz];exact hSeed z
    | succ n ih=>
      intro z hz
      by_cases hza:z∈A
      · have hNext:Q^[n] (Q z)∉A:=by rwa[←iterate_succ_apply]
        rw[h₁.inn z hza,h₂.inn z hza,←mul_sub,norm_mul]
        exact (mul_le_mul (refRotation_bound Q z) (ih _ hNext) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      · rw[h₁.out z hza,h₂.out z hza];exact hSeed z
  intro z
  by_cases hs:∀n,Q^[n] z∈A
  · rw[h₁.stay z hs,h₂.stay z hs,sub_self,norm_zero]
    exact norm_nonneg _
  · push_neg at hs
    obtain ⟨n,hn⟩:=hs
    exact hFin n z hn

theorem actual_fixed_tower_principal_joint_at_point
    {Q:ℂ→ℂ}{A K:Set ℂ}(hK:IsCompact K)
    {β:ℕ→BeltramiCoeff}{β₀:BeltramiCoeff}
    {D:ℕ→ℂ≃ₜℂ}{D₀:ℂ≃ₜℂ}{R k:ℝ}
    (hk:0≤k)(hk1:k<1)
    (hB:∀j,(β j).normInf≤k)(hB₀:β₀.normInf≤k)
    (hSupp:∀j z,R<‖z‖→(β j).μ z=0)(hSupp₀:∀z,R<‖z‖→β₀.μ z=0)
    (hD:∀j,IsPrincipalSolution (β j) (D j))(hD₀:IsPrincipalSolution β₀ D₀):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{ν:ℕ→C(K,ℂ)}{ν₀:C(K,ℂ)},Tendsto ν atTop (𝓝 ν₀)→
      (∀j,Tower Q A (refRotation Q) (seedExt (ν j)) (β j).μ)→
      Tower Q A (refRotation Q) (seedExt ν₀) β₀.μ→
      (∀z,Joint (fun j=>⇑(D j)) D₀ z)∧
      ∀z,Joint (fun j=>⇑((D j).symm)) D₀.symm z:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro ν ν₀ hν hTw hTw₀
  have hDiff:∀z,Tendsto (fun j=>(β j).μ z) atTop (𝓝 (β₀.μ z)):=by
    intro z
    have hZero:Tendsto (fun j=>‖ν j-ν₀‖) atTop (𝓝 0):=by simpa using (hν.sub (tendsto_const_nhds (x := ν₀))).norm
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards[hZero.eventually_mem (Iio_mem_nhds hε)] with j hj
    rw[dist_eq_norm]
    exact (actual_fixed_tower_difference_bound hK (ν j) ν₀ (hTw j) hTw₀ z).trans_lt hj
  exact (actual_strong_principal_joint hk hk1 hB hB₀ hSupp hSupp₀
    (Eventually.of_forall hDiff) hD hD₀).2

end GeneralMultibrot.ActualPrimitiveFixedTowerPrincipalJointAtPoint
