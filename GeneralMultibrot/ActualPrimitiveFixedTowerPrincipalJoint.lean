/- The fixed reference first-exit tower is pointwise continuous
in its literal compact seed. Combining the already proved
Ahlfors--Bers stability gives global uniform forward principal
convergence and joint inverse convergence at ANY fixed reference
seed, not just hyperbolic labels or exterior evaluation points.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
public import GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveFixedTowerPrincipalJoint

theorem actual_fixed_tower_pointwise_limit
    {Q:ℂ→ℂ}{A:Set ℂ}{α:ℂ→ℂ}{u:ℕ→ℂ→ℂ}{u₀:ℂ→ℂ}
    {b:ℕ→ℂ→ℂ}{b₀:ℂ→ℂ}
    (hT:∀j,Tower Q A α (u j) (b j))(hT₀:Tower Q A α u₀ b₀)
    (hU:∀z,Tendsto (fun j=>u j z) atTop (𝓝 (u₀ z))):
    ∀z,Tendsto (fun j=>b j z) atTop (𝓝 (b₀ z)):=by
  intro z
  by_cases hStay:∀n,Q^[n] z∈A
  · have he:∀j,b j z=0:=fun j=>(hT j).stay z hStay
    rw[hT₀.stay z hStay]
    exact tendsto_const_nhds.congr (fun j=>(he j).symm)
  have hFinite:∀n w,Q^[n] w∉A→Tendsto (fun j=>b j w) atTop (𝓝 (b₀ w)):=by
    intro n
    induction n with
    |zero=>
      intro w hw
      have hw':w∉A:=by simpa using hw
      rw[hT₀.out w hw']
      exact (hU w).congr fun j=>((hT j).out w hw').symm
    |succ n ih=>
      intro w hw
      by_cases hIn:w∈A
      · have hw':Q^[n] (Q w)∉A:=by rwa[←iterate_succ_apply]
        rw[hT₀.inn w hIn]
        exact ((ih _ hw').const_mul (α w)).congr fun j=>((hT j).inn w hIn).symm
      · rw[hT₀.out w hIn]
        exact (hU w).congr fun j=>((hT j).out w hIn).symm
  push_neg at hStay
  obtain ⟨n,hn⟩:=hStay
  exact hFinite n z hn

theorem actual_fixed_seed_principal_joint
    {Q:ℂ→ℂ}{A K:Set ℂ}(hK:IsCompact K){α:ℂ→ℂ}
    {E:ℕ→ℂ≃ₜℂ}{E₀:ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{β₀:BeltramiCoeff}
    {R k:ℝ}(hk:0≤k)(hk1:k<1)
    (hNorm:∀j,(β j).normInf≤k)(hNorm₀:β₀.normInf≤k)
    (hSupp:∀j z,R<‖z‖→(β j).μ z=0)(hSupp₀:∀z,R<‖z‖→β₀.μ z=0)
    (hP:∀j,IsPrincipalSolution (β j) (E j))(hP₀:IsPrincipalSolution β₀ E₀):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{u:ℕ→C(K,ℂ)}{u₀:C(K,ℂ)},
      Tendsto u atTop (𝓝 u₀)→
      (∀j,Tower Q A α (seedExt (u j)) (β j).μ)→
      Tower Q A α (seedExt u₀) β₀.μ→
      TendstoUniformly (fun j=>⇑(E j)) (⇑E₀) atTop∧
      (∀z,Joint (fun j=>⇑(E j)) (⇑E₀) z)∧
      ∀z,Joint (fun j=>⇑(E j).symm) (⇑E₀.symm) z:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro u u₀ hU hT hT₀
  have hSeed:∀z,Tendsto (fun j=>seedExt (u j) z) atTop (𝓝 (seedExt u₀ z)):=by
    intro z
    by_cases hz:z∈K
    · let w:K:=⟨z,hz⟩
      have he:Tendsto (fun j=>u j w) atTop (𝓝 (u₀ w)):=
        (continuous_eval_const w).continuousAt.tendsto.comp hU
      rw[show seedExt u₀ z=u₀ w from seedExt_mem u₀ w]
      exact he.congr fun j=>(seedExt_mem (u j) w).symm
    · rw[seedExt_out _ hz]
      exact tendsto_const_nhds.congr fun j=>(seedExt_out (u j) hz).symm
  have hAE:∀ᵐ z:ℂ,Tendsto (fun j=>(β j).μ z) atTop (𝓝 (β₀.μ z)):=
    Eventually.of_forall (actual_fixed_tower_pointwise_limit hT hT₀ hSeed)
  exact actual_strong_principal_joint hk hk1 hNorm hNorm₀ hSupp hSupp₀ hAE hP hP₀
end GeneralMultibrot.ActualPrimitiveFixedTowerPrincipalJoint
