/- Same fixed-source principal/holomorphic return theorem for the
actual mated reference R f_a R⁻¹ and its literal Green coordinate
G_a ∘ R⁻¹. No assumption that external class is the polynomial class.
The compact support of the actual first-exit β is narrowed before
exterior Cauchy recovery. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitiveFixedReferenceGreenGaps
open GeneralMultibrot.ActualPrimitivePrincipalJointExterior
open GeneralMultibrot.ActualPrimitiveMatedReferenceLocalReturn
open GeneralMultibrot.ActualMRMTL2Operators
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- Integrated branch at fixed y: actual initially mated reference
R f_y R⁻¹, actual holomorphic return on its Green cap, holomorphic
seed on a strict fundamental band; choose actual principal solution,
get holomorphic conjugated degree-d return and joint exterior
holomorphic dependence on the complement of its refined support. -/
theorem actual_fixed_mated_green_reference_full
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {d:ℕ}(hd:2≤d)(a:ℂ){R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ)
    {b c h:ℝ}(h0:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h)
    (hQ:DifferentiableOn ℂ (conjugateIter d a R) {z:ℂ|matedGreen d a R z<h})
    {K:Set ℂ}(hK:IsCompact K)(hKB:K⊆{z:ℂ|matedGreen d a R z∈Icc b c})
    {P:Set E}(hP:IsOpen P):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→(∀p∈P,‖μ p‖<1)→
    ∃β:E→BeltramiCoeff,∃F:E→ℂ→ℂ,∃D:E→ℂ≃ₜℂ,
      (∀p∈P,IsPrincipalSolution (β p) (F p)∧(⇑(D p):ℂ→ℂ)=F p)∧
      (∀p∈P,DifferentiableOn ℂ ((D p)∘conjugateIter d a R∘(D p).symm)
        ((D p) '' {z:ℂ|matedGreen d a R z<h}))∧
      (∀p∈P,Tower (conjugateIter d a R) {z:ℂ|matedGreen d a R z<h}
        (refRotation (conjugateIter d a R)) (seedExt (μ p)) (β p).μ)∧
      (∀p∈P,∀z∉{z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β p).μ z=0)∧
      (∀p∈P,μ p=0→F p=id)∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
        (P×ˢ({z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)):=
by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hsmall
  let A:={z:ℂ|matedGreen d a R z<h}
  let L₀:={z:ℂ|matedGreen d a R z∈Icc 0 c}
  let L:={z:ℂ|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  have hA:IsOpen A:=isOpen_lt (matedGreen_continuous hd a R) continuous_const
  have hL₀:IsCompact L₀:=isCompact_matedGreenSet hd a R isCompact_Icc
  have hAL:A⊆L₀:=fun z hz=>⟨matedGreen_nonneg hd a R z,(lt_trans hz hhb).le.trans hbc⟩
  have hKL:K⊆L₀:=fun z hz=>⟨matedGreen_nonneg hd a R z,(hKB hz).2⟩
  obtain ⟨β,F,hβ,hF,hT,hSupp₀⟩:=actual_fixed_reference_principal
    (continuous_conjugateIter d a R).measurable hA.measurableSet hK hL₀ hAL hKL hμ hsmall
  have hL:IsCompact L:=isCompact_matedGreenSet hd a R (isCompact_Icc.union isCompact_Icc)
  have hSupp:∀p∈P,∀z∉L,(β p).μ z=0:=by
    intro p hp z hz
    by_contra hn
    exact hz (actual_mated_green_seed_support hd a R (μ p) hKB (hT p hp) z hn)
  classical
  let D(p:E):ℂ≃ₜℂ:=if hp:p∈P then (hF p hp).isQCAnalytic.1.1.homeomorph (F p) else Homeomorph.refl ℂ
  have hDF:∀p∈P,(⇑(D p):ℂ→ℂ)=F p:=by
    intro p hp;dsimp[D];rw[dite_eq_left hp];funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hDQ:∀p∈P,IsQCAnalytic (D p) (β p):=fun p hp=>(hDF p hp).symm ▸ (hF p hp).isQCAnalytic
  refine ⟨β,F,D,fun p hp=>⟨hF p hp,hDF p hp⟩,?_,hT,hSupp,?_,actual_principal_joint_exterior hP β F hF hβ hL hSupp⟩
  · intro p hp
    exact actual_mated_local_invariant_conjugate hd hR (hDQ p hp) hA hQ (hT p hp)
  · intro p hp hz
    have hSeedZero:seedExt (μ p)=0:=by
      rw[hz];funext z
      by_cases hzK:z∈K
      · change seedExt (0:C(K,ℂ)) (⟨z,hzK⟩:K)=0
        rw[seedExt_mem];rfl
      · exact seedExt_out _ hzK
    have hZeroT:Tower (conjugateIter d a R) A (refRotation (conjugateIter d a R)) (seedExt (μ p)) 0:=by
      rw[hSeedZero];constructor <;> intro z hz <;> simp
    have hβ0:(β p).μ=0:=tower_unique (hT p hp) hZeroT
    obtain ⟨r,u,M,hr,hrTop,hu,huSupp,huEq,hFeq⟩:=hF p hp
    have hu0:u=ᵐ[volume] (fun _=>0):=by
      filter_upwards[huEq] with z hz
      simpa[hβ0] using hz
    funext z
    rw[hFeq]
    have hC:cauchyTransform u z=0:=by
      unfold cauchyTransform
      have hInt:(∫w:ℂ,u w/(w-z) ∂volume)=0:=by
        calc
          _ = ∫w:ℂ,(0:ℂ) ∂volume:=integral_congr_ae (hu0.mono fun w hw=>by rw[hw,zero_div])
          _ = 0:=by simp
      rw[hInt,mul_zero]
    simp[hC]

end GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
