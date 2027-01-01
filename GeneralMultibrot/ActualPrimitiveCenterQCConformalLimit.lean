/- The two consecutive marked pullback comparisons may have different
subsequential limits a priori. Null Julia boundary and eventual
Fatou/exterior holomorphy make BOTH affine; the same two physical
critical anchors then make them identical, so the actual polynomial
equation survives without an exterior normalization. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
public import GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
public import GeneralMultibrot.ActualPrimitiveCenterJuliaNull

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
open GeneralMultibrot.ActualPrimitiveCenterJuliaNull
namespace GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
set_option maxHeartbeats 6000000
set_option autoImplicit false

/-- Holomorphy pulls back across the actual critical point: off zero
use the local holomorphic inverse, then use the actual weak gradient
and the single-point null set. -/
theorem actual_qc_polynomial_lift_holomorphic {d:ℕ}(hd:2≤d){a c:ℂ}
    {H J:ℂ→ℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hEq:∀z,criticalIter d c (J z)=H (criticalIter d a z))
    {U:Set ℂ}(hU:IsOpen U)(hH:DifferentiableOn ℂ H U):
    DifferentiableOn ℂ J ((criticalIter d a)⁻¹' U):=by
  let V: Set ℂ := (criticalIter d a)⁻¹' U
  have hVo:IsOpen V:=hU.preimage (by fun_prop[criticalIter])
  have hOff:∀z∈V,z≠0→DifferentiableAt ℂ J z:=by
    intro z hz hz0
    have hJz:J z≠0:=fun he=>hz0 (hJ.1.1.injective (he.trans hJ0.symm))
    have hF:AnalyticAt ℂ (criticalIter d c) (J z):=by
      unfold criticalIter;fun_prop
    have hF':deriv (criticalIter d c) (J z)≠0:=by
      rw[(hasDerivAt_criticalIter d c (J z)).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hJz)
    have hS:=hF.hasStrictDerivAt
    have hInv:=(hS.to_localInverse hF').hasDerivAt.differentiableAt
    have hG:DifferentiableAt ℂ (fun w=>H (criticalIter d a w)) z:=
      (hH.differentiableAt (hU.mem_nhds hz)).comp z (by fun_prop[criticalIter])
    rw[hEq z] at hInv
    have hD:=hInv.comp z hG
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards[hJ.1.1.continuous.continuousAt.eventually (hS.eventually_left_inverse hF')] with w hw
    simpa only[Function.comp_apply,←hEq w] using hw.symm
  have hAE:∀ᵐ z:ℂ,z∈V→DifferentiableAt ℂ J z:=by
    filter_upwards[measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0:ℂ))] with z hz hzV
    exact hOff z hzV (fun he=>hz he)
  have hWeak:WeakActualGradientOn J V:=by
    intro φ hφ hcs hsub v
    exact qc_weakActualGradient hJ φ hφ hcs (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex hVo hJ.1.1.continuous.continuousOn hWeak hAE

/-- Any uniformly QC subsequential limit satisfying the eventual
holomorphic neighborhoods off one compact null set is affine. -/
theorem actual_qc_limit_null_boundary_affine {L:Set ℂ}(hL:IsCompact L)(hNull:volume L=0)
    {A:ℕ→ℂ→ℂ}{K:ℝ}{E:ℂ→ℂ}(hE:IsQCGeometric E K)
    (hLim:TendstoLocallyUniformly A E atTop)
    (hHol:∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ n in atTop,DifferentiableOn ℂ (A n) U):
    ∃«λ»:ℂ,«λ»≠0∧∀z,E z=«λ»*z+E 0:=by
  let T:=hE.2.1.isHomeomorph.homeomorph E
  have hT:(⇑T:ℂ→ℂ)=E:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨β,_,hβ⟩:=isQCAnalytic_of_isQCGeometric hE.1 hE
  have hTQ:IsQCAnalytic T β:=hT.symm ▸ hβ
  have hD:DifferentiableOn ℂ T Lᶜ:=by
    intro z hz
    obtain ⟨U,hU,hzU,hA⟩:=hHol z hz
    have hL':TendstoLocallyUniformlyOn A E atTop U:=hLim.tendstoLocallyUniformlyOn
    have hd: DifferentiableAt ℂ E z:=(hL'.differentiableOn hA hU).differentiableAt (hU.mem_nhds hzU)
    rw[hT];exact hd.differentiableWithinAt
  have hAE:∀ᵐ z:ℂ,z∈L→DifferentiableAt ℂ T z:=by
    filter_upwards[measure_eq_zero_iff_ae_notMem.1 hNull] with z hz hzL
    exact False.elim (hz hzL)
  obtain ⟨«λ»,hLambdaArg,hAff⟩:=actual_hybrid_external_glued_affine hL hTQ hTQ
    (fun _ _=>rfl) hAE hD
  exact ⟨«λ»,hLambdaArg,fun z=>by simpa[hT] using hAff z⟩

theorem actual_center_pair_qc_limit_rotation {d:ℕ}(hd:2≤d){a c:ℂ}(ha:a≠0)(hc:c≠0)
    {L:Set ℂ}(hL:IsCompact L)(hNull:volume L=0)
    {A B:ℕ→ℂ→ℂ}{K:ℝ}(hA:∀j,IsQCGeometric (A j) K)(hB:∀j,IsQCGeometric (B j) K)
    (hA0:∀j,A j 0=0)(hB0:∀j,B j 0=0)(hAa:∀j,A j a=c)(hBa:∀j,B j a=c)
    (hEq:∀j z,criticalIter d c (B j z)=A j (criticalIter d a z))
    (hAH:∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ j in atTop,DifferentiableOn ℂ (A j) U)
    (hBH:∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ j in atTop,DifferentiableOn ℂ (B j) U):
    ∃ζ:ℂ,ζ^(d-1)=1∧c=ζ*a:=by
  obtain ⟨σ,E,hσ,hE,hEL⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hA (Ne.symm ha) (Ne.symm hc) hA0 hAa
  obtain ⟨τ,F,hτ,hF,hFL⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric
    (fun j=>hB (σ j)) (Ne.symm ha) (Ne.symm hc) (fun j=>hB0 (σ j)) (fun j=>hBa (σ j))
  have hEJ0:∀z,Joint (fun j=>A (σ j)) E z:=
    (actual_joint_iff_local hE.2.1.isHomeomorph.continuous).1 hEL
  have hEJ:∀z,Joint (fun j=>A (σ (τ j))) E z:=
    fun z=>(hEJ0 z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hEL':TendstoLocallyUniformly (fun j=>A (σ (τ j))) E atTop:=
    (actual_joint_iff_local hE.2.1.isHomeomorph.continuous).2 hEJ
  have hFJ:∀z,Joint (fun j=>B (σ (τ j))) F z:=
    (actual_joint_iff_local hF.2.1.isHomeomorph.continuous).1 hFL
  have hC:=hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have hAH':∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ j in atTop,DifferentiableOn ℂ (A (σ (τ j))) U:=by
    intro z hz
    obtain ⟨U,hU,hzU,hH⟩:=hAH z hz
    exact ⟨U,hU,hzU,hC.eventually hH⟩
  have hBH':∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ j in atTop,DifferentiableOn ℂ (B (σ (τ j))) U:=by
    intro z hz
    obtain ⟨U,hU,hzU,hH⟩:=hBH z hz
    exact ⟨U,hU,hzU,hC.eventually hH⟩
  obtain ⟨ζ,hζ,hζE⟩:=actual_qc_limit_null_boundary_affine hL hNull hE hEL' hAH'
  obtain ⟨ξ,hξ,hξF⟩:=actual_qc_limit_null_boundary_affine hL hNull hF hFL hBH'
  have hE0:E 0=0:=tendsto_nhds_unique_of_eventuallyEq (hEJ 0).pt tendsto_const_nhds
    (Eventually.of_forall fun j=>hA0 (σ (τ j)))
  have hF0:F 0=0:=tendsto_nhds_unique_of_eventuallyEq (hFJ 0).pt tendsto_const_nhds
    (Eventually.of_forall fun j=>hB0 (σ (τ j)))
  have hEa:E a=c:=tendsto_nhds_unique_of_eventuallyEq (hEJ a).pt tendsto_const_nhds
    (Eventually.of_forall fun j=>hAa (σ (τ j)))
  have hFa:F a=c:=tendsto_nhds_unique_of_eventuallyEq (hFJ a).pt tendsto_const_nhds
    (Eventually.of_forall fun j=>hBa (σ (τ j)))
  have hζa:ζ*a=c:=by simpa[hE0] using (hζE a).symm.trans hEa
  have hξa:ξ*a=c:=by simpa[hF0] using (hξF a).symm.trans hFa
  have he:ζ=ξ:=mul_right_cancel₀ ha (hζa.trans hξa.symm)
  have hConj:∀z,criticalIter d c (F z)=E (criticalIter d a z):=by
    intro z
    have hT:Tendsto (fun j=>criticalIter d c (B (σ (τ j)) z)) atTop (𝓝 (criticalIter d c (F z))):=
      ((show Continuous (criticalIter d c) by fun_prop[criticalIter]).tendsto _).comp (hFJ z).pt
    exact tendsto_nhds_unique_of_eventuallyEq hT (hEJ (criticalIter d a z)).pt
      (Eventually.of_forall fun j=>hEq (σ (τ j)) z)
  have hLead:=hConj 1
  rw [hξF 1, hζE (criticalIter d a 1)] at hLead
  simp only[hF0,hE0,add_zero,←he,criticalIter,one_pow,mul_one,mul_add,hζa] at hLead
  have hPow:ζ^d=ζ:=by linear_combination hLead
  have hPow':ζ^(d-1)*ζ=1*ζ:=by
    rw[←pow_succ,show d-1+1=d by omega,hPow,one_mul]
  exact ⟨ζ,mul_right_cancel₀ hζ hPow',hζa.symm⟩

end GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
