/- Actual physical model pullback tower yields a global affine
comparison. The common same-model hybrid chart is unchanged on
the literal filled set; no access or local connectivity is used.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveModelTowerPhysicalConformality
public import GeneralMultibrot.ActualPrimitiveMarkedExteriorPullbackLimit
public import GeneralMultibrot.ActualUniformGRTubingQC
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityMRMT hiding dz dzbar
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.ActualPrimitiveMarkedExteriorPullbackLimit
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
set_option maxHeartbeats 6500000

theorem actual_model_tower_affine_limit {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁:ℂ≃ₜℂ}{β₀ β₁:BeltramiCoeff}
    (hH₀:IsQCAnalytic H₀ β₀)(hH₁:IsQCAnalytic H₁ β₁)
    (hHy₀:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₀ z)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    {B:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{K:ℝ}(hK:1≤K)
    (hB:∀n,IsQCAnalytic (B n) (β n))(hBK:∀n,(β n).K≤K)
    (hId:∀n,EqOn (B n) id (filledJuliaSet d y))
    (hBU:∀n,B n ''(filledJuliaSet d y)ᶜ=(filledJuliaSet d y)ᶜ)
    {O:Set ℂ}(hO:O⊆(filledJuliaSet d y)ᶜ)(hON:O.Nonempty)
    (hStable:∀n,∀z∈O,B n z=B 0 z)
    (hExterior:∀w∉H₀ ''filledJuliaSet d y,∃W:Set ℂ,IsOpen W∧w∈W∧
      ∀ᶠ n in atTop,DifferentiableOn ℂ ((H₀.symm.trans (B n)).trans H₁) W):
    ∃F:ℂ≃ₜℂ,∃«λ»:ℂ,«λ»≠0∧(∀z,F z=«λ»*z+F 0)∧
      (∀z∈filledJuliaSet d y,F (H₀ z)=H₁ z)∧
      (∀z∈O,F (H₀ z)=H₁ (B 0 z)):=by
  let C (n:ℕ):ℂ≃ₜℂ:=(H₀.symm.trans (B n)).trans H₁
  let J:=H₀.symm.trans H₁
  let L:=H₀ ''filledJuliaSet d y
  have hL:IsCompact L:=(isCompact_filledJuliaSet hd y).image H₀.continuous
  have hH₀home:hH₀.1.1.homeomorph (⇑H₀)=H₀:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨δ,hInvNorm,hInv⟩:=hH₀.inverse_isQCAnalytic'
  have hInvK:δ.K≤β₀.K:=coeffK_mono hInvNorm
  rw[hH₀home] at hInv
  obtain ⟨η,hJ⟩:=qc_comp hH₁ hInv
  have hJQC:IsQCAnalytic J η:=hJ
  let M:=β₁.K*K*β₀.K
  have hM:1≤M:=one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le β₁.one_le_K hK) β₀.one_le_K
  have hCQC (n:ℕ):∃b:BeltramiCoeff,IsQCAnalytic (C n) b∧b.K≤M:=by
    obtain ⟨bI,hBI,hBIK⟩:=actual_qc_comp_bound (hB n) hInv
    obtain ⟨b,hCI,hCIK⟩:=actual_qc_comp_bound hH₁ hBI
    refine ⟨b,hCI,hCIK.trans ?_⟩
    dsimp[M]
    rw[mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBIK.trans
      (mul_le_mul (hBK n) hInvK (zero_le_one.trans δ.one_le_K) (zero_le_one.trans hK)))
      (zero_le_one.trans β₁.one_le_K)
  choose b hCQ hCM using hCQC
  have hCgeom (n:ℕ):IsQCGeometric (C n) M:=
    isQCGeometric_of_isQCAnalytic hM (normInf_bound_of_K_le hM (hCM n)) (hCQ n)
  have hJhyb:∀ᵐ w:ℂ,w∈L→DifferentiableAt ℂ J w:=by
    have hAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ J (H₀ z):=by
      filter_upwards[hHy₀,hHy₁,qc_good_differential hH₀] with z hz₀ hz₁ hgood hzK
      have h0:dzbar H₀ z=(0:ℂ)*dz H₀ z:=by rw[zero_mul];exact dzbar_eq_zero_of_differentiableAt_complex (hz₀ hzK)
      have h1:dzbar H₁ z=(0:ℂ)*dz H₁ z:=by rw[zero_mul];exact dzbar_eq_zero_of_differentiableAt_complex (hz₁ hzK)
      exact holomorphic_quotient_at (F:=H₁) (E:=H₀) (μ:=0) ((hz₁ hzK).restrictScalars ℝ) hgood.1 hgood.2.1 hgood.2.2.1
        (by simp) h1 h0
    filter_upwards[ae_inverse_of_null_image H₀ (qc_image_null hH₀) hAE] with w hw hwK
    obtain ⟨z,hz,rfl⟩:=hwK
    simpa only[H₀.symm_apply_apply] using hw (by simpa only[H₀.symm_apply_apply] using hz)
  have hEq:∀n,EqOn (C n) J L:=by
    intro n w hw
    obtain ⟨z,hz,rfl⟩:=hw
    change H₁ (B n (H₀.symm (H₀ z)))=H₁ (H₀.symm (H₀ z))
    rw[H₀.symm_apply_apply,hId n hz,id_eq]
  obtain ⟨x,hx⟩:=hON
  let p:=H₀ 0
  let q:=H₀ x
  let a:=H₁ 0
  let c:=H₁ (B 0 x)
  have hZero:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  have hpq:p≠q:=fun he=>hO hx ((H₀.injective he) ▸ hZero)
  have hac:a≠c:=fun he=>by
    have hBX:B 0 x∈(filledJuliaSet d y)ᶜ:=hBU 0 ▸ mem_image_of_mem (B 0) (hO hx)
    exact hBX ((H₁.injective he) ▸ hZero)
  have hp (n:ℕ):C n p=a:=by simp[C,p,a,hId n hZero]
  have hq (n:ℕ):C n q=c:=by simp[C,q,c,hStable n x hx]
  obtain ⟨φ,F,ν,hφ,hF,hFJ,hFJId,hFp,hFq,hFExt,«λ»,hLambdaArg,hAff⟩:=
    actual_marked_pullback_limit_affine hL hCgeom hpq hac hp hq hJQC hJhyb hEq hExterior
  refine ⟨F,«λ»,hLambdaArg,hAff,?_,?_⟩
  · intro z hz
    have he:=hFJId (mem_image_of_mem H₀ hz)
    change F (H₀ z)=H₁ (H₀.symm (H₀ z)) at he
    rwa[H₀.symm_apply_apply] at he
  · intro z hz
    have hEq':∀n,C n (H₀ z)=H₁ (B 0 z):=by intro n;simp[C,hStable n z hz]
    exact tendsto_nhds_unique_of_eventuallyEq (hFJ (H₀ z)).pt tendsto_const_nhds
      (Eventually.of_forall fun n=>hEq' (φ n))
end GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
