/- Actual marked same-y hybrid class of the SAME Banach output.
Preserves the inserted polynomial's actual critical anchor and
filled set, using the actual normalized QC conjugacy H_p.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedProjectorHybrid
public import GeneralMultibrot.ActualPrimitiveMatedProjectorCoreCapture
public import GeneralMultibrot.ActualPrimitiveNormalizedMating
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedProjectorHybrid
open GeneralMultibrot.ActualPrimitiveMatedProjectorCoreCapture
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveMatedProjectorMarked
set_option autoImplicit false
set_option maxHeartbeats 5500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_projector_same_marked_y
    {d:ℕ}(hd:2≤d)(a:ℂ)
    {R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ R z)
    {b c h l:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcl:c/(d:ℝ)<l)(hlh:l<h)
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    (β:E→BeltramiCoeff)(F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hD:∀p∈P,IsQCAnalytic (D p) (β p)∧(⇑(D p):ℂ→ℂ)=F p)
    (hD0:D p₀=Homeomorph.refl ℂ)
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
      (P×ˢ {z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ))
    {ν:E→ℂ→ℂ}{α:ℂ→ℂ}
    (hT:∀p∈P,Tower (conjugateIter d a R) {z|matedGreen d a R z<h} α (ν p) (β p).μ)
    (u:E→ℂ)(hu:ContinuousAt u p₀)(hu0:u p₀≠0)
    (hA:ContinuousAt (fun p=>D p (R 0)) p₀)
    {W:Set ℂ}(hW:IsOpen W)(hWs:IsSimplyConnected W)
    (hRoom:∀z,matedGreen d a R z=l→u p₀*(z-R 0)∈W)
    (g:E→Tan d W)
    (hG:∀p∈P,∀z∈closure W,
      fn (g p) z=u p*(D p (conjugateIter d a R ((D p).symm (D p (R 0)+(u p)⁻¹*z)))-D p (R 0))):
    ∀ᶠ p in 𝓝 p₀,∃H:ℂ≃ₜℂ,∃κ:BeltramiCoeff,
      IsQCAnalytic H κ∧(∀z,H z=u p*(D p (R z)-D p (R 0)))∧H 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ H z)∧
      H '' filledJuliaSet d a⊆W∧
      (∀z,H z∈closure W→fn (g p) (H z)=H (criticalIter d a z)) := by
  have hCore:=actual_mated_projector_core_capture hd (a:=a) R hh hhb hbc hcl hlh hP hp₀
    F D hF (fun p hp=>(hD p hp).2) hD0 u hu hu0 hA hW hWs hRoom
  filter_upwards[hP.mem_nhds hp₀,hu.eventually_ne hu0,hCore] with p hp hpu hCapture
  let N:ℂ≃ₜℂ:=(Homeomorph.addRight (-D p (R 0))).trans (Homeomorph.mulLeft₀ (u p) hpu)
  let H:=R.trans ((D p).trans N)
  have hH(z:ℂ):H z=u p*(D p (R z)-D p (R 0)):=by simp[H,N,sub_eq_add_neg]
  have hN(z:ℂ):N z=u p*(z-D p (R 0)):=by simp[N,sub_eq_add_neg]
  obtain ⟨η,hη,_⟩:=actual_affine_K_one hpu (-(u p*D p (R 0)))
  have hNqc:IsQCAnalytic N η:=by
    convert hη using 1
    funext z;rw[hN];ring
  obtain ⟨ω,hω⟩:=qc_comp (hD p hp).1 hR
  obtain ⟨κ,hκ⟩:=qc_comp hNqc hω
  have hHqc:IsQCAnalytic H κ:=hκ
  have hAE:=actual_mated_projector_hybrid hd a hR (hD p hp).1 hHybrid hh (hT p hp) hpu
  refine ⟨H,κ,hHqc,hH,by rw[hH,sub_self,mul_zero],?_,?_,?_⟩
  · rw [show (⇑H:ℂ→ℂ) = (fun z => u p*(D p (R z)-D p (R 0))) from funext hH]
    exact hAE.1
  · rintro _ ⟨z,hz,rfl⟩
    rw[hH]
    exact hCapture ⟨z,hz,rfl⟩
  · intro z hz
    rw[hG p hp _ hz,hH z,hH (criticalIter d a z)]
    have hInside:D p (R 0)+(u p)⁻¹*(u p*(D p (R z)-D p (R 0)))=D p (R z):=by
      rw[inv_mul_cancel_left₀ hpu];ring
    rw[hInside,(D p).symm_apply_apply]
    simp only[conjugateIter,R.symm_apply_apply]
end GeneralMultibrot.ActualPrimitiveMatedProjectorMarked
