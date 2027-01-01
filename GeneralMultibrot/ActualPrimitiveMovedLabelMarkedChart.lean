/- Actual normalized global marked output from a transported first-exit
principal map. Hybrid conformality is on the full actual moving fill,
not on a model-independent null set. Normalized degree jet comes
from the SAME literal Tan output. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedProjectorHybrid
public import GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
public import GeneralMultibrot.ActualPrimitiveMovedLabelExteriorMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveMatedProjectorHybrid
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
open GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveMovedLabelMarkedChart
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_moved_label_marked_chart
    {d:ℕ}(hd:2≤d)(y:ℂ){R D:ℂ≃ₜℂ}{βR βD:BeltramiCoeff}
    (hR:IsQCAnalytic R βR)(hD:IsPrincipalSolution βD D)
    (hRy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ R z)
    {h:ℝ}(hh:0<h){α ν:ℂ→ℂ}
    (hTower:Tower (conjugateIter d y R) {z|matedGreen d y R z<h} α ν βD.μ)
    (hHol:DifferentiableOn ℂ ((D)∘conjugateIter d y R∘D.symm)
      (D '' {z|matedGreen d y R z<h}))
    {u:ℂ}(hu:u≠0){W:Set ℂ}(hW:IsOpen W)(hW0:(0:ℂ)∈W)
    (g:Tan d W)
    (hg:∀z∈closure W,fn g z=u*(D (conjugateIter d y R (D.symm (D (R 0)+u⁻¹*z)))-D (R 0))):
    ∃J:ℂ≃ₜℂ,∃κ:BeltramiCoeff,IsQCAnalytic J κ∧
      (∀z,J z=u*(D (R z)-D (R 0)))∧J 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ J z)∧
      DifferentiableOn ℂ (conjugateIter d y J) (J '' {z|greenPotential d y z<h})∧
      Nrm d (conjugateIter d y J)∧
      EqOn (fn g) (conjugateIter d y J) (closure W):=by
  let N:ℂ≃ₜℂ:=(Homeomorph.addRight (-D (R 0))).trans (Homeomorph.mulLeft₀ u hu)
  let J:ℂ≃ₜℂ:=(R.trans D).trans N
  have hN(z:ℂ):N z=u*(z-D (R 0)):=by simp[N,sub_eq_add_neg]
  have hJ(z:ℂ):J z=u*(D (R z)-D (R 0)):=hN _
  have hNi(z:ℂ):N.symm z=D (R 0)+u⁻¹*z:=by
    apply N.injective
    rw[N.apply_symm_apply,hN]
    have he:D (R 0)+u⁻¹*z-D (R 0)=u⁻¹*z:=by ring
    rw[he,←mul_assoc,mul_inv_cancel₀ hu,one_mul]
  obtain ⟨γ,hγ,_⟩:=actual_affine_K_one hu (-(u*D (R 0)))
  have hNqc:IsQCAnalytic N γ:=by
    convert hγ using 1
    funext z;rw[hN];ring
  obtain ⟨«λ»,hLambdaArg⟩:=qc_comp hD.isQCAnalytic hR
  obtain ⟨κ,hκ⟩:=qc_comp hNqc hLambdaArg
  have hQC:IsQCAnalytic J κ:=hκ
  have hHy:=actual_mated_projector_hybrid hd y hR hD.isQCAnalytic hRy hh hTower hu
  have hRet:∀z,conjugateIter d y J z=u*(D (conjugateIter d y R (D.symm (D (R 0)+u⁻¹*z)))-D (R 0)):=by
    intro z
    change N (D (R (criticalIter d y (R.symm (D.symm (N.symm z))))))=_
    rw[hN,hNi]
    rfl
  have hMap:MapsTo N.symm (J '' {z|greenPotential d y z<h})
      (D '' {z|matedGreen d y R z<h}):=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨R z,by simpa[matedGreen] using hz,(N.symm_apply_apply (D (R z))).symm⟩
  have hnD:Differentiable ℂ (fun z:ℂ=>D (R 0)+u⁻¹*z):=by fun_prop
  have hConjHol:DifferentiableOn ℂ (conjugateIter d y J) (J '' {z|greenPotential d y z<h}):=by
    have hMap':MapsTo (fun z:ℂ=>D (R 0)+u⁻¹*z) (J '' {z|greenPotential d y z<h})
        (D '' {z|matedGreen d y R z<h}):=by simpa only[←hNi] using hMap
    have h:=(((hHol.comp hnD.differentiableOn hMap').sub_const (D (R 0))).const_mul u)
    exact h.congr (fun z hz=>hRet z)
  have hEq:EqOn (fn g) (conjugateIter d y J) (closure W):=
    fun z hz=>(hg z hz).trans (hRet z).symm
  have hNrm:Nrm d (conjugateIter d y J):=by
    have hh:=fn_nrm (by omega:d>0) hW hW0 g
    apply hh.congr'
    · filter_upwards[hW.mem_nhds hW0] with z hz
      rw[hEq (subset_closure hz),hEq (subset_closure hW0)]
    · exact EventuallyEq.rfl
  exact ⟨J,κ,hQC,hJ,by rw[hJ,sub_self,mul_zero],by rw [show (⇑J:ℂ→ℂ) = (fun z => u*(D (R z)-D (R 0))) from funext hJ]; exact hHy.1,hConjHol,hNrm,hEq⟩

end GeneralMultibrot.ActualPrimitiveMovedLabelMarkedChart
