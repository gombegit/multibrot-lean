/- Forward physical-chart version of boundary QC correction,
matching the exact orientation used by Weak-class recovery. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryLimitHybridCorrection
public import Mathlib.Analysis.Calculus.Deriv.Inverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveBoundaryLimitHybridCorrection
namespace GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
set_option maxHeartbeats 1800000

theorem actual_boundary_weak_QC_to_hybrid
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈frontier (multibrotSet d))
    {K W:Set ℂ}(hK:IsClosed K)(hW:IsOpen W)(hKW:K⊆W)
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G W)
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)
    (hJ0:J 0=0)(hImg:J ''K=filledJuliaSet d a)
    (hConj:∀z∈W,J (G z)=criticalIter d a (J z)):
    ∃J':ℂ≃ₜℂ,∃β':BeltramiCoeff,IsQCAnalytic J' β'∧J' 0=0∧
      J' ''K=filledJuliaSet d a∧EqOn J' J Kᶜ∧
      (∀z∈W,J' (G z)=criticalIter d a (J' z))∧
      (∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J' z):=by
  have hJh:hJ.1.1.homeomorph (⇑J)=J:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ z
  obtain ⟨γ,hInv⟩:=hJ.inverse_isQCAnalytic
  rw[hJh] at hInv
  have hBack:J.symm '' filledJuliaSet d a=K:=by rw[←hImg,image_image];simp
  have hC:EqOn (conjugateIter d a J.symm) G W:=by
    intro z hz
    change J.symm (criticalIter d a (J z))=G z
    rw[←hConj z hz,J.symm_apply_apply]
  obtain ⟨P,γP,hP,hP0,hPImg,hPext,hPG,hPH⟩:=
    actual_boundary_QC_chart_hybrid_correction hd ha hInv hW (hBack.symm ▸ hKW) (hG.congr hC)
  let J':ℂ≃ₜℂ:=P.symm
  have hPh:hP.1.1.homeomorph (⇑P)=P:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ z
  obtain ⟨β',hJ'⟩:=hP.inverse_isQCAnalytic
  rw[hPh] at hJ'
  have hP0':P 0=0:=by
    rw[hP0]
    exact J.injective (by rw[J.apply_symm_apply,hJ0])
  have hJ'0:J' 0=0:=P.injective (by change P (P.symm 0)=P 0;rw[P.apply_symm_apply,hP0'])
  have hPImg':P '' filledJuliaSet d a=K:=hPImg.trans hBack
  have hJ'Img:J' '' K=filledJuliaSet d a:=by
    change P.symm ''K=_
    rw[←hPImg',image_image]
    simp
  have hExt:EqOn J' J Kᶜ:=by
    intro z hz
    have hJz:J z∉filledJuliaSet d a:=by
      intro h
      obtain ⟨w,hw,he⟩:=hImg.symm ▸ h
      exact hz (J.injective he ▸ hw)
    apply P.injective
    change P (P.symm z)=P (J z)
    rw[P.apply_symm_apply,hPext (subset_closure hJz),J.symm_apply_apply]
  have hC':∀z∈W,J' (G z)=criticalIter d a (J' z):=by
    intro z hz
    have hEq:conjugateIter d a P z=G z:=by rw[hPG];exact hC hz
    apply P.injective
    change P (P.symm (G z))=P (criticalIter d a (P.symm z))
    rw[P.apply_symm_apply]
    exact hEq.symm
  have hAE:∀ᵐ y:ℂ,y∈filledJuliaSet d a→DifferentiableAt ℂ J' (P y):=by
    filter_upwards[hPH,qc_good_differential hP] with y hhy hgood hy
    have hDiff:=hhy hy
    have hDer:deriv P y≠0:=by
      rw[←dz_eq_deriv_of_differentiableAt_complex hDiff]
      exact hgood.2.2.1
    have hPder:HasDerivAt (⇑P) (deriv P y) (P.symm (P y)):=by simpa using hDiff.hasDerivAt
    exact (hPder.of_local_left_inverse P.symm.continuous.continuousAt hDer
      (Filter.Eventually.of_forall P.apply_symm_apply)).differentiableAt
  have hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J' z:=by
    filter_upwards[ae_inverse_of_null_image P (qc_image_null hP) hAE] with z hz hzK
    obtain ⟨y,hy,he⟩:=hPImg'.symm ▸ hzK
    subst z
    simpa only[P.symm_apply_apply] using hz (by simpa only[P.symm_apply_apply] using hy)
  exact ⟨J',β',hJ',hJ'0,hJ'Img,hExt,hC',hHybrid⟩

end GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
