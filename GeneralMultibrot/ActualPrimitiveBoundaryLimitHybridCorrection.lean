/- A genuine QC limit over a boundary model can be upgraded to a
hybrid chart with the EXACT same exterior germ, same filled set and
same conjugate map. This allows the strict Weak-class room theorem to
consume a boundary QC limit without assuming preservation of the
a.e. hybrid condition under arbitrary parameter limits. No zero-area
Julia theorem or hyperbolicity density assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingBoundaryAffine
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveMatingBoundaryAffine GeneralMultibrot.ActualBoundaryInvariantCoefficient
namespace GeneralMultibrot.ActualPrimitiveBoundaryLimitHybridCorrection
set_option maxHeartbeats 2100000

theorem actual_boundary_QC_chart_hybrid_correction
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈frontier (multibrotSet d))
    {D:ℂ≃ₜℂ}{β:BeltramiCoeff}(hD:IsQCAnalytic D β)
    {W:Set ℂ}(hW:IsOpen W)(hKW:D '' filledJuliaSet d a⊆W)
    (hG:DifferentiableOn ℂ (conjugateIter d a D) W):
    ∃P:ℂ≃ₜℂ,∃γP:BeltramiCoeff,IsQCAnalytic P γP∧
      P 0=D 0∧P '' filledJuliaSet d a=D '' filledJuliaSet d a∧
      EqOn P D (closure ((filledJuliaSet d a)ᶜ))∧
      conjugateIter d a P=conjugateIter d a D∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ P z):=by
  obtain ⟨γ,hγ,hOff,hInv⟩:=actual_local_conjugacy_supported_coefficient hd hD hW hKW hG
  obtain ⟨E,hE,hEid,hE0,hEImg,hEC⟩:=
    actual_boundary_invariant_coefficient_exterior_identity hd ha γ hOff hInv
  let P:ℂ≃ₜℂ:=E.symm.trans D
  have hEH:hE.1.1.homeomorph (⇑E)=E:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γI,hI⟩:=hE.inverse_isQCAnalytic
  rw[hEH] at hI
  obtain ⟨γP,hP⟩:=qc_comp hD hI
  have hPae':∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ P (E z):=by
    filter_upwards[qc_good_differential hE,qc_good_differential hD] with z hz hz' hKz
    have hEq:RigidityMRMT.dzbar (⇑D) z=γ.μ z*RigidityMRMT.dz (⇑D) z:=by rw[hγ z hKz];exact hz'.2.2.2.2
    exact holomorphic_quotient_at hz'.1 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hEq hz.2.2.2.2
  have hPae:∀ᵐ w:ℂ,w∈filledJuliaSet d a→DifferentiableAt ℂ P w:=by
    filter_upwards[ae_inverse_of_null_image E (qc_image_null hE) hPae'] with w hw hwK
    obtain ⟨z,hz,hEq⟩:=hEImg.symm ▸ hwK
    subst w
    simpa only[E.symm_apply_apply] using hw (by simpa only[E.symm_apply_apply] using hz)
  have hEInv:EqOn E.symm id (closure ((filledJuliaSet d a)ᶜ)):=by
    intro z hz
    apply E.injective
    change E (E.symm z) = E z
    rw[E.apply_symm_apply]
    exact (hEid z hz).symm
  have hEInvK:E.symm '' filledJuliaSet d a=filledJuliaSet d a:=by
    calc
      E.symm '' filledJuliaSet d a=E.symm '' (E '' filledJuliaSet d a):=
        congrArg (fun K:Set ℂ=>E.symm '' K) hEImg.symm
      _=filledJuliaSet d a:=by rw[image_image];simp
  have hPzero:P 0=D 0:=by
    change D (E.symm 0)=D 0
    congr 1
    apply E.injective
    rw[E.apply_symm_apply,hE0]
  have hPImg:P '' filledJuliaSet d a=D '' filledJuliaSet d a:=by
    change (D∘E.symm) '' filledJuliaSet d a=_
    exact (image_image (f:=⇑E.symm) (g:=⇑D) (s:=filledJuliaSet d a)).symm.trans (congrArg (fun s => D '' s) hEInvK)
  have hPeq:EqOn P D (closure ((filledJuliaSet d a)ᶜ)):=by
    intro z hz
    change D (E.symm z)=D z
    rw[hEInv hz] <;> rfl
  have hPG:conjugateIter d a P=conjugateIter d a D:=by
    funext z
    change D (E.symm (criticalIter d a (E (D.symm z))))=D (criticalIter d a (D.symm z))
    rw[←hEC,E.symm_apply_apply]
  exact ⟨P,γP,hP,hPzero,hPImg,hPeq,hPG,hPae⟩

end GeneralMultibrot.ActualPrimitiveBoundaryLimitHybridCorrection
