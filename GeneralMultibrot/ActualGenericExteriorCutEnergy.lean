/- Any genuine physical smooth cutoff equal to one in a neighborhood of the full compact core has a C¹ round exterior transplant with no extra energy. -/
module
public import GeneralMultibrot.ActualPhaseAChildDiameterLower
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.ActualAnnularEquilibriumEnergy
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.UnboundedCuspTheory (lintegral_image_holo)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def genericExteriorCut (u:ℂ→ℝ)(φ:ℂ→ℂ)(w:ℂ):ℝ:=by
  classical
  exact if w∈exterior then u (φ w) else 1

theorem actual_generic_exterior_cut_contDiff {K:Set ℂ}{u:ℂ→ℝ}
    (hu:ContDiff ℝ 1 u)(hNear:∀z∈K,u=ᶠ[𝓝 z] fun _=>1)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ):ContDiff ℝ 1 (genericExteriorCut u φ):=by
  let O:=interior {z:ℂ|u z=1}
  have hO:IsOpen O:=isOpen_interior
  have hKO:K⊆O:=fun z hz=>mem_interior_iff_mem_nhds.2 (hNear z hz)
  obtain ⟨s,hs,hsO⟩:=E.low hO hKO
  refine contDiff_iff_contDiffAt.2 fun w=>?_
  by_cases hw:w∈exterior
  · have hopen : IsOpen exterior:=isOpen_lt continuous_const continuous_norm
    have hA:ContDiffAt ℂ 1 φ w:=(E.phi_diff.analyticAt (hopen.mem_nhds hw)).contDiffAt
    have hAr:ContDiffAt ℝ 1 φ w:=hA.restrict_scalars ℝ
    apply ((hu).contDiffAt.comp w hAr).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hw] with z hz
    simp [genericExteriorCut,hz]
  · have hwN:‖w‖<Real.exp s:=(not_lt.1 hw).trans_lt (Real.one_lt_exp_iff.2 hs)
    apply (contDiffAt_const (c:=1)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hwN] with z hz
    by_cases hze:z∈exterior
    · simp only [genericExteriorCut,if_pos hze]
      exact interior_subset (hsO z hze hz)
    · simp [genericExteriorCut,hze]

theorem actual_generic_exterior_cut_grad {K:Set ℂ}{u:ℂ→ℝ}
    (hu:ContDiff ℝ 1 u){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){w:ℂ}(hw:w∈exterior):
    CanonicalGauss.W (genericExteriorCut u φ) w=
        CanonicalGauss.W (u) (φ w)*deriv φ w:=by
  have hopen:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have he:genericExteriorCut u φ=ᶠ[𝓝 w] (u ∘ φ):=by
    filter_upwards [hopen.mem_nhds hw] with z hz
    simp [genericExteriorCut,hz]
  rw [CanonicalGauss.W_congr he]
  exact CanonicalGauss.W_comp
    (E.phi_diff.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    ((hu).differentiable (by simp) _)

theorem actual_generic_exterior_cut_grad_zero {K:Set ℂ}{u:ℂ→ℝ}
    (hNear:∀z∈K,u=ᶠ[𝓝 z] fun _=>1){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){w:ℂ}(hw:w∉exterior):
    CanonicalGauss.W (genericExteriorCut u φ) w=0:=by
  let O:=interior {z:ℂ|u z=1}
  have hO:IsOpen O:=isOpen_interior
  have hKO:K⊆O:=fun z hz=>mem_interior_iff_mem_nhds.2 (hNear z hz)
  obtain ⟨s,hs,hsO⟩:=E.low hO hKO
  have hwN:‖w‖<Real.exp s:=(not_lt.1 hw).trans_lt (Real.one_lt_exp_iff.2 hs)
  have he:genericExteriorCut u φ=ᶠ[𝓝 w] fun _=>1:=by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hwN] with z hz
    by_cases hze:z∈exterior
    · simp only [genericExteriorCut,if_pos hze]
      exact interior_subset (hsO z hze hz)
    · simp [genericExteriorCut,hze]
  rw [CanonicalGauss.W_congr he,CanonicalGauss.W_const]

theorem actual_generic_exterior_cut_energy {K:Set ℂ}{u:ℂ→ℝ}
    (hu:ContDiff ℝ 1 u)(hNear:∀z∈K,u=ᶠ[𝓝 z] fun _=>1)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){B:ℝ}
    (hEnergy:(∫⁻z,ENNReal.ofReal (‖CanonicalGauss.W u z‖^2))≤ENNReal.ofReal B):
    (∫⁻w,ENNReal.ofReal (‖CanonicalGauss.W (genericExteriorCut u φ) w‖^2))
      ≤ENNReal.ofReal B:=by
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖CanonicalGauss.W (u) z‖^2)
  let G:ℂ→ℝ≥0∞:=fun w=>ENNReal.ofReal (‖CanonicalGauss.W (genericExteriorCut u φ) w‖^2)
  have ho:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have hSupp:Function.support G⊆exterior:=by
    intro w hw
    by_contra h
    exact hw (by simp [G,actual_generic_exterior_cut_grad_zero hNear E h])
  have hIm:φ '' exterior=Kᶜ:=by
    apply subset_antisymm
    · exact E.phi_maps.image_subset
    · intro z hz
      exact ⟨θ z,E.theta_maps hz,E.right z hz⟩
  have hEq:(∫⁻w in exterior,G w)=(∫⁻z in Kᶜ,g z):=by
    rw [←hIm,lintegral_image_holo ho.measurableSet
      (fun z hz=>E.phi_diff.differentiableAt (ho.mem_nhds hz)) E.phi_inj]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    simp only [G,g,actual_generic_exterior_cut_grad hu E hw,norm_mul,mul_pow]
    rw [←ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  change (∫⁻w,G w)≤_
  rw [←setLIntegral_eq_of_support_subset hSupp,hEq]
  exact (setLIntegral_le_lintegral _ _).trans hEnergy

end GeneralMultibrot.ActualCircleEnergySeparation
