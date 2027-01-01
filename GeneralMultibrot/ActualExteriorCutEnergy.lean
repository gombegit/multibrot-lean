/- Pull the actual annular equilibrium cutoff back to the normalized
ordinary exterior. The whole closed unit disk is assigned value one;
the exact exterior Jacobian preserves Dirichlet energy. -/
module
public import GeneralMultibrot.ActualAnnularMetricCollar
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

def exteriorCut {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)(φ:ℂ→ℂ)(w:ℂ):ℝ:=by
  classical
  exact if w∈exterior then smoothCut M (φ w) else 1

theorem actual_exterior_cut_contDiff {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ):ContDiff ℝ 1 (exteriorCut M φ):=by
  let O: Set ℂ:={z|M.u z<1/2}
  have hO:IsOpen O:=isOpen_lt M.cont continuous_const
  have hKO:K⊆O:=by intro z hz; change M.u z<1/2;rw [M.low z hz]; norm_num
  obtain ⟨s,hs,hsO⟩:=E.low hO hKO
  refine contDiff_iff_contDiffAt.2 fun w=>?_
  by_cases hw:w∈exterior
  · have hopen : IsOpen exterior:=isOpen_lt continuous_const continuous_norm
    have hA:ContDiffAt ℂ 1 φ w:=(E.phi_diff.analyticAt (hopen.mem_nhds hw)).contDiffAt
    have hAr:ContDiffAt ℝ 1 φ w:=hA.restrict_scalars ℝ
    apply ((smoothCut_contDiff M).contDiffAt.comp w hAr).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hw] with z hz
    simp [exteriorCut,hz]
  · have hwN:‖w‖<Real.exp s:=(not_lt.1 hw).trans_lt (Real.one_lt_exp_iff.2 hs)
    apply (contDiffAt_const (c:=1)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hwN] with z hz
    by_cases hze:z∈exterior
    · simp only [exteriorCut,if_pos hze]
      exact smoothCut_one M (hsO z hze hz).le
    · simp [exteriorCut,hze]

theorem actual_exterior_cut_grad {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){w:ℂ}(hw:w∈exterior):
    CanonicalGauss.W (exteriorCut M φ) w=
        CanonicalGauss.W (smoothCut M) (φ w)*deriv φ w:=by
  have hopen:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have he:exteriorCut M φ=ᶠ[𝓝 w] (smoothCut M ∘ φ):=by
    filter_upwards [hopen.mem_nhds hw] with z hz
    simp [exteriorCut,hz]
  rw [CanonicalGauss.W_congr he]
  exact CanonicalGauss.W_comp
    (E.phi_diff.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    ((smoothCut_contDiff M).differentiable (by simp) _)

theorem actual_exterior_cut_grad_zero {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){w:ℂ}(hw:w∉exterior):
    CanonicalGauss.W (exteriorCut M φ) w=0:=by
  let O:Set ℂ:={z|M.u z<1/2}
  have hO:IsOpen O:=isOpen_lt M.cont continuous_const
  have hKO:K⊆O:=by intro z hz; change M.u z<1/2;rw [M.low z hz]; norm_num
  obtain ⟨s,hs,hsO⟩:=E.low hO hKO
  have hwN:‖w‖<Real.exp s:=(not_lt.1 hw).trans_lt (Real.one_lt_exp_iff.2 hs)
  have he:exteriorCut M φ=ᶠ[𝓝 w] fun _=>1:=by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hwN] with z hz
    by_cases hze:z∈exterior
    · simp only [exteriorCut,if_pos hze]
      exact smoothCut_one M (hsO z hze hz).le
    · simp [exteriorCut,hze]
  rw [CanonicalGauss.W_congr he,CanonicalGauss.W_const]

theorem actual_exterior_cut_energy {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    (∫⁻w,ENNReal.ofReal (‖CanonicalGauss.W (exteriorCut M φ) w‖^2))
      ≤ENNReal.ofReal (16*L^2/C.h):=by
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖CanonicalGauss.W (smoothCut M) z‖^2)
  let G:ℂ→ℝ≥0∞:=fun w=>ENNReal.ofReal (‖CanonicalGauss.W (exteriorCut M φ) w‖^2)
  have ho:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have hSupp:Function.support G⊆exterior:=by
    intro w hw
    by_contra h
    exact hw (by simp [G,actual_exterior_cut_grad_zero M E h])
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
    simp only [G,g,actual_exterior_cut_grad M E hw,norm_mul,mul_pow]
    rw [←ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  change (∫⁻w,G w)≤_
  rw [←setLIntegral_eq_of_support_subset hSupp,hEq]
  exact (setLIntegral_le_lintegral _ _).trans (actual_annular_cut_energy M hL0 hL)

end GeneralMultibrot.ActualCircleEnergySeparation
