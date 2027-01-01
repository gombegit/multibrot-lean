/- Pull a physically supported cutoff through one genuine component
of a polynomial preimage. Extend by zero only when the target cutoff
already vanishes near its outer boundary. -/
module
public import GeneralMultibrot.ActualRoundExteriorEnergy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualCutoffColumnEnergy
open GeneralMultibrot.ActualPhysicalPullbackModulus
namespace GeneralMultibrot.ActualCircleEnergySeparation

def physicalPulledCut (U:Set ℂ)(F:ℂ→ℂ)(v:ℂ→ℝ)(z:ℂ):ℝ:=by
  classical
  exact if z∈U then v (F z) else 0

theorem actual_preimage_component_frontier_off {F:ℂ→ℂ}
    (hF:Continuous F){V:Set ℂ}(hV:IsOpen V)(a:ℂ):
    let U:=connectedComponentIn (F⁻¹' V) a
    ∀z∈closure U,z∉U→F z∉V:=by
  intro U z hz hzu
  have hCl:closure U⊆U∪(F⁻¹'V)ᶜ:=by
    change closure (connectedComponentIn (F⁻¹'V) a)⊆_
    simpa only [compl_compl] using GeneralMultibrot.CutTopology.closure_comp
      (hV.preimage hF).isClosed_compl a
  exact (hCl hz).resolve_left hzu

theorem physicalPulledCut_contDiff {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {V:Set ℂ}(hV:IsOpen V)(a:ℂ){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hZero:∀z∉V,v=ᶠ[𝓝 z] fun _=>0):
    ContDiff ℝ 1 (physicalPulledCut (connectedComponentIn (F⁻¹'V) a) F v):=by
  let U:=connectedComponentIn (F⁻¹'V) a
  have hU:IsOpen U:=(hV.preimage hF.continuous).connectedComponentIn
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz:z∈U
  · have hFc:ContDiffAt ℂ 1 F z:=((hF.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)).contDiffAt
    apply (hv.contDiffAt.comp z (hFc.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    change physicalPulledCut U F v w=v (F w)
    exact if_pos hw
  · apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    by_cases hzcl:z∈closure U
    · have hFz:=actual_preimage_component_frontier_off hF.continuous hV a z hzcl hz
      have he:∀ᶠ w in 𝓝 z,v (F w)=0:=hF.continuous.continuousAt.eventually (hZero _ hFz)
      filter_upwards [he] with w hw
      by_cases h:w∈U <;>simp [physicalPulledCut,h,hw]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl] with w hw
      exact if_neg (fun H=>hw (subset_closure H))

theorem physicalPulledCut_grad {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {V:Set ℂ}(hV:IsOpen V)(a:ℂ){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hZero:∀z∉V,v=ᶠ[𝓝 z] fun _=>0):
    let U:=connectedComponentIn (F⁻¹'V) a
    ∀z,ENNReal.ofReal ‖W (physicalPulledCut U F v) z‖=pulledCutDensity U F v z:=by
  intro U z
  have hU:IsOpen U:=(hV.preimage hF.continuous).connectedComponentIn
  by_cases hz:z∈U
  · have he:physicalPulledCut U F v=ᶠ[𝓝 z] v∘F:=by
      filter_upwards [hU.mem_nhds hz] with w hw
      simp [physicalPulledCut,hw]
    rw [W_congr he]
    change ENNReal.ofReal ‖W (fun w=>v (F w)) z‖=_
    rw [W_comp (hF z).hasDerivAt (hv.differentiable (by simp) _),
      norm_mul,pulledCutDensity,indicator_of_mem hz]
  · have he:physicalPulledCut U F v=ᶠ[𝓝 z] fun _=>0:=by
      by_cases hzcl:z∈closure U
      · have hFz:=actual_preimage_component_frontier_off hF.continuous hV a z hzcl hz
        have he:∀ᶠ w in 𝓝 z,v (F w)=0:=hF.continuous.continuousAt.eventually (hZero _ hFz)
        filter_upwards [he] with w hw
        by_cases h:w∈U <;>simp [physicalPulledCut,h,hw]
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl] with w hw
        exact if_neg (fun H=>hw (subset_closure H))
    rw [W_congr he,W_const,norm_zero,ENNReal.ofReal_zero,pulledCutDensity,indicator_of_notMem hz]

theorem actual_physical_pulled_cut_energy_bound {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {V:Set ℂ}(hV:IsOpen V)(a:ℂ){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hZero:∀z∉V,v=ᶠ[𝓝 z] fun _=>0){D:ℕ}
    (hFib:FiberBound F (connectedComponentIn (F⁻¹'V) a) V D){E:ℝ}(hE:0≤E)
    (hEnergy:(∫⁻z,ENNReal.ofReal (‖W v z‖^2))≤ENNReal.ofReal E):
    (∫⁻z,ENNReal.ofReal (‖W (physicalPulledCut (connectedComponentIn (F⁻¹'V) a) F v) z‖^2))
      ≤ENNReal.ofReal ((D:ℝ)*E):=by
  let U:=connectedComponentIn (F⁻¹'V) a
  have hU:IsOpen U:=(hV.preimage hF.continuous).connectedComponentIn
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),physicalPulledCut_grad hF hV a hv hZero]
  calc
    _≤(D:ℝ≥0∞)*(∫⁻z,ENNReal.ofReal (‖W v z‖^2)):=
      actual_pulled_cut_energy_upper hU hF (connectedComponentIn_subset _ _) hFib hv
    _≤(D:ℝ≥0∞)*ENNReal.ofReal E:=mul_le_mul_of_nonneg_left hEnergy bot_le
    _=_:=by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end GeneralMultibrot.ActualCircleEnergySeparation
