/- True compactly supported physical cutoff transplanted through
a genuine Riemann disk chart. Its zero extension is smooth and
Dirichlet energy does not increase. -/
module
public import GeneralMultibrot.ActualClosedOrdinaryDisk
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedCuspTheory (lintegral_image_holo)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def diskTransportCut {U:Set ℂ}{p:ℂ}(C:DiskCoordinates U p)(v:ℂ→ℝ)(w:ℂ):ℝ:=by
  classical
  exact if w∈ball (0:ℂ) 1 then v (C.φ w) else 0

theorem diskTransportCut_zero_near_outside {U A:Set ℂ}{p:ℂ}(C:DiskCoordinates U p)
    (hA:IsCompact A)(hAU:A⊆U){v:ℂ→ℝ}(hSupp:Function.support v⊆A)
    {w:ℂ}(hw:w∉ball (0:ℂ) 1):
    diskTransportCut C v=ᶠ[𝓝 w] fun _=>0:=by
  have hI:IsCompact (C.ψ '' A):=hA.image_of_continuousOn (C.ψd.continuousOn.mono hAU)
  have hIB:C.ψ '' A⊆ball (0:ℂ) 1:=fun z hz=>by
    obtain ⟨x,hx,rfl⟩:=hz;exact C.ψb.mapsTo (hAU hx)
  have hwI:w∉C.ψ '' A:=fun H=>hw (hIB H)
  filter_upwards [hI.isClosed.isOpen_compl.mem_nhds hwI] with z hz
  by_cases h:z∈ball (0:ℂ) 1
  · rw [diskTransportCut,if_pos h]
    by_contra H
    exact hz ⟨C.φ z,hSupp H,C.right z h⟩
  · exact if_neg h

theorem diskTransportCut_contDiff {U A:Set ℂ}{p:ℂ}(C:DiskCoordinates U p)
    (hA:IsCompact A)(hAU:A⊆U){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hSupp:Function.support v⊆A):ContDiff ℝ 1 (diskTransportCut C v):=by
  refine contDiff_iff_contDiffAt.2 fun w=>?_
  by_cases hw:w∈ball (0:ℂ) 1
  · have hφ:ContDiffAt ℂ 1 C.φ w:=(C.φd.analyticAt (isOpen_ball.mem_nhds hw)).contDiffAt
    apply (hv.contDiffAt.comp w (hφ.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp [diskTransportCut,hz]
  · exact contDiffAt_const.congr_of_eventuallyEq (diskTransportCut_zero_near_outside C hA hAU hSupp hw)

theorem diskTransportCut_grad {U:Set ℂ}{p:ℂ}(C:DiskCoordinates U p){v:ℂ→ℝ}
    (hv:ContDiff ℝ 1 v){w:ℂ}(hw:w∈ball (0:ℂ) 1):
    W (diskTransportCut C v) w=W v (C.φ w)*deriv C.φ w:=by
  have he:diskTransportCut C v=ᶠ[𝓝 w] fun z=>v (C.φ z):=by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp [diskTransportCut,hz]
  rw [W_congr he]
  exact W_comp (C.φd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt (hv.differentiable (by simp) _)

theorem actual_disk_transport_cut_energy {U A:Set ℂ}{p:ℂ}(C:DiskCoordinates U p)
    (hA:IsCompact A)(hAU:A⊆U){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hSupp:Function.support v⊆A):
    (∫⁻w,ENNReal.ofReal (‖W (diskTransportCut C v) w‖^2))
      ≤(∫⁻z,ENNReal.ofReal (‖W v z‖^2)):=by
  let G:ℂ→ℝ≥0∞:=fun w=>ENNReal.ofReal (‖W (diskTransportCut C v) w‖^2)
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖W v z‖^2)
  have hGS:Function.support G⊆ball (0:ℂ) 1:=by
    intro w hw
    by_contra h
    have He:=diskTransportCut_zero_near_outside C hA hAU hSupp h
    exact hw (by simp [G,W_congr He,W_const])
  change (∫⁻w,G w)≤_
  rw [←setLIntegral_eq_of_support_subset hGS]
  have hEq:(∫⁻w in ball (0:ℂ) 1,G w)=(∫⁻z in U,g z):=by
    rw [←C.φb.image_eq,lintegral_image_holo measurableSet_ball
      (fun z hz=>C.φd.differentiableAt (isOpen_ball.mem_nhds hz)) C.φb.injOn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball (μ:=(volume:Measure ℂ)) (s:=ball (0:ℂ) 1)] with w hw
    simp only [G,g,diskTransportCut_grad C hv hw,norm_mul,mul_pow]
    rw [←ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  rw [hEq]
  exact setLIntegral_le_lintegral _ _

end GeneralMultibrot.ActualCircleEnergySeparation
