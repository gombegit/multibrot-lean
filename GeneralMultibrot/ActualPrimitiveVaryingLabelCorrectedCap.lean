/- Uniform inner positive-height caps for varying true labels. A
raw limit need not equal the corrected hybrid inside the limiting
filled model; the exact exterior and exact core make their physical
Green functions equal, which suffices for this trap statement. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceSequence
public import GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
public import GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceSequence
namespace GeneralMultibrot.ActualPrimitiveVaryingLabelCorrectedCap
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_varying_corrected_cap_room
    {d:ℕ}(hd:2≤d){a₀:ℂ}{a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)
    (hLim:Tendsto a atTop (𝓝 a₀))
    {H Rraw:ℂ≃ₜℂ}{J:ℕ→ℂ≃ₜℂ}
    (hJ:∀z,Joint (fun j=>⇑(J j)) Rraw z)
    (hFill:Rraw '' filledJuliaSet d a₀=H '' filledJuliaSet d a₀)
    (hExt:∀z∉filledJuliaSet d a₀,Rraw z=H z)
    {l e:ℝ}(hle:l<e):
    ∀ᶠ j in atTop,∀z,greenPotential d (a j) z≤l→
      J j z∈{w:ℂ|matedGreen d a₀ H w<e}:=by
  let M:ℝ:=Real.exp (l+Real.log 3)
  have hModel:∀j z,greenPotential d (a j) z≤l→z∈closedBall (0:ℂ) M:=by
    intro j z hz
    have haB:‖a j‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd (ha j))
    have he:=greenPotential_error d hd (a j) z
    have hl:Real.log (1+‖a j‖)≤Real.log 3:=Real.log_le_log (by positivity) (by linarith)
    have hlog:logPlus z≤l+Real.log 3:=by linarith[le_abs_self (logPlus z-greenPotential d (a j) z)]
    have hmax:Real.log (max 1 ‖z‖)≤l+Real.log 3:=hlog
    have hExp:=Real.exp_le_exp.mpr hmax
    rw[Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hExp
    exact mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hExp)
  let W:={w:ℂ|matedGreen d a₀ H w<e}
  have hW:IsOpen W:=isOpen_lt (matedGreen_continuous hd a₀ H) continuous_const
  have hSame:=actual_same_filled_exterior_green hd hFill hExt
  have hOne:∀ᶠ j in atTop,∀w∈closedBall (0:ℂ) M,
      greenPotential d (a j) w≤l→J j w∈W:=by
    apply GeneralMultibrot.eventually_forall_on_compact (isCompact_closedBall (0:ℂ) M)
    intro w _
    by_cases hw:greenPotential d a₀ w≤l
    · have hRaw:Rraw w∈W:=by
        change matedGreen d a₀ H (Rraw w)<e
        rw[←hSame]
        change greenPotential d a₀ (Rraw.symm (Rraw w))<e
        rw[Rraw.symm_apply_apply]
        exact hw.trans_lt hle
      exact ((hJ w).eventually_mem (hW.mem_nhds hRaw)).mono (fun _ h _=>h)
    · have hG:Tendsto (fun q:ℕ × ℂ=>greenPotential d (a q.1) q.2)
          (atTop×ˢ𝓝 w) (𝓝 (greenPotential d a₀ w)):=by
        have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
        have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
        have hp := (hLim.comp hfst).prodMk_nhds hsnd
        have hg := ((continuous_greenPotential d hd).tendsto (a₀,w)).comp hp
        exact hg
      filter_upwards[hG.eventually_mem (Ioi_mem_nhds (lt_of_not_ge hw))] with q hq hleq
      exact False.elim ((not_lt_of_ge hleq) hq)
  filter_upwards[hOne] with j hj w hw
  exact hj w (hModel j w hw) hw

end GeneralMultibrot.ActualPrimitiveVaryingLabelCorrectedCap
