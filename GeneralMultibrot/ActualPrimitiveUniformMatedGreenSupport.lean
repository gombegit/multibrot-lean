/- Common geometric support radius for a moving connected-model
mated reference sequence. The uniform bound of model Green
sublevels is obtained directly from the actual logPlus error and
|a|≤2, and transported by actual joint convergence of global
charts on the fixed compact model ball. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem actual_uniform_mated_green_support
    {d:ℕ}(hd:2≤d){a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}(hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)
    (c:ℝ):
    ∃R:ℝ,0<R∧∀ᶠ j in atTop,∀z,matedGreen d (a j) (H j) z≤c→‖z‖≤R:=by
  let M:ℝ:=Real.exp (c+Real.log 3)
  have hM:0<M:=Real.exp_pos _
  have hModel:∀j z,greenPotential d (a j) z≤c→z∈closedBall (0:ℂ) M:=by
    intro j z hz
    have haB:‖a j‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd (ha j))
    have he:=greenPotential_error d hd (a j) z
    have hl:Real.log (1+‖a j‖)≤Real.log 3:=Real.log_le_log (by positivity) (by linarith)
    have hlog:logPlus z≤c+Real.log 3:=by linarith[le_abs_self (logPlus z-greenPotential d (a j) z)]
    have hmax:Real.log (max 1 ‖z‖)≤c+Real.log 3:=hlog
    have hExp:=Real.exp_le_exp.mpr hmax
    rw[Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hExp
    exact mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hExp)
  obtain ⟨B,hB⟩:=((isCompact_closedBall (0:ℂ) M).image H₀.continuous).isBounded.exists_norm_le
  let R:=max B 0+1
  have hR:0<R:=by dsimp[R];positivity
  have hEach:∀ᶠ j in atTop,∀z∈closedBall (0:ℂ) M,H j z∈ball (0:ℂ) R:=by
    suffices hall : ∀ᶠ q : ℕ × ℂ in (atTop ×ˢ 𝓝ˢ (closedBall (0:ℂ) M)),
        H q.1 q.2 ∈ ball (0:ℂ) R from
      hall.curry.mono fun j hj => fun w hw => hj.self_of_nhdsSet w hw
    rw [(isCompact_closedBall (0:ℂ) M).prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    have hZ:H₀ z∈ball (0:ℂ) R:=by
      apply mem_ball_zero_iff.2
      have he:=hB _ (mem_image_of_mem H₀ hz)
      dsimp[R]
      linarith[le_max_left B 0]
    exact (hH z).eventually_mem (isOpen_ball.mem_nhds hZ)
  refine ⟨R,hR,?_⟩
  filter_upwards[hEach] with j hj z hz
  have hzM:(H j).symm z∈closedBall (0:ℂ) M:=hModel j _ hz
  have he:=hj _ hzM
  rw[(H j).apply_symm_apply] at he
  exact (mem_ball_zero_iff.1 he).le
end GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
