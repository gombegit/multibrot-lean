/- Uniform logarithmic actual boundary expansion in the normalized
degree-d component disk. The radial t⁴ deficit is literal ζ, not the
ramified physical cycle multiplier. -/
module
public import GeneralMultibrot.UnboundedActualFamilyCriticalRadius
public import GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
public import GeneralMultibrot.MultiplierDiskBasinFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.MultiplierDiskBasinFamily
open GeneralMultibrot.SatelliteMultiplierRadiusQuadratic GeneralMultibrot.BasinCriticalRadius
namespace GeneralMultibrot.UnboundedAreaBetaDefect
set_option maxHeartbeats 1300000

def betaBound (d:ℕ):ℝ:=4*(d:ℝ)*(1+(d:ℝ)*((d:ℝ)-1)^2/2)

theorem actual_beta_defect_bound {d p:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d p c)(F:CriticalValueBlaschkeMotion.Family d p (H d c)):
    1≤betaBound d∧∀ μ:D,∀β:ℝ,1<β→β≤4*(d:ℝ)/(1-‖F.u (parameter A μ)‖)^2→
      β≤betaBound d/(1-‖(μ:ℂ)‖):=by
  let H0:ℝ:=(d:ℝ)*((d:ℝ)-1)^2/2
  let C:=4*(d:ℝ)*(1+H0)
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hH:0≤H0:=by dsimp[H0];positivity
  have hC:1≤C:=by dsimp[C];nlinarith [mul_nonneg (show 0≤(d:ℝ) by positivity) hH]
  change 1≤C∧∀ μ:D,∀β:ℝ,1<β→β≤4*(d:ℝ)/(1-‖F.u (parameter A μ)‖)^2→β≤C/(1-‖(μ:ℂ)‖)
  refine ⟨hC,?_⟩
  intro μ β hβ hU
  let s:=parameter A μ
  let r:=‖F.u s‖
  let v:=‖(μ:ℂ)‖
  have hr0:0≤r:=norm_nonneg _
  have hr1:r<1:=(F.data s).1
  have hv0:0≤v:=norm_nonneg _
  have hv1:v<1:=mem_ball_zero_iff.1 μ.2
  have hvPow:v^(d-1)=criticalMultiplier d r:=by
    have hNorm:=congrArg norm (actual_multiplier hd A F μ)
    rw [norm_pow,F.critical_norm_eq hd] at hNorm
    exact hNorm.symm
  have hdef:1-v≤(1+H0)*(1-r)^2:=by
    rcases eq_or_lt_of_le hr0 with hr|hr
    · rw [←hr];nlinarith
    · have hGap:1-v≤1-v^(d-1):=by
        have he:v^(d-1)≤v:=by
          rw [show d-1=d-2+1 by omega,pow_add,pow_one]
          exact mul_le_of_le_one_left hv0 (pow_le_one₀ hv0 hv1.le)
        linarith
      have hR:1-criticalMultiplier d r≤H0*(1-r)^2:=by
        calc _≤(d:ℝ)*((d:ℝ)-1)^2*(1-r)^2/2:=(criticalMultiplier_defect hd hr hr1).2
          _=_:=by dsimp [H0];ring
      rw [hvPow] at hGap
      exact hGap.trans (hR.trans (by nlinarith [sq_nonneg (1-r)]))
  have hδR:0<(1-r)^2:=pow_pos (sub_pos.2 hr1) 2
  have hδV:0<1-v:=by linarith
  apply hU.trans
  change 4*(d:ℝ)/(1-r)^2≤C/(1-v)
  apply (div_le_div_iff₀ hδR hδV).2
  dsimp [C]
  nlinarith only [mul_le_mul_of_nonneg_left hdef (show 0≤4*(d:ℝ) by positivity)]

lemma actual_beta_log_radial_defect {C β t:ℝ}(hC:1≤C)(hβ:1<β)(ht:0<t)(ht1:t≤1)
    (hB:β≤C/t^4):Real.log β≤(Real.log C+4)/t:=by
  have hC0:0<C:=by linarith
  have hL:=Real.log_le_log (by linarith:0<β) hB
  rw [Real.log_div hC0.ne' (pow_ne_zero _ ht.ne'),Real.log_pow] at hL
  have hlog:Real.log (1/t)≤1/t:= (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Real.log_div one_ne_zero ht.ne',Real.log_one,zero_sub] at hlog
  have hCLog:0≤Real.log C:=Real.log_nonneg hC
  have hCeff:Real.log C≤Real.log C/t:=le_div_iff₀ ht |>.2 (by nlinarith [mul_nonneg hCLog (show 0≤1-t by linarith)])
  calc Real.log β≤Real.log C-(4:ℝ)*Real.log t:=hL
    _≤Real.log C/t+4*(1/t):=by linarith
    _=_:=by ring
end GeneralMultibrot.UnboundedAreaBetaDefect
