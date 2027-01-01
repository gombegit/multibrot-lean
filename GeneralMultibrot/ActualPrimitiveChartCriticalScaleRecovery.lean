/- Source-only scale bridge from the actual degree-d coefficient-normalized
return in a parameter chart to the literal critical-value normalization
required by the corrected near-class recovery theorem. No parameter
polynomial cap or root-isolation premise. -/
module
public import GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
public import GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
public import GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitiveChartCriticalScaleRecovery
set_option maxHeartbeats 2500000

/-- The actual moving scale factor is the normalized critical
return, not an independently assigned root or dilation. -/
theorem actual_critical_value_scale_identity {d n:ℕ}{c σ:ℂ}
    (hA:(scalePolynomial d n σ).eval c≠0)
    (hZ:((criticalIter d c)^[n+1]) 0≠0):
    ∀z:ℂ,((criticalIter d c)^[n+1])
      ((((criticalIter d c)^[n+1]) 0)*z)/(((criticalIter d c)^[n+1]) 0)=
      actualReturn d n σ c ((actualReturn d n σ c 0)*z)/(actualReturn d n σ c 0):=by
  intro z
  let A:=(scalePolynomial d n σ).eval c
  let Z:=((criticalIter d c)^[n+1]) 0
  let F:=(criticalIter d c)^[n+1]
  have hβ:actualReturn d n σ c 0=A*Z:=by
    rw[actual_return_at_zero,normalizedCriticalPolynomial_eval]
    rfl
  rw[hβ]
  change F (Z*z)/Z=(A*F ((A*Z*z)/A))/(A*Z)
  have hAn : A ≠ 0 := hA
  have hZn : Z ≠ 0 := hZ
  rw [mul_assoc A Z z, mul_div_cancel_left₀ _ hAn]
  field_simp

/-- A coefficient-normalized chart limit with nonzero critical
value gives the actual normalized-by-critical-value limit used
by the corrected near-class compact recovery. Only the actual
selected polynomial sequence is rescaled. -/
theorem actual_chart_limit_to_critical_value_limit {d:ℕ}
    {n:ℕ→ℕ}{c σ:ℕ→ℂ}
    (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    {O:Set ℂ}(hO:IsOpen O)(h0:(0:ℂ)∈O){G:ℂ→ℂ}(hG:ContinuousOn G O)
    (hConv:TendstoLocallyUniformlyOn
      (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop O)
    (hG0:G 0≠0){N:Set ℂ}(hMap:MapsTo (fun z:ℂ=>G 0*z) N O):
    let Z j:=((criticalIter d (c j))^[n j+1]) 0
    (∀ᶠ j in atTop,Z j≠0)∧
    TendstoLocallyUniformlyOn
      (fun j z=>((criticalIter d (c j))^[n j+1]) (Z j*z)/Z j)
      (fun z=>G (G 0*z)/(G 0)) atTop N:=by
  let F j:=actualReturn d (n j) (σ j) (c j)
  let Z j:=((criticalIter d (c j))^[n j+1]) 0
  let β j:=F j 0
  have hβ:Tendsto β atTop (𝓝 (G 0)):=hConv.tendsto_at h0
  have hβ0:∀ᶠ j in atTop,β j≠0:=hβ.eventually_ne hG0
  have hZ:∀ᶠ j in atTop,Z j≠0:=by
    filter_upwards[hβ0] with j hj
    intro he
    apply hj
    change actualReturn d (n j) (σ j) (c j) 0=0
    rw[actual_return_at_zero,normalizedCriticalPolynomial_eval]
    change (scalePolynomial d (n j) (σ j)).eval (c j)*Z j=0
    rw[he,mul_zero]
  refine ⟨hZ,?_⟩
  have h:=actual_moving_scale_convergence hO hG hConv hβ hG0 hMap
  apply h.congr_inseparable
  filter_upwards[hZ] with j hj
  intro z hz
  exact Inseparable.of_eq (actual_critical_value_scale_identity (hA j) hj z).symm

/-- Compact central source room remains literal under the same
moving change of scale, rather than calling a new admissible
source into existence. The original source must already cover
the chosen fixed chart compactum; this is the actual Weak-chart
input to be supplied by the linked continuation. -/
theorem actual_chart_compact_source_room {d:ℕ}
    {n:ℕ→ℕ}{c σ:ℕ→ℂ}
    (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    (D:∀j,AdmissibleSource d (n j+1) (c j))
    {O:Set ℂ}(hO:IsOpen O)(h0:(0:ℂ)∈O){G:ℂ→ℂ}(hG0:G 0≠0)
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop O)
    (hRoom:∀ᶠ j in atTop,∀w∈O,w/(scalePolynomial d (n j) (σ j)).eval (c j)∈(D j).E)
    {K:Set ℂ}(hK:IsCompact K)(hMap:MapsTo (fun z:ℂ=>G 0*z) K O):
    ∀ᶠ j in atTop,∀z∈K,(((criticalIter d (c j))^[n j+1]) 0)*z∈(D j).E:=by
  let A j:=(scalePolynomial d (n j) (σ j)).eval (c j)
  let Z j:=((criticalIter d (c j))^[n j+1]) 0
  let β j:=actualReturn d (n j) (σ j) (c j) 0
  have hβ:Tendsto β atTop (𝓝 (G 0)):=hConv.tendsto_at h0
  have hComp:=actual_moving_scale_compact_source hβ hO hK hMap
  filter_upwards[hComp,hRoom] with j hj hr z hz
  have hm:=hr (β j*z) (hj hz)
  have he:β j=A j*Z j:=by
    rw[show β j=actualReturn d (n j) (σ j) (c j) 0 from rfl,
      actual_return_at_zero,normalizedCriticalPolynomial_eval]
    rfl
  change β j*z/A j∈(D j).E at hm
  rw[he,mul_assoc (A j) (Z j) z,mul_div_cancel_left₀ _ (show A j ≠ 0 from hA j)] at hm
  exact hm

end GeneralMultibrot.ActualPrimitiveChartCriticalScaleRecovery
