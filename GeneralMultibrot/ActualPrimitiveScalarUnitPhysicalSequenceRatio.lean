/- A single actual analytic unit at the common recovered weak limit
gives the uniform near-point transfer for the WHOLE normalized
physical parameter sequence. No derivative lower bound in parameter
and no control of zero multiplicity is lost. -/
module
public import GeneralMultibrot.ActualPrimitiveTinyClassOppositeScalarUnit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveScalarUnitPhysicalSequenceRatio
set_option autoImplicit false

theorem actual_scalar_unit_physical_sequence_ratio
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {p₀:E}{f g u:E→ℂ}
    (hf:ContinuousAt f p₀)(hf0:f p₀=0)
    (hu:ContinuousAt u p₀)
    (hUnit:∀ᶠ q in 𝓝 p₀,g q=u q*f q)
    {q:ℕ→ℂ→E}{c:ℕ→ℂ}(hq:∀j,ContinuousAt (q j) (c j))
    (hLim:Tendsto (fun j=>q j (c j)) atTop (𝓝 p₀)):
    ∃κ>0,∀ε>0,∀ᶠ j in atTop,‖f (q j (c j))‖<ε∧
      ∀ᶠ z in 𝓝 (c j),‖g (q j z)‖≤κ*‖f (q j z)‖:=by
  let κ:ℝ:=‖u p₀‖+1
  have hκ:0<κ:=by dsimp[κ]; positivity
  have hBd:∀ᶠ q in 𝓝 p₀,‖u q‖<κ:=hu.norm.tendsto.eventually (Iio_mem_nhds (by dsimp[κ];linarith))
  have hCmp:∀ᶠ q in 𝓝 p₀,‖g q‖≤κ*‖f q‖:=by
    filter_upwards[hUnit,hBd] with q he hB
    rw[he,norm_mul]
    exact mul_le_mul_of_nonneg_right hB.le (norm_nonneg _)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hCmp
  have hSmall:Tendsto (fun j=>f (q j (c j))) atTop (𝓝 0):=by
    rw[←hf0]
    exact hf.tendsto.comp hLim
  refine ⟨κ,hκ,?_⟩
  intro ε hε
  filter_upwards[hSmall.eventually_mem (ball_mem_nhds _ hε),
    hLim.eventually_mem (ball_mem_nhds _ hr)] with j hj hNe
  refine ⟨by simpa only[mem_ball,dist_zero_right] using hj,?_⟩
  exact ((hq j).tendsto.eventually (isOpen_ball.mem_nhds hNe)).mono fun z hz=>hR hz

end GeneralMultibrot.ActualPrimitiveScalarUnitPhysicalSequenceRatio
