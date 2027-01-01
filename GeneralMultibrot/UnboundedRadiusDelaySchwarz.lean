/- Genuine analytic propagation of the conformal-radius delay between
successive full-period equipotential domains. The remaining uniform
seed estimate is separate. No period-dependent constant is hidden. -/
module
public import GeneralMultibrot.UnboundedParameterChart
public import Mathlib.Analysis.Complex.RemovableSingularity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedRadiusDelaySchwarz
set_option maxHeartbeats 2000000

/-- The first nonvanishing quotient of a disk self-map has norm ≤1.
The proof removes the puncture and applies the maximum principle on
each smaller closed disk. -/
theorem norm_limit_order_le_one {m:ℕ} {H:ℂ→ℂ} (hH:DifferentiableOn ℂ H (ball 0 1))
    (hM:MapsTo H (ball 0 1) (ball 0 1)) {a:ℂ}
    (hlim:Tendsto (fun z:ℂ=>H z/z^m) (𝓝[≠](0:ℂ)) (𝓝 a)):‖a‖≤1:=by
  let f:=fun z:ℂ=>H z/z^m
  let V:=ball (0:ℂ) 1\{0}
  have hV:DifferentiableOn ℂ f V:=hH.mono (diff_subset ..) |>.div (differentiableOn_id.pow _) (fun z hz=>pow_ne_zero _ hz.2)
  have hL:∀ᶠ z in 𝓝[≠](0:ℂ),‖f z‖<‖a‖+1:=(continuous_norm.continuousAt.tendsto.comp hlim).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hδB⟩:=Metric.mem_nhdsWithin_iff.1 hL
  have hBd:BddAbove (norm ∘ f '' V):=by
    refine ⟨max (‖a‖+1) (1/δ^m),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    by_cases hzR:‖z‖<δ
    · exact le_max_of_le_left (hδB ⟨by simpa [mem_ball_zero_iff] using hzR,hz.2⟩).le
    · have hpos:0<‖z‖:=norm_pos_iff.2 hz.2
      change ‖H z/z^m‖≤_
      rw [norm_div,norm_pow]
      exact le_max_of_le_right (div_le_div₀ zero_le_one (mem_ball_zero_iff.1 (hM hz.1)).le (by positivity) (pow_le_pow_left₀ hδ.le (not_lt.1 hzR) _))
  let F:=update f 0 a
  have hLim:limUnder (𝓝[≠](0:ℂ)) f=a:=hlim.limUnder_eq
  have hD:DifferentiableOn ℂ F (ball 0 1):=by
    have hh:=Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0:ℂ) one_pos) hV hBd
    rwa [hLim] at hh
  have h0 : F 0 = a := by simp [F]
  have hB : ∀ r : ℝ, 0 < r → r < 1 → ‖a‖ ≤ 1 / r^m := by
    intro r hr hr1
    rw [←h0]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) r) isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact hD.mono (closedBall_subset_ball hr1)
    · intro z hz
      rw [frontier_ball _ hr.ne',mem_sphere_zero_iff_norm] at hz
      have hz0:z≠0:=norm_pos_iff.1 (by rw [hz];exact hr)
      change ‖update f 0 a z‖ ≤ _
      rw [update_of_ne hz0]
      change ‖H z / z^m‖ ≤ _
      rw [norm_div,norm_pow,hz]
      exact div_le_div_of_nonneg_right (mem_ball_zero_iff.1 (hM (mem_ball_zero_iff.2 (hz▸hr1)))).le (by positivity)
    · exact subset_closure (mem_ball_self hr)
  have hT:Tendsto (fun r:ℝ=>1/r^m) (𝓝[<](1:ℝ)) (𝓝 1):=by
    have hh:ContinuousAt (fun r:ℝ=>1/r^m) 1:=continuousAt_const.div (continuous_id.pow _).continuousAt (by simp)
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hT ((show ∀ᶠ r:ℝ in 𝓝[<](1:ℝ),r∈Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).mono (fun r hr=>hB r hr.1 hr.2))

/-- Recover the order-d quotient using a true local inverse and
apply the Schwarz bound. -/
theorem disk_return_derivatives {m:ℕ} (hm:0<m) {F B H:ℂ→ℂ} {a b:ℂ}
    (hF:HasDerivAt F a 0) (hF0:F 0=0) (hB:AnalyticAt ℂ B 0) (hBd:HasDerivAt B b 0)
    (hB0:B 0=0) (hb:b≠0) (hH:DifferentiableOn ℂ H (ball 0 1))
    (hM:MapsTo H (ball 0 1) (ball 0 1))
    (hComp:∀ᶠ w in 𝓝 (0:ℂ),H (B w)=F (w^m)):‖a‖≤‖b‖^m:=by
  have hb':deriv B 0≠0:=hBd.deriv.symm ▸ hb
  let J := hB.hasStrictDerivAt.localInverse B (deriv B 0) 0 hb'
  have hJd:HasDerivAt J b⁻¹ 0:=by
    have hh:HasDerivAt J (deriv B 0)⁻¹ (B 0):=(hB.hasStrictDerivAt.to_localInverse hb').hasDerivAt
    simpa [hBd.deriv,hB0] using hh
  have hJI:∀ᶠ z in 𝓝 (0:ℂ),B (J z)=z:=by
    have hh:= hB.hasStrictDerivAt.eventually_right_inverse hb'
    simpa [J,hB0] using hh
  have hJ0:J 0=0:=by
    have hh:∀ᶠ z in 𝓝 (0:ℂ),J (B z)=z:=hB.hasStrictDerivAt.eventually_left_inverse hb'
    simpa [hB0] using hh.self_of_nhds
  have hJF : Tendsto J (𝓝[≠](0:ℂ)) (𝓝 0) := by
    have hh := hJd.continuousAt.tendsto
    rw [hJ0] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hJNe:∀ᶠ z in 𝓝[≠](0:ℂ),J z≠0:=by
    filter_upwards [hJI.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz0
    intro he
    exact hz0 (by rw [←hz,he,hB0];simp)
  have hRatioF:Tendsto (fun z:ℂ=>F z/z) (𝓝[≠](0:ℂ)) (𝓝 a):=by
    simpa [slope_def_field,hF0,div_eq_mul_inv,mul_comm] using hF.tendsto_slope_zero
  have hRatioJ:Tendsto (fun z:ℂ=>J z/z) (𝓝[≠](0:ℂ)) (𝓝 b⁻¹):=by
    simpa [slope_def_field,hJ0,div_eq_mul_inv,mul_comm] using hJd.tendsto_slope_zero
  have hJP:Tendsto (fun z:ℂ=>(J z)^m) (𝓝[≠](0:ℂ)) (𝓝[≠](0:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [zero_pow hm.ne'] using hJF.pow m,hJNe.mono fun z hz=>pow_ne_zero _ hz⟩
  have hlim:Tendsto (fun z:ℂ=>H z/z^m) (𝓝[≠](0:ℂ)) (𝓝 (a*(b⁻¹)^m)):=by
    refine ((hRatioF.comp hJP).mul (hRatioJ.pow m)).congr' ?_
    filter_upwards [hJF.eventually hComp,hJI.filter_mono nhdsWithin_le_nhds,hJNe,self_mem_nhdsWithin] with z hz hzI hzJ hz0
    dsimp [Function.comp_def] at hz ⊢
    rw [hzI] at hz
    rw [hz,div_pow]
    field_simp [hzJ,pow_ne_zero _ hzJ,hz0]
  have h:=norm_limit_order_le_one hH hM hlim
  rw [norm_mul,norm_pow,norm_inv,inv_pow,←div_eq_mul_inv,div_le_one (pow_pos (norm_pos_iff.2 hb) _)] at h
  exact h

/-- Consequent exact logarithmic conformal-radius propagation. No
large-period initial estimate is part of this lemma. -/
theorem logarithmic_radius_step {d:ℕ} (hd:0<d) {r r₁ r₂:ℝ} (hr:0<r) (h1:0<r₁) (h2:0<r₂)
    (hle:r/r₁≤(r/r₂)^d):
    (d:ℝ)*Real.log (r₂/r)≤Real.log (r₁/r):=by
  have hh:=Real.log_le_log (div_pos hr h1) hle
  rw [Real.log_pow,Real.log_div hr.ne' h1.ne',Real.log_div hr.ne' h2.ne'] at hh
  rw [Real.log_div h2.ne' hr.ne',Real.log_div h1.ne' hr.ne']
  linarith

end GeneralMultibrot.UnboundedRadiusDelaySchwarz
