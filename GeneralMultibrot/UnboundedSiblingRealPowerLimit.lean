/- A genuine continuous choice of nonzero root on a real radial
interval has a unique limit. Reduce exactly to the already verified
punctured-complex-disk root theorem via the norm, avoiding arbitrary
argument branches at the superattracting center. -/
module
public import GeneralMultibrot.ContinuousPowerRootLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingRealPowerLimit
open ContinuousPowerRootLimit
set_option maxHeartbeats 1200000

theorem continuous_real_power_limit {m:ℕ} (hm:0<m) {f:ℝ→ℂ} {r:ℝ} (hr:0<r)
    (hf:ContinuousOn f (Ioo 0 r)) {L:ℂ} (hL:L≠0)
    (hLim:Tendsto (fun s=>f s^m) (𝓝[>] (0:ℝ)) (𝓝 L)):
    ∃ a:ℂ,a≠0 ∧ a^m=L ∧ Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a) := by
  let F:ℂ→ℂ:=fun z=>f ‖z‖
  have hFC:ContinuousOn F (ball (0:ℂ) r\{0}):=
    hf.comp continuous_norm.continuousOn (fun z hz=>⟨norm_pos_iff.2 hz.2,mem_ball_zero_iff.1 hz.1⟩)
  have hNorm:Tendsto (fun z:ℂ=>‖z‖) (𝓝[≠] (0:ℂ)) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2
    ⟨by simpa using continuous_norm.continuousAt (x:=(0:ℂ)) |>.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),z≠0 from self_mem_nhdsWithin).mono fun z hz=>norm_pos_iff.2 hz⟩
  obtain ⟨a,ha,hPow,hLimA⟩:=continuous_punctured_power_limit hm hr hFC hL (hLim.comp hNorm)
  have hComplex:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.2
    ⟨by simpa using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono fun t ht=>by
        have ht':0<t:=ht
        change (t:ℂ)≠0
        exact_mod_cast ht'.ne'⟩
  refine ⟨a,ha,hPow,(hLimA.comp hComplex).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change f ‖(t:ℂ)‖=f t
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0<t from ht).le]

end GeneralMultibrot.UnboundedSiblingRealPowerLimit
