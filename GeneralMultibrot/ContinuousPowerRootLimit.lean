/- A continuous choice of a root on a punctured complex disk has a
unique nonzero limit when its power has a nonzero limit. Local inverse
and connectedness, rather than a choice of argument branch, are used. -/
module
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Connected
public import GeneralMultibrot.UnboundedSatelliteDescent

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ContinuousPowerRootLimit
set_option maxHeartbeats 1200000

/-- The full punctured-neighborhood limit, not just radial or subsequential
limits, is forced by a nonzero power limit and local connectedness. -/
theorem continuous_punctured_power_limit {m : ℕ} (hm : 0<m)
    {f : ℂ→ℂ} {r : ℝ} (hr : 0<r) (hf : ContinuousOn f (ball 0 r\{0}))
    {L : ℂ} (hL : L≠0) (hLim : Tendsto (fun z=>(f z)^m) (𝓝[≠] (0:ℂ)) (𝓝 L)) :
    ∃ a : ℂ,a≠0 ∧ a^m=L ∧ Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 a) := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq L hm
  have hb0 : b≠0 := fun he=>hL (by rw [← hb,he,zero_pow hm.ne'])
  let F := fun w : ℂ=>w^m
  have hFa : AnalyticAt ℂ F b := (analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) b).pow m
  have hFd : deriv F b≠0 := by
    rw [show deriv F b=(m:ℂ)*b^(m-1) from (hasDerivAt_pow m b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ hb0)
  let I := hFa.hasStrictDerivAt.localInverse F (deriv F b) b hFd
  have hIa : AnalyticAt ℂ I L := hb ▸ hFa.analyticAt_localInverse hFd
  have hI0 : I L=b := hb ▸ (hFa.hasStrictDerivAt.eventually_left_inverse hFd).self_of_nhds
  have hIright : ∀ᶠ s in 𝓝 L,I s^m=s := hb ▸ hFa.hasStrictDerivAt.eventually_right_inverse hFd
  let g := fun z=>I ((f z)^m)
  have hgLim : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 b) := by
    rw [← hI0];exact hIa.continuousAt.tendsto.comp hLim
  have hEv : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∈ball 0 r ∧ g z≠0∧g z^m=(f z)^m∧AnalyticAt ℂ I ((f z)^m) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hr),hgLim.eventually_ne hb0,
      hLim.eventually hIright,hLim.eventually hIa.eventually_analyticAt] with z hz hg0 hp ha
    exact ⟨hz,hg0,hp,ha⟩
  obtain ⟨δ,hδ,hall⟩ := Metric.mem_nhdsWithin_iff.mp hEv
  let D := ball (0:ℂ) δ\{0}
  have hD : IsConnected D := TauCeti.isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) 0 hδ
  have hSub : D⊆ball 0 r\{0} := fun z hz=>⟨(hall ⟨hz.1,hz.2⟩).1,hz.2⟩
  have hgC : ContinuousOn g D := by
    intro z hz
    have hI := (hall ⟨hz.1,hz.2⟩).2.2.2
    have hC : ContinuousWithinAt (fun t : ℂ=>(f t)^m) D z := ((hf.mono hSub) z hz).pow m
    exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℂ=>(f t)^m) hI.continuousAt hC
  have hp (z : ℂ) (hz : z∈D) : (f z)^m=(g z)^m := (hall ⟨hz.1,hz.2⟩).2.2.1.symm
  have hg0 (z : ℂ) (hz : z∈D) : g z≠0 := (hall ⟨hz.1,hz.2⟩).2.1
  obtain ⟨w,hw⟩ := hD.nonempty
  let ω := f w/g w
  have hω : ω^m=1 := by dsimp [ω];rw [div_pow,hp w hw,div_self (pow_ne_zero _ (hg0 w hw))]
  have hEq : ∀ z∈D,f z=ω*g z := by
    intro z hz
    exact (div_eq_iff (hg0 z hz)).1
      (PowerCovering.root_ratio_eqOn hm hD.isPreconnected (hf.mono hSub) hgC hp hg0 hw z hz)
  have hEvD : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∈D := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hδ),self_mem_nhdsWithin] with z hz hz0
    exact ⟨hz,hz0⟩
  refine ⟨ω*b,mul_ne_zero (by intro h;rw [h,zero_pow hm.ne'] at hω;exact zero_ne_one hω) hb0,
    by rw [mul_pow,hω,hb,one_mul],?_⟩
  exact (hgLim.const_mul ω).congr' (hEvD.mono fun z hz=>(hEq z hz).symm)
end GeneralMultibrot.ContinuousPowerRootLimit
