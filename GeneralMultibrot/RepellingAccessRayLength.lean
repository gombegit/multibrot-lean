module

public import GeneralMultibrot.PeriodicRaySnail
public import GeneralMultibrot.RepellingAccessibility

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.PeriodicRaySnail

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- Along a true low-potential logarithmic ray, a uniform bound on
distance to the filled set gives a length bound proportional to the
logarithmic time interval. This is actual Koebe, not a pointwise
cancellation estimate. -/
theorem low_ray_length {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c u : ℂ} (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    {s t D : ℝ} (hst : s≤t)
    (ht : t≤Real.log (Real.pi/2)-Real.pi/4)
    (hD : ∀ v∈Icc s t,infDist (logRay χ c u (v:ℂ)) (filledJuliaSet d c)≤D) :
    ‖logRay χ c u (t:ℂ)-logRay χ c u (s:ℂ)‖≤(16*D/Real.pi)*(t-s) := by
  let p := fun v : ℝ=>logRay χ c u (v:ℂ)
  have hpDer (v : ℝ) : HasDerivAt p (deriv (logRay χ c u) (v:ℂ)) v := by
    have hv : (v:ℂ)∈logStrip :=
      ball_real_subset_logStrip v (mem_ball_self (by positivity : 0<Real.pi/4))
    exact ((logRay_differentiableOn hd C hc hu).differentiableAt
      (isOpen_logStrip.mem_nhds hv)).hasDerivAt.comp_ofReal
  have hbound : ∀ v∈Icc s t,‖deriv p v‖≤16*D/Real.pi := by
    intro v hv
    rw [(hpDer v).deriv]
    have hk := logRay_koebe hd C hc hu (hv.2.trans ht)
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith [hD v hv]
  have hstep := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
    (s:=Icc s t) (f:=p) (fun v _=>(hpDer v).differentiableAt)
    hbound (convex_Icc s t) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  simpa [p,Real.norm_of_nonneg (sub_nonneg.mpr hst)] using hstep

end GeneralMultibrot.RepellingAccessibility
