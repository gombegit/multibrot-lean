/- Genuine bounded hyperbolic points in the old marked disk stay
uniformly outside EVERY actual child ordinary collar. This uses
the true ordinary inverse exterior, not a Euclidean assumption on
the normalized lifted picture. -/
module
public import GeneralMultibrot.ActualB10PathPushBundle
public import GeneralMultibrot.ActualRoundExteriorCutoff
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 1800000

theorem actual_bounded_marked_points_away_children {r:ℝ}(hr:1<r)(C C':ℝ):
    ∃s:ℝ,1<s∧∀{K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
      {P:ℂ→ℂ}(hPd:DifferentiableOn ℂ P (ball 0 1))
      (hAvoid:MapsTo P (ball 0 1) Kᶜ)
      {u:ℂ}(hu:‖u‖<1)(hC:dd 0 u≤C)(hU:‖θ (P u)‖=r),
      ∀x:ℂ,‖x‖<1→dd 0 x≤C'→P x∉roundInside K θ s:=by
  have hr' : 0<r:=zero_lt_one.trans hr
  obtain ⟨ρ,hρ,hNorm⟩:=norm_le_of_dd (R:=r⁻¹) (S:=C+C')
    (inv_lt_one_of_one_lt₀ hr)
  let R:=max ρ (1/2)
  have hR0:0<R:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR1:R<1:=max_lt hρ (by norm_num)
  refine ⟨1/R,(lt_div_iff₀ hR0).2 (by linarith),?_⟩
  intro K φ θ E P hPd hAvoid u hu hC hU x hx hX
  let F:=fun z:ℂ=>(θ (P z))⁻¹
  have hN:∀z∈ball (0:ℂ) 1,1<‖θ (P z)‖:=fun z hz=>E.theta_maps (hAvoid hz)
  have hFd:DifferentiableOn ℂ F (ball 0 1):=
    (E.theta_diff.comp hPd hAvoid).inv (fun z hz=>norm_pos_iff.1 (one_pos.trans (hN z hz)))
  have hFm:MapsTo F (ball (0:ℂ) 1) (ball 0 1):=fun z hz=>
    mem_ball_zero_iff.2 (by change ‖(θ (P z))⁻¹‖<1;rw[norm_inv];exact inv_lt_one_of_one_lt₀ (hN z hz))
  have hFu:‖F u‖≤r⁻¹:=by dsimp[F];rw[norm_inv,hU]
  have hDist:dd u x≤C+C':=by
    have H:=dd_tri hu (by simp:‖(0:ℂ)‖<1) hx
    rw[dd_comm u 0] at H
    exact H.trans (add_le_add hC hX)
  have hFx:=hNorm (F u) (F x) hFu (UnboundedDiskMetric.mem_ball1.1 (hFm (UnboundedDiskMetric.mem_ball1.2 hx)))
    ((dd_map hFd hFm hu hx).trans hDist)
  have hBound:‖θ (P x)‖⁻¹≤R:=by
    rw[←norm_inv]
    exact hFx.trans (le_max_left _ _)
  intro h
  rcases h with h|⟨h,hlt⟩
  · exact hAvoid (UnboundedDiskMetric.mem_ball1.2 hx) h
  · have hQ:0<‖θ (P x)‖:=one_pos.trans (E.theta_maps h)
    have hLo:1/R≤‖θ (P x)‖:=by
      apply (div_le_iff₀ hR0).2
      have H:1≤R*‖θ (P x)‖:=(div_le_iff₀ hQ).1 (by simpa only [one_div] using hBound)
      simpa [mul_comm] using H
    exact not_lt_of_ge hLo hlt

end GeneralMultibrot.ActualB10BoundedPathClass
