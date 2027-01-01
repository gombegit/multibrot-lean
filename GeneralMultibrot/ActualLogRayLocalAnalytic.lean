/- Private GeneralMultibrot research development.
Pointwise local analytic inverse Böttcher chart on its actual domain. -/
module
public import GeneralMultibrot.ActualLogRayAnalytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualLogRayAnalytic
namespace GeneralMultibrot.ActualLogRayLocalAnalytic
set_option maxHeartbeats 700000

private theorem green_zero_continuous {d : ℕ} (hd : 2≤d) :
    Continuous (fun c : ℂ=>greenPotential d c 0) := by
  change Continuous ((fun p : ℂ × ℂ=>greenPotential d p.1 p.2) ∘ (fun c : ℂ=>(c,(0:ℂ))))
  exact (continuous_greenPotential d hd).comp (continuous_id.prodMk continuous_const)

private theorem localGreenBall {d : ℕ} (hd : 2≤d) {c : ℂ→ℂ} {v : ℂ} {G : ℝ}
    (hc : ContinuousAt c v) (hG : greenPotential d (c v) 0<G) :
    ∃ r : ℝ,0<r ∧ ∀ w∈ball v r,greenPotential d (c w) 0<G := by
  let L : ℂ→ℝ := fun a=>greenPotential d a 0
  have hL : Continuous L := green_zero_continuous hd
  have hcont : ContinuousAt (L∘c) v := hL.continuousAt.comp hc
  have hLcv : (L∘c) v<G := hG
  have hE : ∀ᶠ w in 𝓝 v,(L∘c) w<G :=
    hcont.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℂ=>G) v) hLcv
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.1 (show {w : ℂ | (L∘c) w<G} ∈ 𝓝 v from hE)
  exact ⟨r,hr,fun w hw=>hs hw⟩

theorem localMovingBall {d : ℕ} (hd : 2≤d) {c : ℂ → ℂ} {v ζ : ℂ}
    (hc : AnalyticAt ℂ c v) (hG : greenPotential d (c v) 0<ζ.re) :
    ∃ r : ℝ, 0<r ∧ DifferentiableOn ℂ c (ball v r) ∧
      (∀ w∈ball v r, greenPotential d (c w) 0<ζ.re) := by
  obtain ⟨ρ,hρ,hA⟩ := hc.exists_ball_analyticOnNhd
  obtain ⟨r,hr,hD⟩ := localGreenBall hd (c:=c) (v:=v) (G:=ζ.re) hc.continuousAt hG
  have hDiff : DifferentiableOn ℂ c (ball v ρ) := hA.differentiableOn
  refine ⟨min r ρ, lt_min hr hρ, hDiff.mono (ball_subset_ball (min_le_right _ _)), ?_⟩
  intro w hw
  exact hD w (ball_subset_ball (min_le_left _ _) hw)

theorem logRay_analyticAt_moving {d : ℕ} (hd : 2≤d) {c : ℂ → ℂ} {v ζ : ℂ}
    (hc : AnalyticAt ℂ c v) (hG : greenPotential d (c v) 0<ζ.re) :
    AnalyticAt ℂ (fun w=>logRay d hd (c w) ζ) v := by
  obtain ⟨r,hr,hD,hdom⟩ := localMovingBall hd hc hG
  exact logRay_analyticAt_of_analyticOn (d:=d) hd (S:=ball v r) (c:=c) (ζ:=fun _=>ζ)
    isOpen_ball hD (differentiableOn_const ζ) hdom (mem_ball_self hr)
end GeneralMultibrot.ActualLogRayLocalAnalytic
