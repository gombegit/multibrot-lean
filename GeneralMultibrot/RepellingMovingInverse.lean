module

public import GeneralMultibrot.MovingOrbitInverse

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RepellingRayStability
open GeneralMultibrot.MovingOrbitInverse

namespace GeneralMultibrot.RepellingMovingInverse

set_option maxHeartbeats 1000000

/-- Actual analytic inverse return on uniformly moving disks around the
continued repelling periodic point. The contraction factor is uniform
over a parameter neighborhood, and the inverse is continuous jointly. -/
theorem exists_repelling_moving_inverse {d n : ℕ} {c₀ z₀ : ℂ}
    (hfix : orbitPoint d c₀ z₀ n=z₀) (hrep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    {ε : ℝ} (hε : 0<ε) :
    ∃ ψ : ℂ→ℂ,∃ g : ℂ × ℂ→ℂ,∃ η>0,∃ r>0,∃ L>1,
      r<ε ∧ ψ c₀=z₀ ∧ AnalyticAt ℂ ψ c₀ ∧
      ContinuousOn ψ (ball c₀ η) ∧
      (∀ c∈ball c₀ η,orbitPoint d c (ψ c) n=ψ c) ∧
      ContinuousOn g {p : ℂ × ℂ | p.1∈ball c₀ η ∧ p.2∈closedBall (ψ p.1) r} ∧
      (∀ c∈ball c₀ η,∀ y∈closedBall (ψ c) r,
        orbitPoint d c (g (c,y)) n=y ∧ ‖g (c,y)-ψ c‖≤‖y-ψ c‖/L) ∧
      (∀ c∈ball c₀ η,InjOn (fun z=>orbitPoint d c z n) (closedBall (ψ c) r)) := by
  have hm : cycleMultiplier d c₀ z₀ n≠0 := norm_pos_iff.1 (zero_lt_one.trans hrep)
  have hm1 : cycleMultiplier d c₀ z₀ n≠1 := fun h=>by rw [h,norm_one] at hrep; exact lt_irrefl _ hrep
  obtain ⟨ψ,hψ0,hψ,hper⟩ := exists_analytic_periodic_branch hfix hm1
  obtain ⟨g,hg0,hg,hgEq⟩ := exists_analytic_moving_inverse hm
  rw [hfix] at hg0 hg hgEq
  obtain ⟨L,hL,η₀,hη₀,δ,hδ,hExp⟩ := uniform_repelling_expansion hrep hψ.continuousAt hψ0 hper
  obtain ⟨η₁,hη₁,r₁,hr₁,hInj⟩ := moving_orbit_locally_injective hm
  have hgSmall : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀,z₀),g p∈ball z₀ (δ/2) := by
    have hh := hg.continuousAt.tendsto
    rw [hg0] at hh
    exact hh.eventually (ball_mem_nhds _ (half_pos hδ))
  have hgevt : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀,z₀),
      AnalyticAt ℂ g p ∧ orbitPoint d p.1 (g p) n=p.2 ∧ g p∈ball z₀ (δ/2) :=
    hg.eventually_analyticAt.and (hgEq.and hgSmall)
  obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.1 hgevt
  let r := min ε (min ρ r₁)/4
  have hr : 0<r := by dsimp [r]; positivity
  have hrε : r<ε := by dsimp [r]; linarith [min_le_left ε (min ρ r₁)]
  have hrρ : r≤ρ/4 := by dsimp [r]; linarith [(min_le_right ε (min ρ r₁)).trans (min_le_left ρ r₁)]
  have hrr₁ : r≤r₁/4 := by dsimp [r]; linarith [(min_le_right ε (min ρ r₁)).trans (min_le_right ρ r₁)]
  have hψnear : ∀ᶠ c in 𝓝 c₀,ψ c∈ball z₀ (min δ (min ρ r₁)/4) := by
    have h := hψ.continuousAt.tendsto
    rw [hψ0] at h
    exact h.eventually (ball_mem_nhds _ (by positivity))
  obtain ⟨s,hs,hsB⟩ := Metric.mem_nhds_iff.1 (hψnear.and (hψ.eventually_analyticAt.and hper))
  let η := min s (min η₀ (min η₁ ρ))
  have hη : 0<η := by dsimp [η]; positivity
  have hηs : η≤s := min_le_left _ _
  have hη0 : η≤η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η≤η₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηρ : η≤ρ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hcenter : ∀ c∈ball c₀ η,dist (ψ c) z₀<min δ (min ρ r₁)/4 := fun c hc=>
    (hsB (ball_subset_ball hηs hc)).1
  have hpair : ∀ c∈ball c₀ η,∀ y∈closedBall (ψ c) r,(c,y)∈ball (c₀,z₀) ρ := by
    intro c hc y hy
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨(mem_ball.1 hc).trans_le hηρ,?_⟩
    have h := dist_triangle y (ψ c) z₀
    have hy' := mem_closedBall.1 hy
    have hcenter' := hcenter c hc
    have hρ' := (min_le_left δ (min ρ r₁)).trans (le_refl δ)
    have hρ'' : min δ (min ρ r₁)≤ρ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hψc : ContinuousOn ψ (ball c₀ η) :=
    (show DifferentiableOn ℂ ψ (ball c₀ η) from
      fun c hc=>(hsB (ball_subset_ball hηs hc)).2.1.differentiableAt.differentiableWithinAt).continuousOn
  refine ⟨ψ,g,η,hη,r,hr,L,hL,hrε,hψ0,hψ,hψc,
    fun c hc=>(hsB (ball_subset_ball hηs hc)).2.2,?_ ,?_ ,?_⟩
  · have hgc : ContinuousOn g (ball (c₀,z₀) ρ) :=
      (show DifferentiableOn ℂ g (ball (c₀,z₀) ρ) from
        fun p hp=>(hρB hp).1.differentiableAt.differentiableWithinAt).continuousOn
    exact hgc.mono (fun p hp=>hpair p.1 hp.1 p.2 hp.2)
  · intro c hc y hy
    have hG := (hρB (hpair c hc y hy)).2.1
    have hb := (hρB (hpair c hc y hy)).2.2
    have hdg : g (c,y)∈closedBall (ψ c) δ := by
      rw [mem_closedBall]
      have h₁ := dist_triangle (g (c,y)) z₀ (ψ c)
      have h₂ := mem_ball.1 hb
      have h₃ := hcenter c hc
      rw [dist_comm z₀] at h₁
      linarith [min_le_left δ (min ρ r₁)]
    have he := hExp c (ball_subset_ball hη0 hc) (g (c,y)) hdg
    rw [hG] at he
    exact ⟨hG,(le_div_iff₀ (zero_lt_one.trans hL)).2 (by simpa [mul_comm] using he)⟩
  · intro c hc
    apply (hInj c (ball_subset_ball hη1 hc)).mono
    intro y hy
    rw [mem_closedBall]
    have h₁ := dist_triangle y (ψ c) z₀
    have h₂ := mem_closedBall.1 hy
    have h₃ := hcenter c hc
    linarith [(min_le_right δ (min ρ r₁)).trans (min_le_right ρ r₁)]

end GeneralMultibrot.RepellingMovingInverse
