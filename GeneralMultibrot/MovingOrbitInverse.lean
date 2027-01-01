module

public import GeneralMultibrot.PreperiodicAccessibility
public import GeneralMultibrot.RepellingLandingMotion

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped ContDiff

namespace GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.RepellingRayStability

set_option maxHeartbeats 1000000

private theorem scalarCLM_invertible {a : ℂ} (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro v
    change (v * a⁻¹) * a = v
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  · apply ContinuousLinearMap.ext
    intro v
    change (v * a) * a⁻¹ = v
    rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]

/-- The genuine local inverse of an actual iterate is jointly analytic
in parameter and target whenever its dynamical multiplier is nonzero.
Its uniqueness germ holds for the original, not a model, polynomial. -/
theorem exists_analytic_moving_inverse {d n : ℕ} {c z : ℂ}
    (hm : cycleMultiplier d c z n≠0) :
    ∃ g : ℂ × ℂ → ℂ,
      g (c,orbitPoint d c z n)=z ∧ AnalyticAt ℂ g (c,orbitPoint d c z n) ∧
      (∀ᶠ p in 𝓝 (c,orbitPoint d c z n),orbitPoint d p.1 (g p) n=p.2) := by
  let w := orbitPoint d c z n
  let G : (ℂ × ℂ) × ℂ → ℂ := fun p=>orbitPoint d p.1.1 p.2 n-p.1.2
  have hG : AnalyticAt ℂ G ((c,w),z) := by
    have hpair : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ=>(p.1.1,p.2)) ((c,w),z) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have htarget : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ=>p.1.2) ((c,w),z) :=
      analyticAt_snd.comp analyticAt_fst
    have horb := AnalyticAt.comp (f:=fun p : (ℂ × ℂ) × ℂ=>(p.1.1,p.2))
      (analyticAt_orbitPoint_joint d n (c,z)) hpair
    exact horb.sub htarget
  have hcd : ContDiffAt ℂ ω G ((c,w),z) := hG.contDiffAt
  have hcomp : HasFDerivAt (G ∘ fun y : ℂ=>((c,w),y))
      (fderiv ℂ G ((c,w),z) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ) z :=
    hG.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (c,w) z)
  have hscalar : HasFDerivAt (G ∘ fun y : ℂ=>((c,w),y))
      (ContinuousLinearMap.toSpanSingleton ℂ (cycleMultiplier d c z n)) z :=
    ((hasDerivAt_orbitPoint d c z n).sub_const w).hasFDerivAt
  have hE := hcomp.unique hscalar
  have hinv : (fderiv ℂ G ((c,w),z) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible :=
    hE.symm ▸ scalarCLM_invertible hm
  let g := hcd.implicitFunction (by simp : (ω : ℕ∞ω)≠0) hinv
  refine ⟨g,hcd.implicitFunction_apply_self _ _,
    (hcd.contDiffAt_implicitFunction (by simp) hinv).analyticAt,?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with p hp
  change orbitPoint d p.1 (g p) n-p.2=orbitPoint d c z n-w at hp
  rw [show orbitPoint d c z n=w from rfl,sub_self] at hp
  exact sub_eq_zero.mp hp

/-- Actual finite secants give uniform local uniqueness of the moving
inverse throughout a parameter neighborhood. -/
theorem moving_orbit_locally_injective {d n : ℕ} {c z : ℂ}
    (hm : cycleMultiplier d c z n≠0) :
    ∃ η>0,∃ r>0,∀ a∈ball c η,InjOn (fun w=>orbitPoint d a w n) (closedBall z r) := by
  have hcont := continuous_secant_joint d n
  have hne : secant d c z z n≠0 := by rwa [secant_diagonal]
  have he : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (c,z,z),secant d p.1 p.2.1 p.2.2 n≠0 :=
    hcont.continuousAt.eventually (isOpen_ne.mem_nhds hne)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.1 he
  refine ⟨r/2,half_pos hr,r/2,half_pos hr,fun a ha y hy w hw hEq=>?_⟩
  have hp : (a,y,w)∈ball (c,z,z) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨(mem_ball.1 ha).trans (by linarith), (mem_closedBall.1 hy).trans_lt (by linarith),
      (mem_closedBall.1 hw).trans_lt (by linarith)⟩
  have hx := secant_sub_identity d a y w n
  change orbitPoint d a y n=orbitPoint d a w n at hEq
  rw [hEq,sub_self] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right (hB hp))

end GeneralMultibrot.MovingOrbitInverse
