module

public import GeneralMultibrot.RepellingAccessPassages

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- Actual first-exit passage data give exterior points uniformly
separated from the filled Julia set at arbitrarily late inverse times. -/
theorem AccessPassages.fat {d n : ℕ} {φ χ : ℂ × ℂ → ℂ}
    (hd : 2≤d) (hn : 0<n) (C : GlobalChart d φ χ)
    {c x w : ℂ} (hc : c∈multibrotSet d)
    {g : ℂ→ℂ} {r L B : ℝ} {u : ℕ→ℂ} {s τ : ℕ→ℝ}
    (A : AccessPassages (d:=d) n χ c x w g r B u s τ)
    (hr : 0<r) (hL : 1<L)
    (hB : B≤Real.log (Real.pi/2)-Real.pi/4)
    (hcon : ∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L) :
    ∃ η : ℝ, 0 < η ∧ ∀ N,∃ j≥N,∃ t∈Icc (s j) (τ j),
      η ≤ infDist (logRay χ c (u j) (t:ℂ)) (filledJuliaSet d c) := by
  let a := (n:ℝ)*Real.log d
  have ha : 0<a := mul_pos (by exact_mod_cast hn) (Real.log_pos (by exact_mod_cast (show 1<d by omega)))
  have hL0 : 0<L := lt_trans zero_lt_one hL
  have hκ : 0<r-r/L := sub_pos.2 (div_lt_self hr hL)
  let η := (r-r/L)*Real.pi/(64*a)
  have hη : 0<η := by dsimp [η]; positivity
  refine ⟨η,hη,fun N=>?_⟩
  obtain ⟨j,hj,hshort⟩ := infinitely_many_short_passages ha
    (B:=B) (fun j=>(A.time_bound j).2.le) N
  refine ⟨j+1,by omega,?_⟩
  by_contra! hbad
  have hsle : s (j+1)≤τ j-a := by
    rw [A.time_step]
    change s j- (n:ℝ)*Real.log d≤τ j- (n:ℝ)*Real.log d
    linarith [(A.time_bound j).1]
  have hlen := low_ray_length hd C hc (A.norm_phase (j+1)) (A.exit_step j).le
    ((A.time_bound (j+1)).2.le.trans hB) (D:=η)
    (fun v hv=>(hbad v ⟨hsle.trans hv.1,hv.2⟩).le)
  have hcontract := hcon _ (A.inside j (τ j) ⟨(A.time_bound j).1.le,le_rfl⟩)
  rw [← A.lift_step j _ ⟨(A.time_bound j).1.le,le_rfl⟩,A.exit] at hcontract
  have hdiff := norm_sub_norm_le
    (logRay χ c (u (j+1)) (τ (j+1):ℂ)-x)
    (logRay χ c (u (j+1)) ((τ j-a:ℝ):ℂ)-x)
  rw [sub_sub_sub_cancel_right,A.exit] at hdiff
  have hmul : (16*η/Real.pi)*(τ (j+1)-(τ j-a))≤(16*η/Real.pi)*(2*a) :=
    mul_le_mul_of_nonneg_left hshort (by positivity)
  have he : (16*η/Real.pi)*(2*a)=(r-r/L)/2 := by
    dsimp [η]
    field_simp
    ring
  rw [he] at hmul
  change ‖logRay χ c (u (j+1)) (τ (j+1):ℂ)-
    logRay χ c (u (j+1)) ((τ j-a:ℝ):ℂ)‖≤(16*η/Real.pi)*(τ (j+1)-(τ j-a)) at hlen
  change ‖logRay χ c (u (j+1)) ((τ j-a:ℝ):ℂ)-x‖≤r/L at hcontract
  linarith

end GeneralMultibrot.RepellingAccessibility
