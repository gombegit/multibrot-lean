module

public import GeneralMultibrot.PostcriticalPhaseCorrespondence

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.MovingOrbitInverse

namespace GeneralMultibrot.ActualLandingPhasePeriod

set_option maxHeartbeats 1000000

/-- If a true dynamical ray lands at z, its q-fold actual image phase
lands at the true q-th orbit point. -/
theorem image_ray_lands {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c u z : ℂ} (hc : c∈multibrotSet d)
    (hu : ‖u‖=1) (q : ℕ)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (rayPt χ c (u^(d^q))) (𝓝[>] 0) (𝓝 (orbitPoint d c z q)) := by
  let D : ℝ := (d:ℝ)^q
  have hD : 0<D := by dsimp [D]; positivity
  have ht : Tendsto (fun t : ℝ=>t/D) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_ ,?_⟩
    · simpa using
        (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const D
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hD
  have hc' : Continuous (fun z : ℂ=>orbitPoint d c z q) :=
    (continuous_orbitPoint_joint d q).comp (continuous_const.prodMk continuous_id)
  have h := hc'.continuousAt.tendsto.comp (hland.comp ht)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change orbitPoint d c (rayPt χ c u (t/D)) q=rayPt χ c (u^(d^q)) t
  rw [show orbitPoint d c (rayPt χ c u (t/D)) q=(criticalIter d c)^[q] (rayPt χ c u (t/D)) from rfl,
    map_iterate_ray hd C hc hu (div_pos ht' hD)]
  change rayPt χ c (u^(d^q)) (D*(t/D))=_
  congr 1
  field_simp

/-- On the actual landing-phase fiber of a point with nonzero derivative
of the given iterate, the corresponding power map is injective. -/
theorem landing_power_injective {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z u v : ℂ} (hc : c∈multibrotSet d) {p : ℕ}
    (hm : cycleMultiplier d c z p≠0) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z))
    (hland' : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 z))
    (he : u^(d^p)=v^(d^p)) : u=v := by
  obtain ⟨η,hη,r,hr,hI⟩ := moving_orbit_locally_injective hm
  obtain ⟨t,ht,huB,hvB⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
    ((hland.eventually (ball_mem_nhds z hr)).and (hland'.eventually (ball_mem_nhds z hr)))).exists
  have hEq : orbitPoint d c (rayPt χ c u t) p=orbitPoint d c (rayPt χ c v t) p := by
    change (criticalIter d c)^[p] (rayPt χ c u t)=(criticalIter d c)^[p] (rayPt χ c v t)
    rw [map_iterate_ray hd C hc hu ht,map_iterate_ray hd C hc hv ht,he]
  have hpoint := hI c (mem_ball_self hη) (ball_subset_closedBall huB) (ball_subset_closedBall hvB) hEq
  have hφ := congrArg (fun z=>φ (c,z)) hpoint
  rw [ray_phi hd C hc hu ht,ray_phi hd C hc hv ht] at hφ
  exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hφ

/-- A rational ray landing at a noncritical periodic point is periodic
already; its eventual finite phase orbit cannot have a strictly
preperiodic tail. The proof uses only injection of the return on genuine
same-point ray landings. -/
theorem periodic_landing_eventual_phase_is_periodic {d p m n : ℕ}
    (hd : 2≤d) (hp : 0<p) (hn : 0<n) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c z u : ℂ} (hc : c∈multibrotSet d)
    (hu : ‖u‖=1) (hz : orbitPoint d c z p=z) (hm : cycleMultiplier d c z p≠0)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z))
    (hphase : (u^(d^m))^(d^n)=u^(d^m)) :
    u^(d^(p*n))=u := by
  have hphaseMul : ∀ k : ℕ,(u^(d^m))^(d^(n*k))=u^(d^m) := by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [Nat.mul_succ,pow_add,pow_mul,ih,hphase]
  have hmove : ∀ k : ℕ,Tendsto (rayPt χ c (u^(d^(p*k)))) (𝓝[>] 0) (𝓝 z) := by
    intro k
    have hf := image_ray_lands hd C hc hu (p*k) hland
    have hfix : orbitPoint d c z (p*k)=z := by
      unfold orbitPoint
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hz k
    rwa [hfix] at hf
  have hlate : (u^(d^(p*m)))^(d^(p*n))=u^(d^(p*m)) := by
    have h := congrArg (fun v : ℂ=>v^(d^(p*m-m))) (hphaseMul p)
    simp only [← pow_mul,← pow_add] at h ⊢
    have hmle : m≤p*m := by nlinarith
    have h' : m+n*p+(p*m-m)=p*m+p*n := by
      rw [Nat.mul_comm n p]
      omega
    have he : m+(p*m-m)=p*m := by omega
    rwa [h',he] at h
  have hcancel : ∀ k : ℕ, (u^(d^(p*k)))^(d^(p*n))=u^(d^(p*k)) →
      u^(d^(p*n))=u := by
    intro k
    induction k with
    | zero=>simpa
    | succ k ih=>
      intro h
      apply ih
      apply landing_power_injective hd C hc hm
        (by rw [norm_pow,norm_pow,hu,one_pow,one_pow])
        (by rw [norm_pow,hu,one_pow])
      · have h' := hmove (k+n)
        rw [Nat.mul_add,pow_add,pow_mul] at h'
        exact h'
      · exact hmove k
      · rw [← pow_mul,← pow_add,Nat.add_comm (p*n) p, pow_add,pow_mul]
        -- Normalize both sides to the phase at k+1.
        rw [show p*(k+1)=p*k+p by ring,pow_add,pow_mul] at h
        exact h
  exact hcancel m hlate

end GeneralMultibrot.ActualLandingPhasePeriod
