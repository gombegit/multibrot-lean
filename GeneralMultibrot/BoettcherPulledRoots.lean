module

public import GeneralMultibrot.BoettcherLocalExtension

@[expose] public section

/-! Actual local holomorphic root pullbacks of the Böttcher near-infinity germ
along escaping dynamical and parameter orbits. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.BoettcherLocalExtension
open GeneralMultibrot.BoettcherNearInfinity

/-- A genuine escaping orbit meets every prescribed exterior radius. -/
theorem exists_escape_iterate_radius {d : ℕ} {c z : ℂ} (hz : z ∉ filledJuliaSet d c) (R : ℝ) :
    ∃ n : ℕ, R < ‖(criticalIter d c)^[n] z‖ := by
  by_contra! h
  apply hz
  change Bornology.IsBounded (Set.range fun n : ℕ => (criticalIter d c)^[n] z)
  refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
  rintro w ⟨n,rfl⟩
  exact h n

/-- Pull the actual germ back along a finite iterate while both c and z
    vary holomorphically. Local consistency is forced by a genuine
    holomorphic d^n-th root and its exact Green modulus. -/
theorem exists_local_boettcher_root_of_iterate (d : ℕ) (hd : 2 ≤ d)
    {c z : ℂ → ℂ} (hc : Differentiable ℂ c) (hz : Differentiable ℂ z)
    (a : ℂ) (n : ℕ) (ha : max 2 ‖c a‖ < ‖(criticalIter d (c a))^[n] (z a)‖) :
    ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H V ∧
      (∀ w ∈ V, H w ^ (d ^ n) = boettcherPhi d (c w) ((criticalIter d (c w))^[n] (z w)) ∧
        ‖H w‖ = Real.exp (greenPotential d (c w) (z w))) ∧
      (deriv (fun w => boettcherPhi d (c w) ((criticalIter d (c w))^[n] (z w))) a ≠ 0 → deriv H a ≠ 0) := by
  let P : ℂ → ℂ := fun w => (criticalIter d (c w))^[n] (z w)
  let U : Set ℂ := {w | max 2 ‖c w‖ < ‖P w‖}
  let g : ℂ → ℂ := fun w => boettcherPhi d (c w) (P w)
  have hiter : ∀ k : ℕ, Differentiable ℂ (fun w => (criticalIter d (c w))^[k] (z w)) := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
        simp only [Function.iterate_succ_apply', criticalIter]
        exact (ih.pow d).add hc
  have hU : IsOpen U := by
    exact isOpen_lt (continuous_const.max hc.continuous.norm) (hiter n).continuous.norm
  have hreg : ∀ w ∈ U, outerRegion (c w) (P w) := fun w hw =>
    ⟨(le_max_left 2 ‖c w‖).trans_lt hw, (le_max_right 2 ‖c w‖).trans hw.le⟩
  have hg : DifferentiableOn ℂ g U := differentiableOn_boettcherPhi_composed d hd hU
    hc.differentiableOn (hiter n).differentiableOn hreg
  have hga : g a ≠ 0 := boettcherPhi_ne_zero d (hreg a ha)
  have hdn : 0 < d ^ n := pow_pos (by omega) _
  obtain ⟨V,hV,hVa,hVU,H,hH,hpower⟩ := exists_local_holomorphic_root hU hg ha hga (d ^ n) hdn
  refine ⟨V,hV,hVa,H,hH,?_,?_⟩
  · intro w hw
    have ⟨hwPow, hwNZ⟩ := hpower w hw
    refine ⟨hwPow, ?_⟩
    have hG := log_norm_boettcherPhi_eq_greenPotential d hd (hreg w (hVU hw))
    change Real.log ‖g w‖ = greenPotential d (c w) (P w) at hG
    rw [← hwPow, norm_pow, Real.log_pow] at hG
    change ((d ^ n : ℕ) : ℝ) * Real.log ‖H w‖ = greenPotential d (c w) ((criticalIter d (c w))^[n] (z w)) at hG
    rw [greenPotential_iterate d hd, Nat.cast_pow] at hG
    have hlog := mul_left_cancel₀ (by positivity : (d : ℝ)^n ≠ 0) hG
    rw [← hlog, Real.exp_log (norm_pos_iff.mpr hwNZ)]
  · exact derivative_ne_zero_of_local_root hV hH hVa (fun w hw => (hpower w hw).1)

/-- For fixed c and escaping z whose orbit avoids 0, the local root is a
    conformal coordinate germ: its derivative cannot vanish. -/
theorem exists_local_unramified_boettcher (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : z ∉ filledJuliaSet d c) (hnz : ∀ k : ℕ, (criticalIter d c)^[k] z ≠ 0) :
    ∃ n : ℕ, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H V ∧ deriv H z ≠ 0 ∧
      ∀ w ∈ V, H w ^ (d ^ n) = boettcherPhi d c ((criticalIter d c)^[n] w) ∧
        ‖H w‖ = Real.exp (greenPotential d c w) := by
  obtain ⟨R,hR⟩ := eventually_cobounded_exists_radius (eventually_deriv_boettcher_ne_zero d hd c)
  obtain ⟨n,hn⟩ := exists_escape_iterate_radius hz (max R (max 2 ‖c‖))
  have hR' : R < ‖(criticalIter d c)^[n] z‖ := (le_max_left _ _).trans_lt hn
  have houter : max 2 ‖c‖ < ‖(criticalIter d c)^[n] z‖ := (le_max_right _ _).trans_lt hn
  obtain ⟨V,hV,hVz,H,hH,hPow,hD⟩ := exists_local_boettcher_root_of_iterate d hd
    (c := fun _ => c) (z := id) (differentiable_const c) differentiable_id z n houter
  have hm : cycleMultiplier d c z n ≠ 0 := by
    intro hm
    obtain ⟨i,hi,hi0⟩ := (cycleMultiplier_eq_zero_iff hd c z n).1 hm
    exact hnz i hi0
  have hfirst : HasDerivAt (boettcherPhi d c) (deriv (boettcherPhi d c) ((criticalIter d c)^[n] z))
      ((criticalIter d c)^[n] z) :=
    ((differentiableOn_boettcherPhi_fixed_parameter d hd c).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds houter)).hasDerivAt
  have hGder : deriv (fun w => boettcherPhi d c ((criticalIter d c)^[n] w)) z ≠ 0 := by
    have hdcomp := hfirst.comp z (hasDerivAt_orbitPoint d c z n)
    have hdcomp' : HasDerivAt (fun w => boettcherPhi d c ((criticalIter d c)^[n] w))
        (deriv (boettcherPhi d c) ((criticalIter d c)^[n] z) * cycleMultiplier d c z n) z := by
      simpa only [Function.comp_def, orbitPoint] using hdcomp
    rw [hdcomp'.deriv]
    exact mul_ne_zero (hR _ hR') hm
  exact ⟨n,V,hV,hVz,H,hH,hD hGder,hPow⟩

/-- With bounded critical orbit, an escaping orbit cannot meet the critical point. -/
theorem escaping_orbit_avoids_zero_of_mem {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hc : c ∈ multibrotSet d) (hz : z ∉ filledJuliaSet d c) :
    ∀ k : ℕ, (criticalIter d c)^[k] z ≠ 0 := by
  intro k hk
  have hG := greenPotential_iterate d hd c z k
  rw [hk, greenPotential_zero_of_mem hd hc] at hG
  have hp := greenPotential_pos_of_not_mem_filled hd hz
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact (mul_pos (pow_pos hdR k) hp).ne' hG.symm

/-- Over all parameters with bounded critical orbit, every exterior point has an unramified local Böttcher germ. -/
theorem exists_local_boettcher_of_mem_multibrot (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hc : c ∈ multibrotSet d) (hz : z ∉ filledJuliaSet d c) :
    ∃ n : ℕ, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H V ∧ deriv H z ≠ 0 ∧
      ∀ w ∈ V, H w ^ (d ^ n) = boettcherPhi d c ((criticalIter d c)^[n] w) ∧
        ‖H w‖ = Real.exp (greenPotential d c w) :=
  exists_local_unramified_boettcher d hd hz (escaping_orbit_avoids_zero_of_mem hd hc hz)

/-- Every escaping parameter has local analytic roots of the actual near-infinity
    Böttcher germ, with modulus exactly the parameter Green function normalization.
    No assertion of global compatibility of the local roots is made here. -/
theorem exists_local_parameter_boettcher (d : ℕ) (hd : 2 ≤ d) {a : ℂ}
    (ha : a ∉ multibrotSet d) :
    ∃ n : ℕ, ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H V ∧
      ∀ w ∈ V, H w ^ (d ^ n) = boettcherPhi d w ((criticalIter d w)^[n] w) ∧
        ‖H w‖ = Real.exp ((d : ℝ) * greenPotential d w 0) := by
  have hdpos : 0 < d := by omega
  have hs : ∀ w : ℂ, criticalIter d w 0 = w := by simp [criticalIter, zero_pow hdpos.ne']
  have hG : ∀ w : ℂ, greenPotential d w w = (d : ℝ) * greenPotential d w 0 := by
    intro w
    have h := greenPotential_step d hd w 0
    simpa only [hs w] using h
  have hz : a ∉ filledJuliaSet d a := by
    intro h
    have h0 := greenPotential_zero_of_mem_filled hd h
    rw [hG] at h0
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    exact (mul_pos hdR (greenPotential_pos_of_not_mem hd ha)).ne' h0
  obtain ⟨n,hn⟩ := exists_escape_iterate_radius hz (max 2 ‖a‖)
  obtain ⟨V,hV,hVa,H,hH,hPow,_⟩ := exists_local_boettcher_root_of_iterate d hd
    (c := id) (z := id) differentiable_id differentiable_id a n hn
  refine ⟨n,V,hV,hVa,H,hH,?_⟩
  intro w hw
  obtain ⟨hroot,hmod⟩ := hPow w hw
  refine ⟨hroot, ?_⟩
  exact hmod.trans (congrArg Real.exp (hG w))

end GeneralMultibrot.BoettcherLocalExtension
