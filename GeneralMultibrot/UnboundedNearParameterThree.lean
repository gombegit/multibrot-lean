/- Exact physical parameter bound for period at least two and near-unit multiplier. -/
module
public import GeneralMultibrot.Parameters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedNearParameterThree
set_option maxHeartbeats 1000000

lemma norm_periodic_lt_parameter_half {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : PeriodicPointOfPeriod d c z n) (hc : 3<‖c‖) : ‖z‖<‖c‖-1/2 := by
  by_contra! hn
  have hz1 : 1≤‖z‖ := by linarith
  have hzsq : ‖z‖^2 ≤ ‖z‖^d := pow_le_pow_right₀ hz1 hd
  have hsq : 2*‖c‖<‖z‖^2 := by
    nlinarith [sq_nonneg (‖c‖-3),mul_nonneg (show 0≤‖z‖-(‖c‖-1/2) by linarith)
      (show 0≤‖z‖+(‖c‖-1/2) by linarith)]
  have hnext := norm_periodicPoint_le_max hd (hz.iterate 1)
  rw [max_eq_right (by linarith : (2:ℝ)≤‖c‖)] at hnext
  have hN := norm_sub_le (orbitPoint d c z 1) c
  rw [show orbitPoint d c z 1-c=z^d by simp [orbitPoint,criticalIter],norm_pow] at hN
  linarith

lemma periodic_step_gt_sqrt_two {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : PeriodicPointOfPeriod d c z n) (hc : 3<‖c‖) :
    Real.sqrt 2 < (d:ℝ)*‖z‖^(d-1) := by
  have hNext := norm_periodic_lt_parameter_half hd (hz.iterate 1) hc
  have hN := norm_sub_le (orbitPoint d c z 1) (z^d)
  rw [show orbitPoint d c z 1-z^d=c by simp [orbitPoint,criticalIter],norm_pow] at hN
  have hzP : (1/2:ℝ)<‖z‖^d := by linarith
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs := Real.sqrt_nonneg (2:ℝ)
  rcases eq_or_lt_of_le hd with rfl|hd3
  · norm_num at hzP ⊢
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (show 0≤Real.sqrt 2+2*‖z‖ by positivity)]
  · have hdR : (3:ℝ)≤d := by exact_mod_cast (show 3≤d by omega)
    by_cases hZ : ‖z‖<1
    · have hp : ‖z‖^d ≤ ‖z‖^(d-1) := by
        rw [show d=d-1+1 by omega,pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hZ.le
      have h1 : (3/2:ℝ)<(d:ℝ)*‖z‖^(d-1) := by nlinarith [mul_nonneg (sub_nonneg.2 hdR) (pow_nonneg (norm_nonneg z) (d-1))]
      have h2 : Real.sqrt 2 < 3/2 := by nlinarith
      exact h2.trans h1
    · have hpow : 1≤‖z‖^(d-1) := one_le_pow₀ (le_of_not_gt hZ)
      have h1 : (3:ℝ)≤(d:ℝ)*‖z‖^(d-1) := hdR.trans (le_mul_of_one_le_right (by positivity) hpow)
      have h2 : Real.sqrt 2 < 3 := by nlinarith
      exact h2.trans_le h1

/-- All actual period-n cycles, n≥2: multiplier ≤2 implies |c|≤3. -/
theorem near_parameter_le_three {d n : ℕ} (hd : 2≤d) (hn : 2≤n)
    {c z : ℂ} (hz : PeriodicPointOfPeriod d c z n) (hM : ‖cycleMultiplier d c z n‖≤2) : ‖c‖≤3 := by
  by_contra! hc
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1≤Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hP : (Real.sqrt 2)^n < ‖cycleMultiplier d c z n‖ := by
    rw [cycleMultiplier,Complex.norm_prod]
    calc (Real.sqrt 2)^n = ∏ i∈Finset.range n, Real.sqrt 2 := by simp
      _ < ∏ i∈Finset.range n, ‖(d:ℂ)*orbitPoint d c z i^(d-1)‖ := by
        apply Finset.prod_lt_prod_of_nonempty₀ (fun i _=>hs) _ ⟨0,Finset.mem_range.2 (by omega)⟩
        intro i hi
        rw [norm_mul,Complex.norm_natCast,norm_pow]
        exact periodic_step_gt_sqrt_two hd (hz.iterate i) hc
  have h2 : (2:ℝ)≤(Real.sqrt 2)^n := by calc
    (2:ℝ) = (Real.sqrt 2)^2 := (Real.sq_sqrt (by norm_num)).symm
    _ ≤ (Real.sqrt 2)^n := pow_le_pow_right₀ hs1 hn
  linarith

end GeneralMultibrot.UnboundedNearParameterThree
