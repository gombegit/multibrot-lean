module

public import GeneralMultibrot.GreenPotential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-! # Actual Böttcher series near infinity, valid in every degree.

For f_c(z)=z^d+c the escape estimates give norm c/norm(f_c^n z)^d < 1/2
on the outward invariant region 2 < norm z, norm c ≤ norm z. The
principal logarithm can therefore be summed by its absolutely convergent
weighted series without any choice of branches. This proves the functional
equation and identification of log modulus with the actual Green potential.
It is the usual telescope construction, not an assumption of a global chart.
-/

open Set Filter Topology Metric Complex Function
open scoped BigOperators

namespace GeneralMultibrot.BoettcherNearInfinity

/-- A forward invariant region on which the power-series log is unambiguous. -/
def outerRegion (c z : ℂ) : Prop := 2 < ‖z‖ ∧ ‖c‖ ≤ ‖z‖

theorem iterate_norm_ge (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) (n : ℕ) :
    ‖z‖ ≤ ‖(criticalIter d c)^[n] z‖ := by
  have h := escape hd (r := 1) le_rfl hz.2 (by linarith [hz.1]) n
  simpa using h

theorem outerRegion_iterate (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) (n : ℕ) :
    outerRegion c ((criticalIter d c)^[n] z) :=
  ⟨hz.1.trans_le (iterate_norm_ge d hd hz n), hz.2.trans (iterate_norm_ge d hd hz n)⟩

theorem outerRegion_step (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    outerRegion c (criticalIter d c z) := by
  simpa using outerRegion_iterate d hd hz 1

theorem nonzero_of_outerRegion {c z : ℂ} (hz : outerRegion c z) : z ≠ 0 := by
  intro h
  have h' := hz.1
  rw [h, norm_zero] at h'
  norm_num at h'

/-- The relative correction of the leading monomial in one iteration. -/
noncomputable def correction (d : ℕ) (c z : ℂ) (n : ℕ) : ℂ := c / (((criticalIter d c)^[n] z) ^ d)

theorem correction_norm_le_same (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) : ‖correction d c z n‖ ≤ ‖c‖ / ‖z‖ ^ d := by
  rw [correction, norm_div, norm_pow]
  gcongr
  · exact pow_pos (by linarith [hz.1]) _
  · exact iterate_norm_ge d hd hz n

theorem correction_norm_le_half (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) : ‖correction d c z n‖ ≤ 1 / 2 := by
  apply (correction_norm_le_same d hd hz n).trans
  have hzpos : 0 < ‖z‖ := by linarith [hz.1]
  apply (div_le_iff₀ (pow_pos hzpos _)).2
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith [hz.1]) hd
  nlinarith [hz.1, hz.2]

theorem correction_slitPlane (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) : 1 + correction d c z n ∈ Complex.slitPlane :=
  mem_slitPlane_of_norm_lt_one ((correction_norm_le_half d hd hz n).trans_lt (by norm_num))

theorem correction_add_one_ne_zero (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) : 1 + correction d c z n ≠ 0 :=
  slitPlane_ne_zero (correction_slitPlane d hd hz n)

/-- Exact factorization of the polynomial using the initial-point correction. -/
theorem factor_step (d : ℕ) (c z : ℂ) (hz : z ≠ 0) :
    criticalIter d c z = z ^ d * (1 + correction d c z 0) := by
  simp only [criticalIter, correction, Function.iterate_zero, id_eq]
  field_simp

noncomputable def boettcherTerm (d : ℕ) (c z : ℂ) (n : ℕ) : ℂ :=
    Complex.log (1 + correction d c z n) / (d : ℂ) ^ (n + 1)

noncomputable def boettcherLog (d : ℕ) (c z : ℂ) : ℂ := ∑' n : ℕ, boettcherTerm d c z n

noncomputable def boettcherPhi (d : ℕ) (c z : ℂ) : ℂ := z * Complex.exp (boettcherLog d c z)

theorem norm_boettcherTerm_le_geometric (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) : ‖boettcherTerm d c z n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hlog : ‖Complex.log (1 + correction d c z n)‖ ≤ 1 := by
    have h := Complex.norm_log_one_add_half_le_self (correction_norm_le_half d hd hz n)
    nlinarith [correction_norm_le_half d hd hz n]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  rw [boettcherTerm, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ 1 / (d : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ (n + 1) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      rw [div_pow, one_pow]
      have h2 : 0 < (2 : ℝ) ^ n := by positivity
      apply (div_le_div_iff₀ (by positivity) h2).2
      linarith

theorem summable_boettcherTerm (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    Summable (boettcherTerm d c z) :=
  summable_geometric_two.of_norm_bounded (norm_boettcherTerm_le_geometric d hd hz)

theorem norm_summable_boettcherTerm (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    Summable fun n => ‖boettcherTerm d c z n‖ :=
  summable_geometric_two.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_boettcherTerm_le_geometric d hd hz)

/-- Identity of individual terms under the shift by one actual iterate. -/
theorem boettcherTerm_step (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) (n : ℕ) :
    boettcherTerm d c z (n + 1) = (d : ℂ)⁻¹ * boettcherTerm d c (criticalIter d c z) n := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [boettcherTerm, correction, Function.iterate_succ_apply]
  rw [pow_succ]
  field_simp

/-- Exact equality of the logarithm after the change of starting point. -/
theorem boettcherLog_step (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    (d : ℂ) * boettcherLog d c z = Complex.log (1 + correction d c z 0) +
      boettcherLog d c (criticalIter d c z) := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hs := summable_boettcherTerm d hd hz
  have hs' := summable_boettcherTerm d hd (outerRegion_step d hd hz)
  have htail : (∑' n : ℕ, boettcherTerm d c z (n + 1)) =
      (d : ℂ)⁻¹ * boettcherLog d c (criticalIter d c z) := by
    unfold boettcherLog
    rw [← hs'.tsum_mul_left]
    exact tsum_congr (boettcherTerm_step d hd c z)
  unfold boettcherLog at *
  rw [hs.tsum_eq_zero_add, htail]
  simp only [boettcherTerm, Nat.zero_add, pow_one]
  field_simp

/-- The constructed near-infinity coordinate satisfies the actual Böttcher equation. -/
theorem boettcherPhi_step (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    boettcherPhi d c (criticalIter d c z) = (boettcherPhi d c z) ^ d := by
  calc
    _ = z ^ d * (1 + correction d c z 0) * Complex.exp (boettcherLog d c (criticalIter d c z)) := by
      unfold boettcherPhi
      rw [← factor_step d c z (nonzero_of_outerRegion hz)]
    _ = z ^ d * Complex.exp (Complex.log (1 + correction d c z 0) +
          boettcherLog d c (criticalIter d c z)) := by
      rw [Complex.exp_add, Complex.exp_log (correction_add_one_ne_zero d hd hz 0), mul_assoc]
    _ = _ := by
      rw [← boettcherLog_step d hd hz, Complex.exp_nat_mul, boettcherPhi, mul_pow]

theorem boettcherPhi_ne_zero (d : ℕ) {c z : ℂ} (hz : outerRegion c z) :
    boettcherPhi d c z ≠ 0 := mul_ne_zero (nonzero_of_outerRegion hz) (Complex.exp_ne_zero _)

/-- Exact real-log correction for an iteration at a point in the outer region. -/
theorem logPlus_step_real (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    logPlus (criticalIter d c z) = (d : ℝ) * logPlus z +
      (Complex.log (1 + correction d c z 0)).re := by
  have hw := outerRegion_step d hd hz
  have hz1 : 1 ≤ ‖z‖ := by linarith [hz.1]
  have hw1 : 1 ≤ ‖criticalIter d c z‖ := by linarith [hw.1]
  unfold logPlus
  rw [max_eq_right hw1, max_eq_right hz1, factor_step d c z (nonzero_of_outerRegion hz),
    norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 (nonzero_of_outerRegion hz)))
      (norm_ne_zero_iff.2 (correction_add_one_ne_zero d hd hz 0)), Real.log_pow, Complex.log_re]

theorem greenApprox_step_boettcherTerm (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) :
    greenApprox d c z (n + 1) = greenApprox d c z n + (boettcherTerm d c z n).re := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold greenApprox boettcherTerm
  rw [Function.iterate_succ_apply', logPlus_step_real d hd (outerRegion_iterate d hd hz n)]
  simp only [correction, Function.iterate_zero, id_eq]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re, pow_succ]
  field_simp

theorem greenApprox_eq_sum (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) (n : ℕ) :
    greenApprox d c z n = logPlus z + (∑ i ∈ Finset.range n, boettcherTerm d c z i).re := by
  induction n with
  | zero => simp [greenApprox]
  | succ n ih =>
      rw [greenApprox_step_boettcherTerm d hd hz, ih, Finset.sum_range_succ, Complex.add_re]
      ring

/-- Real part of the constructed logarithmic series gives the actual Green potential. -/
theorem greenPotential_eq_boettcherLog (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    greenPotential d c z = logPlus z + (boettcherLog d c z).re := by
  have hlimit := (summable_boettcherTerm d hd hz).hasSum.tendsto_sum_nat
  have hcont := Complex.continuous_re.continuousAt.tendsto.comp hlimit
  have hlimit' : Tendsto (fun n : ℕ => logPlus z +
      (∑ i ∈ Finset.range n, boettcherTerm d c z i).re) atTop
      (𝓝 (logPlus z + (boettcherLog d c z).re)) :=
    tendsto_const_nhds.add hcont
  refine tendsto_nhds_unique (greenPotential_tendsto d hd c z) ?_
  exact hlimit'.congr fun n => (greenApprox_eq_sum d hd hz n).symm

/-- The modulus of the constructed, actual coordinate equals exp of the actual Green potential. -/
theorem log_norm_boettcherPhi_eq_greenPotential (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) : Real.log ‖boettcherPhi d c z‖ = greenPotential d c z := by
  have hz1 : 1 ≤ ‖z‖ := by linarith [hz.1]
  rw [boettcherPhi, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.2 (nonzero_of_outerRegion hz)) (Real.exp_ne_zero _), Real.log_exp,
    greenPotential_eq_boettcherLog d hd hz, logPlus, max_eq_right hz1]

/-- The summable bound retains the original parameter and original dynamical radius. -/
theorem norm_boettcherTerm_le_scaled (d : ℕ) (hd : 2 ≤ d) {c z : ℂ}
    (hz : outerRegion c z) (n : ℕ) :
    ‖boettcherTerm d c z n‖ ≤ (((3 / 2 : ℝ) * ‖c‖ / ‖z‖ ^ d) / 2) / 2 ^ n := by
  let C : ℝ := (3 / 2 : ℝ) * ‖c‖ / ‖z‖ ^ d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog := (Complex.norm_log_one_add_half_le_self (correction_norm_le_half d hd hz n)).trans
    (mul_le_mul_of_nonneg_left (correction_norm_le_same d hd hz n) (by norm_num))
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  rw [boettcherTerm, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ C / (d : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right (by simpa [C, mul_div_assoc] using hlog) (by positivity)
    _ ≤ C / (2 : ℝ) ^ (n + 1) := by gcongr
    _ = _ := by rw [pow_succ]; dsimp [C]; field_simp

theorem norm_boettcherLog_le (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    ‖boettcherLog d c z‖ ≤ (3 / 2 : ℝ) * ‖c‖ / ‖z‖ ^ d := by
  let C : ℝ := (3 / 2 : ℝ) * ‖c‖ / ‖z‖ ^ d
  have hsum := norm_summable_boettcherTerm d hd hz
  calc
    _ ≤ ∑' n, ‖boettcherTerm d c z n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, C / 2 / 2 ^ n := hsum.tsum_le_tsum (norm_boettcherTerm_le_scaled d hd hz)
      (summable_geometric_two' C)
    _ = _ := tsum_geometric_two' C

theorem norm_boettcherLog_le_radius (d : ℕ) (hd : 2 ≤ d) {c z : ℂ} (hz : outerRegion c z) :
    ‖boettcherLog d c z‖ ≤ (3 / 2 : ℝ) / ‖z‖ := by
  have hzpos : 0 < ‖z‖ := by linarith [hz.1]
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith [hz.1]) hd
  apply (norm_boettcherLog_le d hd hz).trans
  apply (div_le_div_iff₀ (pow_pos hzpos _) hzpos).2
  calc
    (3 / 2 : ℝ) * ‖c‖ * ‖z‖ ≤ (3 / 2 : ℝ) * ‖z‖ * ‖z‖ := by gcongr; exact hz.2
    _ = (3 / 2 : ℝ) * ‖z‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The normalization is uniform even if the parameter varies with the escaping point. -/
theorem tendsto_boettcherLog_zero {α : Type*} {F : Filter α} (d : ℕ) (hd : 2 ≤ d)
    {c z : α → ℂ} (hout : ∀ᶠ t in F, outerRegion (c t) (z t))
    (hz : Tendsto (fun t => ‖z t‖) F atTop) :
    Tendsto (fun t => boettcherLog d (c t) (z t)) F (𝓝 0) := by
  have hbound : ∀ᶠ t in F, ‖boettcherLog d (c t) (z t)‖ ≤ (3 / 2 : ℝ) / ‖z t‖ :=
    hout.mono fun t ht => norm_boettcherLog_le_radius d hd ht
  refine squeeze_zero_norm' hbound ?_
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hz).const_mul (3 / 2 : ℝ)

theorem tendsto_boettcherPhi_ratio_one {α : Type*} {F : Filter α} (d : ℕ) (hd : 2 ≤ d)
    {c z : α → ℂ} (hout : ∀ᶠ t in F, outerRegion (c t) (z t))
    (hz : Tendsto (fun t => ‖z t‖) F atTop) :
    Tendsto (fun t => boettcherPhi d (c t) (z t) / z t) F (𝓝 1) := by
  have he := (Complex.continuous_exp.continuousAt (x := 0)).tendsto.comp
    (tendsto_boettcherLog_zero d hd hout hz)
  have he' : Tendsto (fun t => Complex.exp (boettcherLog d (c t) (z t))) F (𝓝 1) := by
    rw [← Complex.exp_zero]
    exact he.congr fun t => by simp only [Function.comp_apply]
  refine he'.congr' ?_
  filter_upwards [hout] with t ht
  unfold boettcherPhi
  field_simp [nonzero_of_outerRegion ht]

theorem tendsto_boettcherPhi_at_infty (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    Tendsto (fun z : ℂ => boettcherPhi d c z / z) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  refine tendsto_boettcherPhi_ratio_one d hd (c := fun _ => c) (z := id) ?_ hn
  filter_upwards [hn.eventually_gt_atTop (2 : ℝ), hn.eventually_ge_atTop ‖c‖] with z h1 h2
  exact ⟨h1, h2⟩

/-- In particular the exterior parameter-coordinate germ tends to identity. -/
theorem tendsto_parameter_boettcher_at_infty (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun c : ℂ => boettcherPhi d c c / c) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  refine tendsto_boettcherPhi_ratio_one d hd (c := id) (z := id) ?_ hn
  filter_upwards [hn.eventually_gt_atTop (2 : ℝ)] with c h
  exact ⟨h, le_rfl⟩

/-- Holomorphy of the actual series along any holomorphic pair of parameter and dynamical input. -/
theorem differentiableOn_boettcherLog_composed (d : ℕ) (hd : 2 ≤ d)
    {U : Set ℂ} (hU : IsOpen U) {c z : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c U) (hz : DifferentiableOn ℂ z U)
    (hout : ∀ w ∈ U, outerRegion (c w) (z w)) :
    DifferentiableOn ℂ (fun w => boettcherLog d (c w) (z w)) U := by
  have hiter : ∀ n : ℕ, DifferentiableOn ℂ (fun w => (criticalIter d (c w))^[n] (z w)) U := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
        simp only [Function.iterate_succ_apply', criticalIter]
        exact (ih.pow d).add hc
  unfold boettcherLog
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n w => boettcherTerm d (c w) (z w) n) summable_geometric_two ?_ hU ?_
  · intro n
    have hcorr : DifferentiableOn ℂ (fun w => correction d (c w) (z w) n) U := by
      unfold correction
      apply hc.div ((hiter n).pow d)
      intro w hw
      exact pow_ne_zero d (nonzero_of_outerRegion (outerRegion_iterate d hd (hout w hw) n))
    have hlog : DifferentiableOn ℂ (fun w => Complex.log (1 + correction d (c w) (z w) n)) U := by
      apply ((differentiableOn_const (1 : ℂ)).add hcorr).clog
      exact fun w hw => correction_slitPlane d hd (hout w hw) n
    exact hlog.div_const _
  · exact fun n w hw => norm_boettcherTerm_le_geometric d hd (hout w hw) n

theorem differentiableOn_boettcherPhi_composed (d : ℕ) (hd : 2 ≤ d)
    {U : Set ℂ} (hU : IsOpen U) {c z : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c U) (hz : DifferentiableOn ℂ z U)
    (hout : ∀ w ∈ U, outerRegion (c w) (z w)) :
    DifferentiableOn ℂ (fun w => boettcherPhi d (c w) (z w)) U :=
  hz.mul (differentiableOn_boettcherLog_composed d hd hU hc hz hout).cexp

/-- Holomorphic in the dynamical point on the open outer region for each fixed parameter. -/
theorem differentiableOn_boettcherPhi_fixed_parameter (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    DifferentiableOn ℂ (boettcherPhi d c) {z : ℂ | max 2 ‖c‖ < ‖z‖} := by
  apply differentiableOn_boettcherPhi_composed d hd (c := fun _ => c) (z := id)
    (isOpen_lt continuous_const continuous_norm) (differentiableOn_const c) differentiableOn_id
  intro w hw
  change max 2 ‖c‖ < ‖w‖ at hw
  exact ⟨(le_max_left 2 ‖c‖).trans_lt hw, (le_max_right 2 ‖c‖).trans hw.le⟩

/-- The concrete exterior parameter-coordinate germ c ↦ Φ_c(c) is holomorphic. -/
theorem differentiableOn_parameter_boettcher (d : ℕ) (hd : 2 ≤ d) :
    DifferentiableOn ℂ (fun c : ℂ => boettcherPhi d c c) {c : ℂ | 2 < ‖c‖} := by
  apply differentiableOn_boettcherPhi_composed d hd (c := id) (z := id)
    (isOpen_lt continuous_const continuous_norm) differentiableOn_id differentiableOn_id
  exact fun c hc => ⟨hc, le_rfl⟩

end GeneralMultibrot.BoettcherNearInfinity
