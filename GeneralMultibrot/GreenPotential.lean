module

public import GeneralMultibrot.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! General-degree adaptation of the escape-potential argument in
    KaarelKurik/mandelbrot-mlc, fixed commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
    MLC/FiniteOrbit.lean §The escape potential, Apache-2.0.
    Modified to use the actual d-th-power dynamics and d-dependent scaling. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot

noncomputable def logPlus (z : ℂ) : ℝ := Real.log (max 1 ‖z‖)

theorem logPlus_nonneg (z : ℂ) : 0 ≤ logPlus z := Real.log_nonneg (le_max_left _ _)

/-- Uniform error for one application of the actual degree-d polynomial. -/
theorem logPlus_step (d : ℕ) (c z : ℂ) :
    |logPlus (criticalIter d c z) - (d : ℝ) * logPlus z| ≤ Real.log (1 + ‖c‖) := by
  have a0 : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have b0 : 0 < max 1 ‖criticalIter d c z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have k0 : 0 < 1 + ‖c‖ := by positivity
  have h2 : (d : ℝ) * logPlus z = Real.log ((max 1 ‖z‖) ^ d) := by rw [logPlus, Real.log_pow]
  have a1 := le_max_left 1 ‖z‖
  have b1 := le_max_left 1 ‖criticalIter d c z‖
  have b2 := le_max_right 1 ‖criticalIter d c z‖
  have c0 := norm_nonneg c
  rw [h2, abs_le]
  constructor
  · have h : (max 1 ‖z‖) ^ d ≤ (1 + ‖c‖) * max 1 ‖criticalIter d c z‖ := by
      have e1 : ‖z‖ ^ d ≤ ‖criticalIter d c z‖ + ‖c‖ := by
        have hh := norm_sub_le (criticalIter d c z) c
        rwa [criticalIter, add_sub_cancel_right, norm_pow] at hh
      rcases max_cases 1 ‖z‖ with ⟨h', -⟩ | ⟨h', -⟩
      · rw [h', one_pow]
        nlinarith
      · rw [h']
        nlinarith
    have hg := Real.log_le_log (by positivity : 0 < (max 1 ‖z‖) ^ d) h
    rw [Real.log_mul k0.ne' b0.ne'] at hg
    unfold logPlus
    linarith
  · have h : max 1 ‖criticalIter d c z‖ ≤ (1 + ‖c‖) * (max 1 ‖z‖) ^ d := by
      have e1 : ‖criticalIter d c z‖ ≤ ‖z‖ ^ d + ‖c‖ := by
        unfold criticalIter
        exact (norm_add_le _ _).trans (by rw [norm_pow])
      have e2 : 1 ≤ (max 1 ‖z‖) ^ d := one_le_pow₀ a1
      have e3 : ‖z‖ ^ d ≤ (max 1 ‖z‖) ^ d := by gcongr; exact le_max_right _ _
      refine max_le ?_ ?_ <;> nlinarith
    have hg := Real.log_le_log b0 h
    rw [Real.log_mul k0.ne' (by positivity)] at hg
    unfold logPlus
    linarith

noncomputable def greenApprox (d : ℕ) (c z : ℂ) (j : ℕ) : ℝ :=
    logPlus ((criticalIter d c)^[j] z) / (d : ℝ) ^ j

noncomputable def greenPotential (d : ℕ) (c z : ℂ) : ℝ :=
    limUnder atTop (greenApprox d c z)

theorem greenApprox_dist (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) (j : ℕ) :
    dist (greenApprox d c z j) (greenApprox d c z (j + 1)) ≤
      Real.log (1 + ‖c‖) / 2 / 2 ^ j := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (1 + ‖c‖) := Real.log_nonneg (by linarith [norm_nonneg c])
  rw [dist_comm, Real.dist_eq]
  unfold greenApprox
  rw [Function.iterate_succ_apply']
  have h : logPlus (criticalIter d c ((criticalIter d c)^[j] z)) / (d : ℝ) ^ (j + 1) -
      logPlus ((criticalIter d c)^[j] z) / (d : ℝ) ^ j =
      (logPlus (criticalIter d c ((criticalIter d c)^[j] z)) -
        (d : ℝ) * logPlus ((criticalIter d c)^[j] z)) / (d : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    field_simp
  rw [h, abs_div, abs_of_pos (pow_pos hdR _)]
  calc
    _ ≤ Real.log (1 + ‖c‖) / (d : ℝ) ^ (j + 1) := by gcongr; exact logPlus_step d c _
    _ ≤ Real.log (1 + ‖c‖) / (2 : ℝ) ^ (j + 1) := by
      gcongr
    _ = _ := by rw [pow_succ]; ring

theorem greenPotential_tendsto (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) :
    Tendsto (greenApprox d c z) atTop (𝓝 (greenPotential d c z)) :=
  (cauchySeq_of_le_geometric_two (greenApprox_dist d hd c z)).tendsto_limUnder

theorem greenPotential_nonneg (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) :
    0 ≤ greenPotential d c z :=
  ge_of_tendsto' (greenPotential_tendsto d hd c z) fun j =>
    div_nonneg (logPlus_nonneg _) (by positivity)

/-- The Green potential satisfies the exact degree-d functional equation. -/
theorem greenPotential_step (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) :
    greenPotential d c (criticalIter d c z) = (d : ℝ) * greenPotential d c z := by
  refine tendsto_nhds_unique (greenPotential_tendsto d hd c (criticalIter d c z)) ?_
  have h := ((tendsto_add_atTop_iff_nat 1).2 (greenPotential_tendsto d hd c z)).const_mul (d : ℝ)
  refine h.congr fun j => ?_
  unfold greenApprox
  rw [Function.iterate_succ_apply, pow_succ]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

theorem greenPotential_iterate (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) (n : ℕ) :
    greenPotential d c ((criticalIter d c)^[n] z) = (d : ℝ)^n * greenPotential d c z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', greenPotential_step d hd, ih, pow_succ]; ring

/-- Uniform tail error; the estimate is independent of the initial dynamical point. -/
theorem greenPotential_tail (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) (n : ℕ) :
    dist (greenApprox d c z n) (greenPotential d c z) ≤ Real.log (1 + ‖c‖) / 2 ^ n :=
  dist_le_of_le_geometric_two_of_tendsto (greenApprox_dist d hd c z)
    (greenPotential_tendsto d hd c z) n

theorem greenPotential_error (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) :
    |logPlus z - greenPotential d c z| ≤ Real.log (1 + ‖c‖) := by
  have h := greenPotential_tail d hd c z 0
  simpa [greenApprox, Real.dist_eq] using h

/-- Bounded critical orbit implies vanishing potential, without invoking MLC. -/
theorem greenPotential_zero_of_mem {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) : greenPotential d c 0 = 0 := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 ((mem_multibrotSet_iff_bounded d c).1 hc)
  refine tendsto_nhds_unique (greenPotential_tendsto d hd c 0) ?_
  refine squeeze_zero (fun j => div_nonneg (logPlus_nonneg _) (by positivity))
    (g := fun j : ℕ => Real.log (max 1 B) / (d : ℝ) ^ j) (fun j => ?_) ?_
  · unfold greenApprox logPlus
    gcongr
    exact hB _ ⟨j, rfl⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hdR)

/-- Outside the bounded-orbit locus the actual potential is strictly positive. -/
theorem greenPotential_pos_of_not_mem {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∉ multibrotSet d) : 0 < greenPotential d c 0 := by
  have hb : ¬ Bornology.IsBounded (Set.range (criticalOrbit d c)) :=
    fun h => hc ((mem_multibrotSet_iff_bounded d c).2 h)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 + ‖c‖ < ‖criticalOrbit d c n‖ := by
    by_contra h
    apply hb
    apply isBounded_iff_forall_norm_le.2
    refine ⟨1 + ‖c‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact not_lt.mp (fun hlt => h ⟨n, hlt⟩)
  have hl : Real.log (1 + ‖c‖) < logPlus (criticalOrbit d c n) :=
    Real.log_lt_log (by positivity) (hn.trans_le (le_max_right _ _))
  have he := greenPotential_error d hd c (criticalOrbit d c n)
  have hp : 0 < greenPotential d c (criticalOrbit d c n) := by linarith [le_abs_self (logPlus (criticalOrbit d c n) - greenPotential d c (criticalOrbit d c n))]
  rw [criticalOrbit, greenPotential_iterate d hd c 0 n] at hp
  exact pos_of_mul_pos_right hp (pow_nonneg (by positivity : 0 ≤ (d : ℝ)) _)

/-- The zero set of the actual Green potential is exactly M_d. -/
theorem greenPotential_zero_iff_mem {d : ℕ} (hd : 2 ≤ d) {c : ℂ} :
    greenPotential d c 0 = 0 ↔ c ∈ multibrotSet d := by
  constructor
  · intro h
    by_contra hc
    exact (greenPotential_pos_of_not_mem hd hc).ne' h
  · exact greenPotential_zero_of_mem hd

/-- Each approximant is a continuous function jointly in c and the initial z. -/
theorem continuous_greenApprox (d n : ℕ) :
    Continuous fun p : ℂ × ℂ => greenApprox d p.1 p.2 n := by
  have hiter : ∀ n : ℕ, Continuous fun p : ℂ × ℂ => (criticalIter d p.1)^[n] p.2 := by
    intro n
    induction n with
    | zero => simpa using continuous_snd
    | succ n ih =>
        simp only [Function.iterate_succ_apply', criticalIter]
        exact (ih.pow d).add continuous_fst
  have hlp : Continuous logPlus := (continuous_const.max continuous_norm).log
    (fun z => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  unfold greenApprox
  exact (hlp.comp (hiter n)).div_const _

/-- The Green potential is jointly continuous in the parameter and the initial
    dynamical point: the explicit geometric error is uniform on bounded
    parameter neighborhoods, so the continuous approximants control it. -/
theorem continuous_greenPotential (d : ℕ) (hd : 2 ≤ d) :
    Continuous fun p : ℂ × ℂ => greenPotential d p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := Real.log (2 + ‖p.1‖)
  have ht : Tendsto (fun n : ℕ => C / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨N, hN⟩ := (ht.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 3 by linarith))).exists
  obtain ⟨δ, hδ, happ⟩ := Metric.continuousAt_iff.mp
    ((continuous_greenApprox d N).continuousAt (x := p)) (ε / 3) (by linarith)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro q hq
  have hqδ := hq.trans_le (min_le_left δ 1)
  have hq1 := hq.trans_le (min_le_right δ 1)
  have hqfst : dist q.1 p.1 < 1 := by
    rw [Prod.dist_eq] at hq1
    exact (le_max_left _ _).trans_lt hq1
  have hqnorm : ‖q.1‖ ≤ ‖p.1‖ + dist q.1 p.1 := by
    calc
      ‖q.1‖ = ‖(q.1 - p.1) + p.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖q.1 - p.1‖ + ‖p.1‖ := norm_add_le _ _
      _ = _ := by rw [dist_eq_norm, add_comm]
  have logq : Real.log (1 + ‖q.1‖) ≤ C := by
    apply Real.log_le_log (by positivity)
    linarith
  have logp : Real.log (1 + ‖p.1‖) ≤ C := by
    apply Real.log_le_log (by positivity)
    linarith
  have hqtail : dist (greenPotential d q.1 q.2) (greenApprox d q.1 q.2 N) < ε / 3 := by
    rw [dist_comm]
    apply (greenPotential_tail d hd q.1 q.2 N).trans_lt
    apply lt_of_le_of_lt _ hN
    gcongr
  have hptail : dist (greenApprox d p.1 p.2 N) (greenPotential d p.1 p.2) < ε / 3 := by
    apply (greenPotential_tail d hd p.1 p.2 N).trans_lt
    apply lt_of_le_of_lt _ hN
    gcongr
  have hmiddle := happ hqδ
  have t1 := dist_triangle (greenPotential d q.1 q.2) (greenApprox d q.1 q.2 N) (greenPotential d p.1 p.2)
  have t2 := dist_triangle (greenApprox d q.1 q.2 N) (greenApprox d p.1 p.2 N) (greenPotential d p.1 p.2)
  linarith

end GeneralMultibrot
