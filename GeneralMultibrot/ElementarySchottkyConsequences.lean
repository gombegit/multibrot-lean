/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Adapted from mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/NearTools.lean, MLC/FirstVariation.lean and MLC/NearRatio.lean.
Apache-2.0, original license maintained.
Degree-neutral Schottky consequences and ratio propagation. The sole
Schottky input of the reference is discharged by ElementarySchottky.
-/
module
public import GeneralMultibrot.ElementarySchottky
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.ElementarySchottkyConsequences
set_option maxHeartbeats 2200000
/-- **Schottky's theorem** (textbook). PROVED (`Bd.schottky`). -/
def Schottky : Prop := ∀ K : ℝ, ∃ S : ℝ, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
  (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ K → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ S

theorem schottky : Schottky := ElementarySchottky.schottky_disk_bound

/-- A function bounded by `C` on a large disk is nearly constant on small disks. -/
lemma osc {g : ℂ → ℂ} {a z : ℂ} {ρ C : ℝ} (hg : DifferentiableOn ℂ g (ball a ρ))
    (hC : ∀ z ∈ ball a ρ, ‖g z‖ ≤ C) (hz : z ∈ ball a ρ) : ‖g z - g a‖ ≤ 2 * C / ρ * ‖z - a‖ := by
  have ha : a ∈ ball a ρ := mem_ball_self (nonempty_ball.1 ⟨_, hz⟩)
  have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * C) hg (fun w hw => by
    rw [mem_closedBall, dist_eq_norm_sub]
    linarith [norm_sub_le (g w) (g a), hC w hw, hC a ha]) hz
  rwa [dist_eq_norm_sub, dist_eq_norm_sub] at this

/-- Schottky on a disk of radius `ρ`. -/
lemma Schottky.disk (hS : Schottky) (K : ℝ) : ∃ S : ℝ, ∀ (g : ℂ → ℂ) (a : ℂ) (ρ : ℝ), 0 < ρ →
    DifferentiableOn ℂ g (ball a ρ) → (∀ z ∈ ball a ρ, g z ≠ 0 ∧ g z ≠ 1) → ‖g a‖ ≤ K →
    ∀ z ∈ ball a (ρ / 2), ‖g z‖ ≤ S := by
  obtain ⟨S, h⟩ := hS K
  refine ⟨S, fun g a ρ hρ hg h01 hK z hz => ?_⟩
  have hm : ∀ w ∈ ball (0 : ℂ) 1, a + ρ * w ∈ ball a ρ := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (by simpa using hw)
  have h1 := h (fun w => g (a + ρ * w)) (hg.comp (by fun_prop) hm) (fun w hw => h01 _ (hm w hw)) (by simpa using hK)
    ((z - a) / ρ) (by
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
      rw [mem_ball_iff_norm] at hz; linarith)
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h2 : a + ρ * ((z - a) / ρ) = z := by field_simp; ring
  simpa only [h2] using h1

/-- Unimodular numbers recur near `1`. -/
lemma exists_pow_near {r : ℂ} (hr : ‖r‖ = 1) {ε : ℝ} (hε : 0 < ε) : ∃ a : ℕ, 0 < a ∧ ‖1 - r ^ a‖ < ε := by
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n : ℕ => r ^ n)
    (fun n => by simp [hr])
  have hc := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc ε hε
  have h1 := hN (N + 1) (by omega) N le_rfl
  have h2 : φ N < φ (N + 1) := hφ (by omega)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  simp only [Function.comp_apply, dist_eq_norm_sub] at h1
  have h3 : r ^ φ (N + 1) - r ^ φ N = -(r ^ φ N * (1 - r ^ (φ (N + 1) - φ N))) := by
    rw [mul_sub, ← pow_add]; rw [show φ N + (φ (N + 1) - φ N) = φ (N + 1) by omega]; ring
  rwa [h3, norm_neg, norm_mul, norm_pow, hr, one_pow, one_mul] at h1

/-- **The shortest edge**, [Jas26b, proof of Lemma 15.4(a)]: the limit ratio of consecutive edges is `1`. -/
theorem edge_ratio {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ : ℝ, ∃ k₀ : ℕ, 0 < ρ₀ ∧
    ∀ (r : ℂ → ℂ) (s : ℂ) (ρ : ℝ) (k : ℕ), ρ₀ ≤ ρ → k₀ ≤ k → DifferentiableOn ℂ r (ball s ρ) →
      (∀ z ∈ ball s ρ, ‖r z‖ ≤ C) → 1 ≤ ‖r s‖ → ‖r (s - 2 * π * I)‖ ≤ 1 →
      (∀ a : ℕ, 0 < a → a < k → 1 / C ≤ ‖∑ b ∈ Finset.range a, ∏ t ∈ Finset.range b, r (s + 2 * π * I * t)‖) →
      ‖r s - 1‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have H := fun ν : ℕ => hcon (ν + 1) ν (by positivity)
  choose r s ρ k hρ hk hd hb h1 h2 h3 h4 using H
  have hρt : Tendsto ρ atTop atTop := tendsto_atTop_mono (fun ν => (by have := hρ ν; linarith : (ν : ℝ) ≤ ρ ν))
    tendsto_natCast_atTop_atTop
  have hin : ∀ w : ℂ, ∀ᶠ ν in atTop, s ν + w ∈ ball (s ν) (ρ ν) := fun w => by
    filter_upwards [hρt.eventually_gt_atTop ‖w‖] with ν hν
    simpa [mem_ball_iff_norm] using hν
  have hs0 : ∀ ν, s ν ∈ ball (s ν) (ρ ν) := fun ν =>
    mem_ball_self (lt_of_lt_of_le (by positivity) (hρ ν))
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq
    (x := fun ν => r ν (s ν)) (fun ν => by simpa using hb ν _ (hs0 ν))
  have hsh : ∀ w : ℂ, Tendsto (fun ν => r (φ ν) (s (φ ν) + w)) atTop (𝓝 x) := fun w => by
    have h5 : Tendsto (fun ν => r ν (s ν + w) - r ν (s ν)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ν => 2 * C / ρ ν * ‖w‖) ?_ ?_
      · filter_upwards [hin w] with ν hν
        have := osc (hd ν) (hb ν) hν
        rwa [add_sub_cancel_left] at this
      · simpa using (hρt.const_div_atTop (2 * C)).mul_const ‖w‖
    have := (h5.comp hφ.tendsto_atTop).add hlim
    simpa [Function.comp_def] using this
  have hx1 : ‖x‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have := (hsh (-(2 * π * I))).norm
      exact le_of_tendsto this (Eventually.of_forall fun ν => by simpa [sub_eq_add_neg] using h2 (φ ν))
    · exact ge_of_tendsto hlim.norm (Eventually.of_forall fun ν => h1 (φ ν))
  have hsum : ∀ a : ℕ, 0 < a → 1 / C ≤ ‖∑ b ∈ Finset.range a, x ^ b‖ := fun a ha => by
    have h6 : Tendsto (fun ν => ∑ b ∈ Finset.range a, ∏ t ∈ Finset.range b,
        r (φ ν) (s (φ ν) + 2 * π * I * t)) atTop (𝓝 (∑ b ∈ Finset.range a, x ^ b)) := by
      refine tendsto_finsetSum _ fun b _ => ?_
      have := tendsto_finsetProd (Finset.range b) (fun t _ => hsh (2 * π * I * (t : ℂ)))
      simpa using this
    refine ge_of_tendsto h6.norm ?_
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop a] with ν hν
    exact h3 _ a ha (hν.trans_le (hk _))
  have hx' : x = 1 := by
    by_contra hne
    have hp : 0 < ‖1 - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    obtain ⟨a, ha, ha'⟩ := exists_pow_near hx1 (ε := ‖1 - x‖ / C) (by positivity)
    have h7 := hsum a ha
    have h8 : (∑ b ∈ Finset.range a, x ^ b) * (1 - x) = 1 - x ^ a := by
      linear_combination -(geom_sum_mul x a)
    rw [← h8, norm_mul, lt_div_iff₀ hC] at ha'
    rw [div_le_iff₀ hC] at h7
    nlinarith
  have h9 : ε ≤ ‖x - 1‖ := ge_of_tendsto (hlim.sub_const 1).norm (Eventually.of_forall fun ν => (h4 (φ ν)).le)
  rw [hx', sub_self, norm_zero] at h9; linarith

/-- **The critical orbit leaves every disk**, [Jas26b, proof of Lemma 15.4(b) and Proposition 15.5(c)]. -/
theorem escape (hS : Schottky) (K : ℝ) (hK : 0 ≤ K) : ∃ ρ₀ η : ℝ, 0 < ρ₀ ∧ 0 < η ∧
    ∀ (g : ℂ → ℂ) (s q : ℂ) (ρ : ℝ), ρ₀ ≤ ρ → DifferentiableOn ℂ g (ball s ρ) →
      (∀ z ∈ ball s ρ, g z ≠ 0 ∧ g z ≠ 1) → ‖q - 1‖ ≤ η → g (s + 2 * π * I) * q = g s - 1 → K < ‖g s‖ := by
  obtain ⟨S, hS⟩ := hS.disk K
  have hpi := Real.pi_pos
  have hS' : 0 < |S| + 1 := by positivity
  refine ⟨max (4 * π + 1) (32 * π * (|S| + 1)), 1 / (4 * (|S| + 1)), by positivity, by positivity,
    fun g s q ρ hρ hg h01 hq he => ?_⟩
  by_contra hle
  push Not at hle
  have h1 := (le_max_left _ _).trans hρ
  have h2 := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hb : ∀ z ∈ ball s (ρ / 2), ‖g z‖ ≤ |S| + 1 := fun z hz =>
    (hS g s ρ hρ0 hg h01 hle z hz).trans (by linarith [le_abs_self S])
  have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos hpi]
  have hz : s + 2 * π * I ∈ ball s (ρ / 2) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hn]; linarith
  have h3 := osc (hg.mono (ball_subset_ball (by linarith))) hb hz
  rw [add_sub_cancel_left, hn] at h3
  have h4 : ‖g (s + 2 * π * I) * (q - 1)‖ ≤ 1 / 4 := by
    rw [norm_mul]
    calc _ ≤ (|S| + 1) * (1 / (4 * (|S| + 1))) := by gcongr; exact hb _ hz
      _ = 1 / 4 := by field_simp
  have h5 : 2 * (|S| + 1) / (ρ / 2) * (2 * π) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h6 : (1 : ℂ) = -(g (s + 2 * π * I) - g s) - g (s + 2 * π * I) * (q - 1) := by linear_combination he
  have h7 := congrArg norm h6
  rw [norm_one] at h7
  have h8 := norm_sub_le (-(g (s + 2 * π * I) - g s)) (g (s + 2 * π * I) * (q - 1))
  rw [norm_neg] at h8
  linarith

/-- **The variable `ς = e^{s/k}`**: a function on a left half-plane with period `2πik` and a limit at `-∞` is a
holomorphic function of `e^{s/k}`, also at `0`. -/
theorem exists_cusp {G : ℂ → ℂ} {Λ : ℝ} {k : ℕ} (hk : 0 < k) (hG : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ G s)
    (hper : ∀ s : ℂ, s.re < Λ → G (s + 2 * π * I * k) = G s) {l : ℂ} (hl : Tendsto G (comap re atBot) (𝓝 l)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 (Real.exp (Λ / k))) ∧ g 0 = l ∧
      ∀ s : ℂ, s.re < Λ → g (exp (s / k)) = G s := by
  have hpi := Real.pi_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let h : ℝ := 2 * π * k
  have hh : 0 < h := by positivity
  let F : ℂ → ℂ := fun z => if (I * z).re < Λ then G (I * z) else 0
  have hIz : ∀ z : ℂ, (I * z).re = -z.im := fun z => by simp
  have hF : Function.Periodic F h := fun z => by
    have h1 : I * (z + (h : ℝ)) = I * z + 2 * π * I * k := by simp only [h]; push_cast; ring
    have h2 : (I * (z + (h : ℝ))).re = (I * z).re := by simp [hIz]
    simp only [F, h2]
    split_ifs with h3
    · rw [h1, hper _ h3]
    · rfl
  have hq : ∀ z : ℂ, Function.Periodic.qParam h z = exp (I * z / k) := fun z => by
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [Function.Periodic.qParam]; congr 1; simp only [h]; push_cast; field_simp
  have hFd : ∀ z : ℂ, (I * z).re < Λ → DifferentiableAt ℂ F z := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z => G (I * z)) z := (hG _ hz).comp z (by fun_prop)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 z, (I * y).re < Λ :=
      (by fun_prop : Continuous fun y : ℂ => (I * y).re).continuousAt.eventually_lt_const hz
    filter_upwards [h2] with y hy
    simp only [F, if_pos hy]
  have hFl : Tendsto F (comap im atTop) (𝓝 l) := by
    have h1 : Tendsto (fun z : ℂ => I * z) (comap im atTop) (comap re atBot) := by
      rw [tendsto_comap_iff]
      exact (tendsto_neg_atTop_atBot.comp tendsto_comap).congr fun z => (hIz z).symm
    refine (hl.comp h1).congr' ?_
    have h3 : ∀ᶠ z : ℂ in comap im atTop, -Λ < z.im := tendsto_comap.eventually_gt_atTop _
    filter_upwards [h3] with z hz
    simp only [F, Function.comp_apply]
    rw [if_pos (by rw [hIz]; linarith)]
  have hFev : ∀ᶠ z : ℂ in comap im atTop, DifferentiableAt ℂ F z := by
    have h3 : ∀ᶠ z : ℂ in comap im atTop, -Λ < z.im := tendsto_comap.eventually_gt_atTop _
    filter_upwards [h3] with z hz using hFd z (by rw [hIz]; linarith)
  have hFb : BoundedAtFilter (comap im atTop) F := hFl.isBigO_one ℝ
  have h0 := Function.Periodic.differentiableAt_cuspFunction_zero hh hF hFev hFb
  haveI : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have hval : Function.Periodic.cuspFunction h F 0 = l :=
    tendsto_nhds_unique (Function.Periodic.tendsto_at_I_inf hh hF hFev hFb) hFl
  refine ⟨Function.Periodic.cuspFunction h F, fun q hq' => ?_, hval, fun s hs => ?_⟩
  · rcases eq_or_ne q 0 with rfl | hq0
    · exact h0.differentiableWithinAt
    · have h1 := Function.Periodic.qParam_right_inv hh.ne' hq0
      have h2 : (I * Function.Periodic.invQParam h q).re < Λ := by
        rw [mem_ball_zero_iff, ← h1, hq, norm_exp] at hq'
        have h3 := Real.exp_lt_exp.1 hq'
        have h4 : (I * Function.Periodic.invQParam h q / k).re = (I * Function.Periodic.invQParam h q).re / k := by
          rw [div_natCast_re]
        rw [h4] at h3
        exact (div_lt_div_iff_of_pos_right hk').1 h3
      have h3 := Function.Periodic.differentiableAt_cuspFunction hh.ne' hF (hFd _ h2)
      rw [h1] at h3
      exact h3.differentiableWithinAt
  · have h1 := Function.Periodic.eq_cuspFunction hh.ne' hF (-I * s)
    have h2 : I * (-I * s) = s := by rw [← mul_assoc]; simp
    rw [hq, h2] at h1
    rw [h1]; simp only [F, h2, if_pos hs]

/-- The maximum principle and Schwarz's lemma in the variable `e^{s/k}`. -/
lemma cusp_bound {G : ℂ → ℂ} {Λ σ B : ℝ} {k : ℕ} (hk : 0 < k) (hσ : σ < Λ)
    (hG : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ G s)
    (hper : ∀ s : ℂ, s.re < Λ → G (s + 2 * π * I * k) = G s) {l : ℂ} (hl : Tendsto G (comap re atBot) (𝓝 l))
    (hB : ∀ s : ℂ, s.re = σ → ‖G s‖ ≤ B) :
    ‖l‖ ≤ B ∧ (∀ s : ℂ, s.re ≤ σ → ‖G s‖ ≤ B) ∧
      ∀ s : ℂ, s.re < σ → ‖G s - l‖ ≤ 2 * B * Real.exp ((s.re - σ) / k) := by
  obtain ⟨g, hg, hg0, hgs⟩ := exists_cusp hk hG hper hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set R := Real.exp (σ / k)
  have hR : 0 < R := Real.exp_pos _
  have hRΛ : R < Real.exp (Λ / k) := Real.exp_lt_exp.2 (by gcongr)
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (Real.exp (Λ / k)) := closedBall_subset_ball hRΛ
  have hsph : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ B := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hR)
    have h1 : (k * log z : ℂ).re = σ := by
      rw [← ofReal_natCast, re_ofReal_mul, log_re, hz, Real.log_exp]; field_simp
    have h2 := hgs (k * log z) (by rw [h1]; exact hσ)
    rw [mul_div_cancel_left₀ _ hkc, exp_log hz0] at h2
    rw [h2]; exact hB _ h1
  have hcl : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ B := fun z hz => by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R) isBounded_ball ?_ ?_ ?_
    · exact (hg.mono (by rw [closure_ball _ hR.ne']; exact hsub)).diffContOnCl
    · rwa [frontier_ball _ hR.ne']
    · rwa [closure_ball _ hR.ne']
  have hns : ∀ s : ℂ, ‖exp (s / k)‖ = Real.exp (s.re / k) := fun s => by rw [norm_exp, div_natCast_re]
  refine ⟨hg0 ▸ hcl 0 (mem_closedBall_self hR.le), fun s hs => ?_, fun s hs => ?_⟩
  · rw [← hgs s (hs.trans_lt hσ)]
    exact hcl _ (by rw [mem_closedBall_zero_iff, hns]; exact Real.exp_le_exp.2 (by gcongr))
  · have hm : exp (s / k) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hns]; exact Real.exp_lt_exp.2 (by gcongr)
    have := osc (hg.mono (ball_subset_closedBall.trans hsub)) (fun z hz => hcl z (ball_subset_closedBall hz)) hm
    rw [hgs s (hs.trans hσ), hg0, sub_zero, hns] at this
    refine this.trans (le_of_eq ?_)
    rw [sub_div, Real.exp_sub]; ring

/-- Schottky's theorem along a chain of `N` disks of radius `ρ`. -/
lemma Schottky.chain (hS : Schottky) (K : ℝ) (N : ℕ) : ∃ S : ℝ, ∀ (g : ℂ → ℂ) (x : ℕ → ℂ) (ρ : ℝ), 0 < ρ →
    (∀ j ≤ N, DifferentiableOn ℂ g (ball (x j) ρ) ∧ ∀ z ∈ ball (x j) ρ, g z ≠ 0 ∧ g z ≠ 1) →
    (∀ j < N, ‖x (j + 1) - x j‖ < ρ / 2) → ‖g (x 0)‖ ≤ K → ∀ j ≤ N, ‖g (x j)‖ ≤ S := by
  induction N with
  | zero => exact ⟨K, fun g x ρ _ _ _ h0 j hj => by rw [Nat.le_zero.1 hj]; exact h0⟩
  | succ N ih =>
    obtain ⟨S, hS1⟩ := ih
    obtain ⟨S', hS2⟩ := hS.disk S
    refine ⟨max S S', fun g x ρ hρ hg hx h0 j hj => ?_⟩
    have h1 := hS1 g x ρ hρ (fun j hj => hg j (by omega)) (fun j hj => hx j (by omega)) h0
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · exact (h1 j (by omega)).trans (le_max_left _ _)
    · obtain rfl : j = N + 1 := by omega
      refine le_max_of_le_right (hS2 g (x N) ρ hρ (hg N (by omega)).1 (hg N (by omega)).2 (h1 N le_rfl) _ ?_)
      rw [mem_ball_iff_norm]; exact hx N (by omega)

/-- Schottky's theorem along a segment whose `ρ`-neighborhood lies in the domain. -/
lemma Schottky.along (hS : Schottky) (K ρ ℓ : ℝ) (hρ : 0 < ρ) : ∃ S : ℝ, ∀ (g : ℂ → ℂ) (a b : ℂ), ‖b - a‖ ≤ ℓ →
    (∀ x ∈ segment ℝ a b, DifferentiableOn ℂ g (ball x ρ) ∧ ∀ z ∈ ball x ρ, g z ≠ 0 ∧ g z ≠ 1) →
    ‖g a‖ ≤ K → ‖g b‖ ≤ S := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ℓ / ρ)
  obtain ⟨S, h⟩ := hS.chain K (N + 1)
  refine ⟨S, fun g a b hab hg ha => ?_⟩
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let x : ℕ → ℂ := fun j => a + ((j : ℝ) / (N + 1) : ℝ) • (b - a)
  have hx : ∀ j ≤ N + 1, x j ∈ segment ℝ a b := fun j hj => by
    rw [segment_eq_image']
    refine ⟨(j : ℝ) / (N + 1), ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_one hN0]; exact_mod_cast hj
  have h1 := h g x ρ hρ (fun j hj => hg _ (hx j hj)) (fun j _ => ?_) (by simpa [x] using ha) (N + 1) le_rfl
  · have : x (N + 1) = b := by
      simp only [x]; push_cast; rw [div_self hN0.ne', one_smul]; ring
    rwa [this] at h1
  · have e : x (j + 1) - x j = ((1 : ℝ) / (N + 1) : ℝ) • (b - a) := by
      simp only [x]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hN0 (by norm_num)]
    have h2 : 2 * ℓ < N * ρ := by rwa [div_lt_iff₀ hρ] at hN
    nlinarith

/-- **[Jas26b, Proposition 15.3]**. `ω i` are the points of the cycle as functions of `μ` in the disk, `w i` their
continuations as functions of `s = log (μ - 1)`, `Re s < log (2ε)`. `center` is Lemma 15.2 (NEW), `lim` is contained
in Lemma 15.1(c) (NEW). -/
theorem prop_15_3 (hS : Schottky) (C₀ ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (n k h : ℕ) (ω w : ℤ → ℂ → ℂ), 0 < k → (n : ℤ) ∣ k * h → (∀ i, w (i + n) = w i) →
      (∀ i, DifferentiableOn ℂ (ω i) (ball 0 1)) →
      (∀ i j, ∀ μ ∈ ball (0 : ℂ) 1, ¬ (n : ℤ) ∣ j - i → ω j μ ≠ ω i μ) →
      (∀ i, ∀ s : ℂ, s.re < Real.log (2 * ε) → DifferentiableAt ℂ (w i) s) →
      (∀ i j, ∀ s : ℂ, s.re < Real.log (2 * ε) → ¬ (n : ℤ) ∣ j - i → w j s ≠ w i s) →
      (∀ i, ∀ s : ℂ, s.re < Real.log (2 * ε) → w i (s + 2 * π * I) = w (i + h) s) →
      (∀ i, w i (Real.log ε + π * I) = ω i (1 - ε)) →
      (∀ i j, ¬ (n : ℤ) ∣ j - i → ‖ω (i + h) 0 - ω i 0‖ ≤ C₀ * ‖ω j 0 - ω i 0‖) →
      (∀ i j, ¬ (n : ℤ) ∣ j - i → ∃ l, Tendsto (fun s => (w (i + h) s - w i s) / (w j s - w i s))
        (comap re atBot) (𝓝 l)) →
      ∀ i j, ∀ s : ℂ, s.re ≤ Real.log ε → ¬ (n : ℤ) ∣ j - i →
        ‖w (i + h) s - w i s‖ ≤ C * ‖w j s - w i s‖ := by
  have hpi := Real.pi_pos
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : Real.log (2 * ε) = Real.log ε + Real.log 2 := by
    rw [Real.log_mul (by norm_num) hε.ne', add_comm]
  obtain ⟨S₁, H₁⟩ := hS.along C₀ ε 1 hε
  obtain ⟨S₂, H₂⟩ := hS.along S₁ (Real.log 2) (2 * π) hl2
  refine ⟨max 1 S₂, by positivity, ?_⟩
  intro n k h ω w hk hkh hper hωd hωne hwd hwne hturn hglue hcenter hlim i j s hs hij
  -- the case `j ≡ i + h` is trivial
  by_cases hjh : (n : ℤ) ∣ j - (i + h)
  · have : w j = w (i + h) := by
      obtain ⟨m, hm⟩ := hjh
      have hmul : ∀ (m : ℤ) (i : ℤ), w (i + m * n) = w i := fun m => by
        induction m using Int.induction_on with
        | zero => simp
        | succ m ih => intro i; rw [← ih i, ← hper (i + m * n)]; ring_nf
        | pred m ih => intro i; rw [← ih i, ← hper (i + (-(m : ℤ) - 1) * n)]; ring_nf
      rw [show j = i + h + m * n by rw [mul_comm]; omega, hmul]
    rw [this]; exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have hjh' : ∀ a : ℤ, ¬ (n : ℤ) ∣ (j + a) - (i + a + h) := fun a hd => hjh (by
    rwa [show j + a - (i + a + h) = j - (i + h) by ring] at hd)
  have hij' : ∀ a : ℤ, ¬ (n : ℤ) ∣ (j + a) - (i + a) := fun a hd => hij (by
    rwa [add_sub_add_right_eq_sub] at hd)
  -- `h ≢ 0`; otherwise the left side is zero
  by_cases hh : (n : ℤ) ∣ h
  · have : w (i + h) = w i := by
      obtain ⟨m, hm⟩ := hh
      have hmul : ∀ (m : ℕ) (i : ℤ), w (i + m * n) = w i := fun m => by
        induction m with
        | zero => simp
        | succ m ih => intro i; rw [← ih i, ← hper (i + m * n)]; push_cast; ring_nf
      have hm0 : 0 ≤ m ∨ n = 0 := by
        by_contra hcon
        push Not at hcon
        have h1 : (0 : ℤ) < n := by have := Nat.pos_of_ne_zero hcon.2; exact_mod_cast this
        have h2 : (0 : ℤ) ≤ h := Int.natCast_nonneg h
        nlinarith
      rcases hm0 with hm0 | hn0
      · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm0
        rw [hm, mul_comm]; exact hmul m' i
      · rw [hn0] at hm; simp only [Nat.cast_zero, zero_mul] at hm; rw [hm, add_zero]
    rw [this, sub_self, norm_zero]; positivity
  have hih : ∀ a : ℤ, ¬ (n : ℤ) ∣ (i + a + h) - (i + a) := fun a hd => hh (by rwa [add_sub_cancel_left] at hd)
  let q : ℤ → ℂ → ℂ := fun a s => (w (i + a + h) s - w (i + a) s) / (w (j + a) s - w (i + a) s)
  have hqd : ∀ a, ∀ s : ℂ, s.re < Real.log (2 * ε) → DifferentiableAt ℂ (q a) s := fun a s hs =>
    ((hwd _ s hs).sub (hwd _ s hs)).div ((hwd _ s hs).sub (hwd _ s hs)) (sub_ne_zero.2 (hwne _ _ s hs (hij' a)))
  have hq01 : ∀ a, ∀ s : ℂ, s.re < Real.log (2 * ε) → q a s ≠ 0 ∧ q a s ≠ 1 := fun a s hs => by
    have h0 := sub_ne_zero.2 (hwne _ _ s hs (hij' a))
    refine ⟨div_ne_zero (sub_ne_zero.2 (hwne _ _ s hs (hih a))) h0, fun h1 => ?_⟩
    rw [div_eq_one_iff_eq h0, sub_left_inj] at h1
    exact hwne _ _ s hs (hjh' a) h1.symm
  have hturns : ∀ (t : ℕ) (a : ℤ) (s : ℂ), s.re < Real.log (2 * ε) → q a (s + 2 * π * I * t) = q (a + t * h) s := by
    intro t
    induction t with
    | zero => intro a s _; simp
    | succ t ih =>
      intro a s hs
      have hs' : (s + 2 * π * I * t).re < Real.log (2 * ε) := by simpa using hs
      rw [show s + 2 * π * I * ((t + 1 : ℕ) : ℂ) = (s + 2 * π * I * t) + 2 * π * I by push_cast; ring]
      have : q a ((s + 2 * π * I * t) + 2 * π * I) = q (a + h) (s + 2 * π * I * t) := by
        simp only [q]; rw [hturn _ _ hs', hturn _ _ hs', hturn _ _ hs']
        rw [show i + (a + h) + h = i + a + h + h by ring, show i + (a + h) = i + a + h by ring,
          show j + (a + h) = j + a + h by ring]
      rw [this, ih _ s hs]; congr 1; push_cast; ring
  -- from the center to `1 - ε`
  have hstart : ∀ a, ‖q a (Real.log ε + π * I)‖ ≤ S₁ := fun a => by
    let Q : ℂ → ℂ := fun μ => (ω (i + a + h) μ - ω (i + a) μ) / (ω (j + a) μ - ω (i + a) μ)
    have hQ : q a (Real.log ε + π * I) = Q (1 - ε) := by simp only [q, Q]; rw [hglue, hglue, hglue]
    rw [hQ]
    have h0 := norm_pos_iff.2 (sub_ne_zero.2 (hωne _ _ 0 (mem_ball_self one_pos) (hij' a)))
    refine H₁ Q 0 (1 - ε) ?_ (fun x hx => ?_) ?_
    · rw [sub_zero, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · have hx' : ‖x‖ ≤ 1 - ε := by
        obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image' ℝ (0 : ℂ) (1 - ε)) ▸ hx
        simp only [zero_add, sub_zero]
        rw [norm_smul, Real.norm_of_nonneg hu0, ← ofReal_one, ← ofReal_sub, norm_real,
          Real.norm_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (by linarith) hu1
      have hsub : ball x ε ⊆ ball (0 : ℂ) 1 := fun z hz => by
        rw [mem_ball_iff_norm] at hz
        have := norm_add_le (z - x) x
        rw [sub_add_cancel] at this
        rw [mem_ball_zero_iff]; linarith
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · have hz' := hsub hz
        have hd := fun i => (hωd i).differentiableAt (isOpen_ball.mem_nhds hz')
        exact (((hd _).sub (hd _)).div ((hd _).sub (hd _))
          (sub_ne_zero.2 (hωne _ _ z hz' (hij' a)))).differentiableWithinAt
      · have hz' := hsub hz
        have h0 := sub_ne_zero.2 (hωne _ _ z hz' (hij' a))
        refine ⟨div_ne_zero (sub_ne_zero.2 (hωne _ _ z hz' (hih a))) h0, fun h1 => ?_⟩
        rw [div_eq_one_iff_eq h0, sub_left_inj] at h1
        exact hωne _ _ z hz' (hjh' a) h1.symm
    · rw [norm_div, div_le_iff₀ h0]; exact hcenter _ _ (hij' a)
  -- around the circle
  have hcirc : ∀ a, ∀ s : ℂ, s.re = Real.log ε → s.im ∈ Icc (-π) π → ‖q a s‖ ≤ S₂ := fun a s hs him => by
    refine H₂ (q a) (Real.log ε + π * I) s ?_ (fun x hx => ?_) (hstart a)
    · have : s - (Real.log ε + π * I) = ((s.im - π : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hs]
      rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [him.1, him.2]
    · have hx' : x.re = Real.log ε := by
        obtain ⟨u, -, rfl⟩ := (segment_eq_image' ℝ (Real.log ε + π * I : ℂ) s) ▸ hx
        simp [hs]
      have hsub : ∀ z ∈ ball x (Real.log 2), z.re < Real.log (2 * ε) := fun z hz => by
        rw [mem_ball_iff_norm] at hz
        have := (re_le_norm (z - x)).trans_lt hz
        rw [sub_re, hx'] at this; linarith
      exact ⟨fun z hz => (hqd a z (hsub z hz)).differentiableWithinAt, fun z hz => hq01 a z (hsub z hz)⟩
  -- the whole line, by turning
  have hline : ∀ a, ∀ s : ℂ, s.re = Real.log ε → ‖q a s‖ ≤ S₂ := fun a s hs => by
    -- `s = s' ± 2πi t` with `s'` in the strip
    set u : ℤ := ⌊(s.im + π) / (2 * π)⌋
    have hu1 := Int.floor_le ((s.im + π) / (2 * π))
    have hu2 := Int.lt_floor_add_one ((s.im + π) / (2 * π))
    rw [le_div_iff₀ (by positivity)] at hu1
    rw [div_lt_iff₀ (by positivity)] at hu2
    set s' : ℂ := s - 2 * π * I * u
    have hre : s'.re = Real.log ε := by simp [s', hs]
    have him : s'.im = s.im - 2 * π * u := by simp [s']
    have him' : s'.im ∈ Icc (-π) π := by rw [him]; constructor <;> linarith
    have hlt : ∀ x : ℂ, x.re = Real.log ε → x.re < Real.log (2 * ε) := fun x hx => by rw [hx, hlog]; linarith
    obtain ⟨t, ht | ht⟩ := u.eq_nat_or_neg
    · have : s = s' + 2 * π * I * t := by simp only [s']; rw [ht]; push_cast; ring
      rw [this, hturns t a s' (hlt _ hre)]; exact hcirc _ _ hre him'
    · have : s' = s + 2 * π * I * t := by simp only [s']; rw [ht]; push_cast; ring
      have h1 := hturns t (a - t * h) s (hlt _ hs)
      rw [sub_add_cancel, ← this] at h1
      rw [← h1]; exact hcirc _ _ hre him'
  obtain ⟨l, hl⟩ := hlim i j hij
  have hq0 : q 0 = fun s => (w (i + h) s - w i s) / (w j s - w i s) := by funext s; simp only [q, add_zero]
  have hb := (cusp_bound (G := q 0) (Λ := Real.log (2 * ε)) (σ := Real.log ε) (B := S₂) hk (by rw [hlog]; linarith)
    (hqd 0) (fun s hs => ?_) (hq0 ▸ hl) (hline 0)).2.1 s hs
  · have h0 := norm_pos_iff.2 (sub_ne_zero.2 (hwne i j s (by rw [hlog]; linarith) hij))
    rw [hq0] at hb
    simp only at hb
    rw [norm_div, div_le_iff₀ h0] at hb
    exact hb.trans (by gcongr; exact le_max_right _ _)
  · rw [hturns k 0 s hs]
    have hmul : ∀ (m : ℤ) (i : ℤ), w (i + m * n) = w i := fun m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => intro i; rw [← ih i, ← hper (i + m * n)]; ring_nf
      | pred m ih => intro i; rw [← ih i, ← hper (i + (-(m : ℤ) - 1) * n)]; ring_nf
    obtain ⟨m, hm⟩ := hkh
    simp only [q, zero_add, add_zero]
    rw [hm, show i + n * m + h = i + h + m * n by ring, show i + (n : ℤ) * m = i + m * n by ring,
      show j + (n : ℤ) * m = j + m * n by ring, hmul, hmul, hmul]


end GeneralMultibrot.ElementarySchottkyConsequences
