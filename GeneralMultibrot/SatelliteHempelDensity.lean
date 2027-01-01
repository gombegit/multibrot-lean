/-
General-degree Stage F reverse conversion: genuine Hempel density
bound from actual cusp uniformization. Degree-neutral proof adapted
from Kurik MLC/GaussC.lean and MLC/HempelA.lean, Apache-2.0, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296.
-/
module
public import GeneralMultibrot.UnboundedPuncturedArea
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPuncturedArea
open GeneralMultibrot.UnboundedPunctureCharts (PlaneUnif planeUnif cuspChart_from_plane)
namespace GeneralMultibrot.SatelliteHempelDensity
set_option maxHeartbeats 3000000
variable {E:Set ℂ} {e:ℂ}
/-- the lower bound of the density near a puncture, with an additive constant -/
theorem additive (hU : PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial) (he : e ∈ E) : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] e, 1 / (lam Eᶜ z * ‖z - e‖) ≤ C + |Real.log ‖z - e‖| := by
  obtain ⟨q, h⟩ := cuspChart_from_plane hU E hE hEn e he
  have hd0 := h.deriv_ne
  set S := dslope q 0 with hS
  have hSd : DifferentiableAt ℂ S 0 := ((Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 h.diff).differentiableAt (ball_mem_nhds _ one_pos)
  have hS0 : S 0 = deriv q 0 := dslope_same _ _
  have hS1 : ∀ t : ℂ, t ≠ 0 → S t * t = q t - e := fun t ht => by
    rw [hS, dslope_of_ne _ ht, slope_def_field, h.zero, sub_zero, div_mul_cancel₀ _ ht]
  have hRd : DifferentiableAt ℂ (fun t => deriv q t / S t) 0 := (h.analyticAt h00).deriv.differentiableAt.fun_div hSd (by rwa [hS0])
  obtain ⟨K, hK⟩ := hRd.isBigO_sub.bound
  have hK' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖deriv q t / S t - 1‖ ≤ (|K| + 1) * ‖t‖ := (hK.filter_mono nhdsWithin_le_nhds).mono fun t ht => by
    rw [hS0, div_self hd0, sub_zero] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (norm_nonneg _))
  have hl0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), -((|K| + 1) * (‖t‖ * Real.log ‖t‖)) < 1 := by
    have : ContinuousAt (fun t : ℂ => -((|K| + 1) * (‖t‖ * Real.log ‖t‖))) 0 := ((Real.continuous_mul_log.comp continuous_norm).const_mul _).neg.continuousAt
    exact (this.eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds
  have hS2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < ‖S t‖ ∧ ‖S t‖ < ‖deriv q 0‖ + 1 :=
    ((hSd.continuousAt.norm.eventually_const_lt (by beta_reduce; rw [hS0]; exact norm_pos_iff.2 hd0)).and (hSd.continuousAt.norm.eventually_lt_const (by beta_reduce; rw [hS0]; linarith))).filter_mono nhdsWithin_le_nhds
  refine ⟨Real.log (‖deriv q 0‖ + 1) + 1, punct_le h ?_⟩
  rw [mem_map]
  filter_upwards [ev_disk, hK', hl0, hS2] with t ht h1 h2 h3
  have h4 := h.lam_mul hE.isClosed ht.1 ht.2
  have htn := norm_pos_iff.2 ht.2
  have hL : 0 < -Real.log ‖t‖ := neg_pos.2 (Real.log_neg htn (mem_ball_zero_iff.1 ht.1))
  have hd := norm_pos_iff.2 (chart_deriv_ne h ht.1 ht.2)
  have hlam := (lam_facts hU hE hEn (h.maps t ht.1 ht.2)).1
  change 1 / (lam Eᶜ (q t) * ‖q t - e‖) ≤ _ + |Real.log ‖q t - e‖|
  rw [← hS1 t ht.2, norm_mul, Real.log_mul h3.1.ne' htn.ne']
  have h5 : 1 / (lam Eᶜ (q t) * (‖S t‖ * ‖t‖)) = ‖deriv q t / S t‖ * -Real.log ‖t‖ := by
    rw [eq_div_iff (by positivity)] at h4
    rw [norm_div, div_eq_iff (by have := h3.1; positivity)]
    have := h3.1.ne'
    field_simp
    linarith
  have h6 : ‖deriv q t / S t‖ ≤ 1 + (|K| + 1) * ‖t‖ := by
    have := norm_add_le (deriv q t / S t - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have h7 : Real.log ‖S t‖ ≤ Real.log (‖deriv q 0‖ + 1) := Real.log_le_log h3.1 h3.2.le
  have h8 := neg_abs_le (Real.log ‖S t‖ + Real.log ‖t‖)
  rw [h5]
  have h9 := mul_le_mul_of_nonneg_right h6 hL.le
  nlinarith


theorem hempel (hU : PlaneUnif) : HempelBound := by
  set E : Set ℂ := {0, 1} with hEd
  have hE : E.Finite := pair_finite
  have hEn : E.Nontrivial := pair_nontrivial
  have hmem : ∀ z : ℂ, z ∉ E ↔ z ≠ 0 ∧ z ≠ 1 := fun z => by simp [hEd]
  -- `T z = 1/(λ(z) |z|)` is to be bounded by `C + |log |z||`
  set T : ℂ → ℝ := fun z => 1 / (lam Eᶜ z * ‖z‖) with hT
  have hsym : ∀ z, z ∉ E → T z = T z⁻¹ := fun z hz => by
    have h1 := lam_inv hE.isClosed hE.isClosed (e₀ := 0) (by simp [hEd]) (by simp [hEd]) (fun z hz => by simp [hEd]) hz
    rw [sub_zero] at h1
    have h2 := norm_pos_iff.2 ((hmem z).1 hz).1
    simp only [hT, h1, norm_inv]; congr 1; field_simp
  obtain ⟨C0, h0⟩ := additive hU hE hEn (show (0 : ℂ) ∈ E by simp [hEd])
  obtain ⟨C1, h1⟩ := additive hU hE hEn (show (1 : ℂ) ∈ E by simp [hEd])
  simp only [sub_zero] at h0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h0 h1
  obtain ⟨r, hr, h0⟩ := h0
  obtain ⟨s, hs, h1⟩ := h1
  set s' := min s (1 / 2) with hs'
  have hs0 : 0 < s' := lt_min hs (by norm_num)
  -- near `1`
  have b1 : ∀ z : ℂ, z ≠ 1 → ‖z - 1‖ < s' → T z ≤ 2 * (|C1| + 1) := fun z hz hzs => by
    have a1 := h1 (y := z) (by rw [dist_eq_norm]; exact hzs.trans_le (min_le_left _ _)) hz
    have a2 : ‖z - 1‖ < 1 / 2 := hzs.trans_le (min_le_right _ _)
    have a3 := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have a4 : 1 / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this; linarith
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at a4; linarith
    have hl := (lam_facts hU hE hEn ((hmem z).2 ⟨hz0, hz⟩)).1
    have a5 : ‖z - 1‖ * |Real.log ‖z - 1‖| ≤ 1 := by
      have := Real.abs_log_mul_self_lt ‖z - 1‖ a3 (by linarith)
      rw [abs_mul, abs_of_pos a3] at this; linarith
    have a6 : 1 / lam Eᶜ z ≤ |C1| + 1 := by
      have e : 1 / lam Eᶜ z = 1 / (lam Eᶜ z * ‖z - 1‖) * ‖z - 1‖ := by field_simp
      rw [e]
      calc _ ≤ (C1 + |Real.log ‖z - 1‖|) * ‖z - 1‖ := by gcongr
        _ = C1 * ‖z - 1‖ + ‖z - 1‖ * |Real.log ‖z - 1‖| := by ring
        _ ≤ |C1| * 1 + 1 := add_le_add (mul_le_mul (le_abs_self _) (by linarith) a3.le (abs_nonneg _)) a5
        _ = _ := by ring
    have e : T z = 1 / lam Eᶜ z * (1 / ‖z‖) := by simp only [hT]; field_simp
    rw [e, mul_comm 2]
    have a7 : 1 / ‖z‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    gcongr
  -- the compact rest
  set r' := min r 1 with hr'
  have hr0 : 0 < r' := lt_min hr one_pos
  set Q : Set ℂ := (closedBall 0 (1 / r') ∩ {z | r' ≤ ‖z‖}) ∩ {z | s' ≤ ‖z - 1‖} with hQd
  have hQ : IsCompact Q := ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).inter_right (isClosed_le continuous_const (by fun_prop))
  have hQE : ∀ z ∈ Q, z ∉ E := fun z hz => (hmem z).2 ⟨fun h => by have := hz.1.2; rw [h, mem_ofPred_eq, norm_zero] at this; linarith, fun h => by
    have := hz.2; rw [h, mem_ofPred_eq, sub_self, norm_zero] at this; linarith⟩
  have hTc : ContinuousOn T Q := fun z hz => by
    have hzE := hQE z hz
    have h2 : (fun y => Real.exp (Real.log (lam Eᶜ y))) =ᶠ[𝓝 z] lam Eᶜ := by
      filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hzE] with y hy
      rw [Real.exp_log (lam_facts hU hE hEn hy).1]
    have h3 : ContinuousAt (lam Eᶜ) z := (lam_facts hU hE hEn hzE).2.2.1.continuousAt.rexp.congr h2
    exact (continuousAt_const.div (h3.mul continuous_norm.continuousAt) (mul_ne_zero (lam_facts hU hE hEn hzE).1.ne' (norm_ne_zero_iff.2 ((hmem z).1 hzE).1))).continuousWithinAt
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hTc
  set C := |C0| + 2 * (|C1| + 1) + |B| with hC
  have hC0 : 0 < C := by have := abs_nonneg C0; have := abs_nonneg C1; have := abs_nonneg B; linarith
  have hsmall : ∀ z, z ∉ E → ‖z‖ < r' → T z ≤ C + |Real.log ‖z‖| := fun z hz hzr => by
    have := h0 (y := z) (by rw [dist_zero_right]; exact hzr.trans_le (min_le_left _ _)) ((hmem z).1 hz).1
    have := le_abs_self C0; have := abs_nonneg C1; have := abs_nonneg B
    simp only [hT]; linarith
  have key : ∀ z, z ∉ E → T z ≤ C + |Real.log ‖z‖| := fun z hz => by
    have hz0 := norm_pos_iff.2 ((hmem z).1 hz).1
    by_cases c1 : ‖z‖ < r'
    · exact hsmall z hz c1
    by_cases c2 : 1 / r' < ‖z‖
    · have h3 := hsmall z⁻¹ ((hmem _).2 ⟨inv_ne_zero ((hmem z).1 hz).1, fun h => ((hmem z).1 hz).2 (inv_eq_one.1 h)⟩) (by
        rw [norm_inv, inv_eq_one_div]; exact (one_div_lt hr0 hz0).1 c2)
      rwa [← hsym z hz, norm_inv, Real.log_inv, abs_neg] at h3
    push Not at c1 c2
    have := abs_nonneg C0; have := abs_nonneg C1; have := abs_nonneg B; have := abs_nonneg (Real.log ‖z‖)
    by_cases c3 : ‖z - 1‖ < s'
    · have := b1 z ((hmem z).1 hz).2 c3; linarith
    · have := (le_abs_self _).trans ((hB z ⟨⟨mem_closedBall_zero_iff.2 c2, c1⟩, not_lt.1 c3⟩).trans (le_abs_self B)); linarith
  refine ⟨C, hC0, fun z hz0 hz1 => ?_⟩
  have hz := (hmem z).2 ⟨hz0, hz1⟩
  have h2 := key z hz
  have hl := (lam_facts hU hE hEn hz).1
  have hn := norm_pos_iff.2 hz0
  have hp : 0 < C + |Real.log ‖z‖| := by have := abs_nonneg (Real.log ‖z‖); linarith
  rw [div_le_iff₀ (by positivity)] at h2 ⊢
  linarith


theorem actual_hempel:HempelBound:=hempel planeUnif

end GeneralMultibrot.SatelliteHempelDensity
