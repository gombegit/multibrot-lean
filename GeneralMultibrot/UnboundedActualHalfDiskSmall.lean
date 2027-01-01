/- Absolute Schottky half-disk compression, adapted from pinned
Kurik Transport §4, proved using the checked Schottky theorem. -/
module
public import GeneralMultibrot.UnboundedDelaySchottky
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualHalfDiskSmall
set_option maxHeartbeats 1800000
theorem half_disk_small  : ∃ E : ℝ, 3 ≤ E ∧ ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) →
    (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1) → ∀ x : ℝ, 0 < x → x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E →
    ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x := by
  obtain ⟨Λ, hΛ, hst⟩ := UnboundedDelaySchottky.step GeneralMultibrot.ElementarySchottkyConsequences.schottky
  refine ⟨2 * Λ ^ 2 + 3, by nlinarith, fun q hq h01 x hx0 hx hq0 => ?_⟩
  have hU : ∀ s ∈ ball (0 : ℂ) (1 / 2), UnboundedDelaySchottky.U (q 0) ≤ Λ ^ 2 * UnboundedDelaySchottky.U (q s) := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    have hs2 : ‖s / 2‖ < 1 / 4 := by rw [norm_div, RCLike.norm_ofNat]; linarith
    have hb1 : ball (s / 2) (1 / 2) ⊆ ball (0 : ℂ) 1 := fun z hz => by
      rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - s / 2) + s / 2‖ := by ring_nf
        _ ≤ ‖z - s / 2‖ + ‖s / 2‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hb2 : ball s (1 / 2) ⊆ ball (0 : ℂ) 1 := fun z hz => by
      rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
        _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
        _ < 1 := by linarith
    have e1 := hst q (s / 2) (1 / 2) (by norm_num) (hq.mono hb1) (fun z hz => h01 z (hb1 hz)) 0 (by
      rw [mem_ball_iff_norm, zero_sub, norm_neg]; linarith)
    have e2 := hst q s (1 / 2) (by norm_num) (hq.mono hb2) (fun z hz => h01 z (hb2 hz)) (s / 2) (by
      rw [mem_ball_iff_norm, show s / 2 - s = -(s / 2) by ring, norm_neg]; linarith)
    calc UnboundedDelaySchottky.U (q 0) ≤ Λ * UnboundedDelaySchottky.U (q (s / 2)) := e1
      _ ≤ Λ * (Λ * UnboundedDelaySchottky.U (q s)) := by gcongr
      _ = Λ ^ 2 * UnboundedDelaySchottky.U (q s) := by ring
  have hlx : 1 ≤ Real.log (1 / x) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hx0]
    have := Real.exp_one_lt_d9; nlinarith
  -- at `0`: `log |q 0| ≤ -E log (1/x)`
  have hq00 : 0 < ‖q 0‖ := norm_pos_iff.2 (h01 0 (mem_ball_self one_pos)).1
  have hlog0 : Real.log ‖q 0‖ ≤ -((2 * Λ ^ 2 + 3) * Real.log (1 / x)) := by
    have := Real.log_le_log hq00 hq0
    rw [Real.log_rpow hx0, one_div, Real.log_inv] at *; linarith
  -- everywhere on the half disk `|log |q s|| > log (1/x)`
  have hbig : ∀ s ∈ ball (0 : ℂ) (1 / 2), Real.log (1 / x) < |Real.log ‖q s‖| := fun s hs => by
    have h1 := hU s hs
    unfold UnboundedDelaySchottky.U at h1
    rw [abs_of_nonpos (by nlinarith)] at h1
    by_contra hc; push Not at hc
    nlinarith
  -- the sign is constant, by connectedness
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hcont : ContinuousOn (fun s => Real.log ‖q s‖) (ball 0 (1 / 2)) :=
    ((hq.continuousOn.mono hsub).norm).log fun s hs => (norm_pos_iff.2 (h01 s (hsub hs)).1).ne'
  have hneg : ∀ s ∈ ball (0 : ℂ) (1 / 2), Real.log ‖q s‖ < 0 := by
    by_contra hc; push Not at hc
    obtain ⟨s, hs, hs0⟩ := hc
    have hconn : IsPreconnected (ball (0 : ℂ) (1 / 2)) := (convex_ball _ _).isPreconnected
    obtain ⟨t, ht, ht0⟩ := hconn.intermediate_value₂ (mem_ball_self (by norm_num)) hs hcont continuousOn_const
      (show Real.log ‖q 0‖ ≤ 0 by nlinarith) hs0
    have := hbig t ht
    rw [ht0, abs_zero] at this; linarith
  intro s hs
  have h1 := hbig s hs
  rw [abs_of_neg (hneg s hs)] at h1
  have hqs : 0 < ‖q s‖ := norm_pos_iff.2 (h01 s (hsub hs)).1
  rw [one_div, Real.log_inv] at h1
  have : Real.log ‖q s‖ < Real.log x := by linarith
  exact (Real.log_lt_log_iff hqs hx0).1 this


end GeneralMultibrot.UnboundedActualHalfDiskSmall
