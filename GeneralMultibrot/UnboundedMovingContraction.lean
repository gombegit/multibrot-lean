/- Actual buffered full return contraction from the physical inverse
network and the explicit old multiplier defect. Source Moving §16,
(7.3), not an assumed contraction. -/
module
public import GeneralMultibrot.UnboundedMovingActualConf
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingActualConf
namespace GeneralMultibrot.UnboundedMovingContraction
set_option maxHeartbeats 1500000

theorem actual_buffered_return_contraction {Cξ:ℝ}(hCξ:1≤Cξ):
    ∃ c₆ C₆:ℝ,0<c₆∧0<C₆∧
    ∀(d k nm:ℕ)(c:ℂ)(W:Set ℂ)(α:ℤ→ℂ)(π:ℤ→ℂ→ℂ)(A₀ L a x:ℝ)(ζ:ℂ),
      Conf d k nm c W α π (A₀/k)→1≤A₀→Real.log (10*k)≤L→
      IsPrimitiveRoot ζ k→(∀i,‖(deriv (criticalIter d c)^[nm] (α i))⁻¹-ζ‖≤Cξ/k^2)→
      Conf.Near d k nm c π (A₀/k)→A₀≤a→A₀*L≤c₆*k→
      C₆*(A₀*L)≤a→2*C₆*(A₀^2*L)≤a*x→
      (∀i,x/k≤1-(‖deriv (criticalIter d c)^[nm] (α i)‖^k)⁻¹)→
      ∀i,∃ I,InvLift d c (π i) (π i) (k*nm) (1-a/k) I∧
      ∀u∈ball (0:ℂ) (1-a/k),‖I u‖≤(1-x/(2*k))*‖u‖:=by
  obtain ⟨c₆, C₆, hc₆, -, hC₆, h66⟩ := UnboundedMovingDiskCalc.lemma_6_6 hCξ
  refine ⟨c₆, C₆, hc₆, hC₆, fun d k nm c W α π A₀ L a x ζ cf hA hL hζ hZ hnear haA h1 h2 h3 hx i => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by have :=cf.two_le;omega : 0<k)
  have ha0 : 0 < a := by linarith
  obtain ⟨I, hI, hIn⟩ := hnear i
  obtain ⟨J, D, hJ, hJk⟩ := cf.data hA rfl hL hζ hZ i hI hIn
  have hsub : ball (0 : ℂ) (1 - a / k) ⊆ ball 0 (1 - A₀ / k) := ball_subset_ball (by
    have : A₀ / k ≤ a / k := by gcongr
    linarith)
  refine ⟨I, hI.mono (by have : A₀ / k ≤ a / k := by gcongr
                         linarith), fun u hu => ?_⟩
  have hd := cf.inv_deriv (hJ 1 (by have :=cf.two_le; omega)) rfl
  rw [one_mul] at hd
  have hu1 : a / k < 1 - ‖u‖ := by have := mem_ball_zero_iff.1 hu; linarith
  have hu0 : 0 < 1 - ‖u‖ := lt_trans (by positivity) hu1
  have hn0 := norm_nonneg u
  have h4 := (h66 k A₀ L _ J D (by rw [div_mul_eq_mul_div, div_le_iff₀ hk0]; exact h1) u (by
    refine le_trans ?_ hu1.le
    rw [div_mul_eq_mul_div, ← mul_div_assoc]; gcongr)).2
  rw [hJk u (hsub hu), hd] at h4
  have hL0 : 0 < L := by linarith [D.one_le_L]
  have h5 : C₆ * ((A₀ / k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖)) ≤ x / (2 * k) * ‖u‖ := by
    have h6 : (A₀ / k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖) ≤ (A₀ / k) ^ 2 * L * ‖u‖ / (a / k) := by
      gcongr ?_ / ?_
      · have : ‖u‖ ^ 2 ≤ ‖u‖ := by nlinarith
        gcongr
    calc _ ≤ C₆ * ((A₀ / k) ^ 2 * L * ‖u‖ / (a / k)) := by gcongr
      _ = 2 * C₆ * (A₀ ^ 2 * L) / a / (2 * k) * ‖u‖ := by field_simp
      _ ≤ _ := by gcongr; rw [div_le_iff₀ ha0]; linarith
  have h7 : ‖(deriv (criticalIter d c)^[nm] (α i))⁻¹ ^ k * u‖ ≤ (1 - x / k) * ‖u‖ := by
    rw [norm_mul, norm_pow, norm_inv, inv_pow]; gcongr; linarith [hx i]
  have h8 : ‖I u‖ ≤ ‖I u - (deriv (criticalIter d c)^[nm] (α i))⁻¹ ^ k * u‖ + ‖(deriv (criticalIter d c)^[nm] (α i))⁻¹ ^ k * u‖ := by
    simpa using norm_add_le (I u - (deriv (criticalIter d c)^[nm] (α i))⁻¹ ^ k * u) ((deriv (criticalIter d c)^[nm] (α i))⁻¹ ^ k * u)
  have h9 : (1 - x / (2 * k)) * ‖u‖ = (1 - x / k) * ‖u‖ + x / (2 * k) * ‖u‖ := by field_simp; ring
  rw [h9]; linarith

end GeneralMultibrot.UnboundedMovingContraction
