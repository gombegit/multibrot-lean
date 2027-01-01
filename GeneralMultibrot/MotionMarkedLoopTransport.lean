/- Degree-free source by Kaarel Kurik (mandelbrot-mlc); Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Collars Section 17.4.
True homeomorphic motion and universal covering, no assumed QC comparison. -/
module
public import GeneralMultibrot.MotionDiskChainLift
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.KoebeQuarter

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.Slod GeneralMultibrot.MotionDiskChainLift
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
namespace GeneralMultibrot.MotionMarkedLoopTransport
set_option maxHeartbeats 1800000
lemma two_pi_I_ne' : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma transport (hS : Schottky) {μ₁ η R : ℝ} (hμ₁ : μ₁ < 1) (hη : 0 < η) (hR : 0 < R) : ∃ N : ℕ, ∀ (W : ℤ → ℂ → ℂ) (M : Motion)
    (ϖ : ℂ → ℂ), (∀ s ∈ ball (0 : ℂ) 1, ∀ i, M.H s (W i 0) = W i s) → Univ (range fun i => W i 0)ᶜ ϖ →
      ∀ μ ∈ Icc 0 μ₁, ∀ (p : ℂ) (i : ℤ) (d : ℝ), 0 < d → ‖p - W i μ‖ ≤ R * d →
        (∀ j, η * d ≤ |‖W j μ - W i μ‖ - ‖p - W i μ‖|) → ∀ u : ℂ, ‖u‖ < 1 → M.H μ (ϖ u) = p →
          ∃ v, ‖v‖ < 1 ∧ v ≠ u ∧ ϖ v = ϖ u ∧ dd v u ≤ N := by
  have hpi := Real.pi_pos
  obtain ⟨ε, hε, Hε⟩ := schottky_small hS (μ₁ := μ₁) (ε' := 1 / 8) hμ₁ (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 8 (2 * π * R / (η * ε)))
  have hN8 : (8 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hN1 : 2 * π * R < N * (η * ε) := by
    have := (le_max_right 8 _).trans_lt hN; rwa [div_lt_iff₀ (by positivity)] at this
  refine ⟨N, fun W M ϖ hM B μ hμ p i d hd hp hj u hu hpu => ?_⟩
  have hball : ∀ ν ∈ Icc (0 : ℝ) μ₁, ((ν : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun ν hν => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hν.1]; linarith [hν.2]
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hr : η * d ≤ ‖p - W i μ‖ := by simpa using hj i
  have hr0 : 0 < ‖p - W i μ‖ := by linarith [mul_pos hη hd]
  -- the circle
  set ζ : ℂ := exp (2 * π * I / N)
  have hζn : ‖ζ‖ = 1 := by
    simp only [ζ]; rw [show (2 * π * I / N : ℂ) = ((2 * π / N : ℝ) : ℂ) * I by push_cast; ring]; exact norm_exp_ofReal_mul_I _
  have hζN : ζ ^ N = 1 := by simp only [ζ]; rw [← exp_nat_mul, mul_div_cancel₀ _ hNc, exp_two_pi_mul_I]
  have hζ1 : ‖ζ - 1‖ ≤ 2 * π / N := by
    simp only [ζ]; rw [show (2 * π * I / N : ℂ) = I * ((2 * π / N : ℝ) : ℂ) by push_cast; ring]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hζlog : log ζ = 2 * π * I / N := by
    have e : (2 * π * I / N : ℂ) = ((2 * π / N : ℝ) : ℂ) * I := by push_cast; ring
    have h1 : 2 * π / N ≤ π := by rw [div_le_iff₀ hN0]; nlinarith
    have h2 : 0 < 2 * π / N := by positivity
    simp only [ζ]
    refine log_exp ?_ ?_ <;> rw [e] <;> simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] <;> linarith
  have hζne : ζ ≠ 1 := fun h => by
    rw [h, log_one, eq_comm, div_eq_zero_iff] at hζlog
    exact hζlog.elim two_pi_I_ne' hNc
  set z : ℕ → ℂ := fun l => W i μ + (p - W i μ) * ζ ^ l
  have hzn : ∀ l, ‖z l - W i μ‖ = ‖p - W i μ‖ := fun l => by
    simp only [z]; rw [add_sub_cancel_left, norm_mul, norm_pow, hζn, one_pow, mul_one]
  have hzs : ∀ l, z (l + 1) - z l = (p - W i μ) * ζ ^ l * (ζ - 1) := fun l => by simp only [z]; rw [pow_succ]; ring
  have hzW : ∀ l j, η * d ≤ ‖W j μ - z l‖ := fun l j => by
    refine (hj j).trans ?_
    have := abs_norm_sub_norm_le (W j μ - W i μ) (z l - W i μ)
    rwa [hzn, sub_sub_sub_cancel_right] at this
  -- the moving points
  set Y : ℕ → ℂ → ℂ := fun l ν => M.H ν ((M.H μ).symm (z l))
  have hYd : ∀ l, DifferentiableOn ℂ (Y l) (ball 0 1) := fun l => M.hol _
  have hYμ : ∀ l, Y l μ = z l := fun l => (M.H μ).apply_symm_apply _
  have hWd : ∀ j, DifferentiableOn ℂ (W j) (ball 0 1) := fun j => (M.hol (W j 0)).congr fun s hs => (hM s hs j).symm
  have hYW : ∀ l j, ∀ s ∈ ball (0 : ℂ) 1, W j s - Y l s ≠ 0 := fun l j s hs h => by
    rw [sub_eq_zero, ← hM s hs j] at h
    have h1 : W j 0 = (M.H μ).symm (z l) := (M.H s).injective h
    have h2 : W j μ = z l := by rw [← hM μ (hball μ hμ) j, h1, (M.H μ).apply_symm_apply]
    have := hzW l j; rw [h2, sub_self, norm_zero] at this; linarith [mul_pos hη hd]
  have hstep : ∀ l j, ∀ ν ∈ Icc 0 μ₁, 8 * ‖Y (l + 1) ν - Y l ν‖ ≤ ‖W j ν - Y l ν‖ := by
    intro l j ν hν
    have h1 := Hε (fun s => (Y (l + 1) s - Y l s) / (W j s - Y l s)) (((hYd _).sub (hYd _)).div ((hWd j).sub (hYd l)) (hYW l j))
      (fun s hs => ⟨div_ne_zero (fun h => ?_) (hYW l j s hs), fun h => ?_⟩) μ hμ ?_ ν hν
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hYW l j _ (hball ν hν)))] at h1; linarith
    · have h2 : z (l + 1) = z l := (M.H μ).symm.injective ((M.H s).injective (sub_eq_zero.1 h))
      have h3 := hzs l
      rw [h2, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at h3
      rcases h3 with (h3 | h3) | h3
      · rw [h3, norm_zero] at hr0; exact lt_irrefl _ hr0
      · exact pow_ne_zero l (exp_ne_zero _) h3
      · exact hζne (sub_eq_zero.1 h3)
    · rw [div_eq_one_iff_eq (hYW l j s hs), sub_left_inj] at h
      exact hYW (l + 1) j s hs (sub_eq_zero.2 h.symm)
    · rw [hYμ, hYμ, hzs, norm_div, norm_mul, norm_mul, norm_pow, hζn, one_pow, mul_one,
        div_le_iff₀ (by linarith [hzW l j, mul_pos hη hd])]
      calc _ ≤ R * d * (2 * π / N) := by gcongr
        _ = 2 * π * R / N * d := by ring
        _ ≤ η * ε * d := by gcongr; rw [div_le_iff₀ hN0]; linarith
        _ = ε * (η * d) := by ring
        _ ≤ _ := by gcongr; exact hzW l j
  -- the winding number about `W i`
  have hYi : ∀ l, ∀ ν ∈ Icc (0 : ℝ) μ₁, Y l ν - W i ν ≠ 0 := fun l ν hν h => hYW l i _ (hball ν hν) (by rw [← neg_sub, h, neg_zero])
  have hslit : ∀ l, ∀ ν ∈ Icc (0 : ℝ) μ₁, (Y (l + 1) ν - W i ν) / (Y l ν - W i ν) ∈ slitPlane := fun l ν hν => by
    have h1 := hYi l ν hν
    have e : (Y (l + 1) ν - W i ν) / (Y l ν - W i ν) = 1 + (Y (l + 1) ν - Y l ν) / (Y l ν - W i ν) := by field_simp; ring
    rw [e]
    refine mem_slitPlane_of_norm_lt_one ?_
    have h2 := hstep l i ν hν
    rw [norm_sub_rev (W i _)] at h2
    have h3 := norm_pos_iff.2 h1
    rw [norm_div, div_lt_one h3]; linarith
  have hYc : ∀ l, ContinuousOn (fun ν : ℝ => Y l ν) (Icc 0 μ₁) := fun l =>
    (hYd l).continuousOn.comp continuous_ofReal.continuousOn hball
  have hWc : ContinuousOn (fun ν : ℝ => W i ν) (Icc 0 μ₁) := (hWd i).continuousOn.comp continuous_ofReal.continuousOn hball
  set T : ℝ → ℂ := fun ν => ∑ l ∈ Finset.range N, log ((Y (l + 1) ν - W i ν) / (Y l ν - W i ν))
  have hTc : ContinuousOn T (Icc 0 μ₁) := continuousOn_finsetSum _ fun l _ =>
    ContinuousOn.clog (((hYc _).sub hWc).div ((hYc _).sub hWc) (hYi l)) (hslit l)
  have hYN : ∀ s, Y N s = Y 0 s := fun s => by
    have : z N = z 0 := by simp only [z]; rw [hζN, pow_zero]
    simp only [Y]; rw [this]
  have hTe : ∀ ν ∈ Icc 0 μ₁, exp (T ν) = 1 := fun ν hν => by
    have h1 : ∀ m : ℕ, exp (∑ l ∈ Finset.range m, log ((Y (l + 1) ν - W i ν) / (Y l ν - W i ν))) = (Y m ν - W i ν) / (Y 0 ν - W i ν) := by
      intro m
      induction m with
      | zero => simp [div_self (hYi 0 ν hν)]
      | succ m ih =>
        rw [Finset.sum_range_succ, exp_add, ih, exp_log (slitPlane_ne_zero (hslit m ν hν))]
        have := hYi m ν hν; field_simp
    simp only [T]; rw [h1, hYN, div_self (hYi 0 ν hν)]
  have hTμ : T μ = 2 * π * I := by
    have h1 : ∀ l, log ((Y (l + 1) μ - W i μ) / (Y l μ - W i μ)) = 2 * π * I / N := fun l => by
      rw [← hζlog, hYμ, hYμ]; congr 1
      simp only [z]
      have h2 : p - W i μ ≠ 0 := norm_pos_iff.1 hr0
      have h3 : ζ ^ l ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
      rw [add_sub_cancel_left, add_sub_cancel_left, pow_succ]; field_simp
    simp only [T]; rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have h0I : (0 : ℝ) ∈ Icc 0 μ₁ := ⟨le_rfl, hμ.1.trans hμ.2⟩
  have hT0 : T 0 = 2 * π * I := by
    rw [← hTμ]
    have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) := NormedSpace.discreteTopology_zmultiples _
    refine isPreconnected_Icc.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ)) ⟨hd⟩ hTc
      (fun ν hν => ?_) h0I hμ
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hTe ν hν)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn]; simp⟩
  -- the lift at the center
  have hw₀ : W i 0 ∉ (range fun i => W i 0)ᶜ := fun h => h ⟨i, rfl⟩
  obtain ⟨l, -, hl1, hl2⟩ := GeneralMultibrot.KoebeQuarter.exists_log (q := fun v => ϖ v - W i 0) (B.diff.sub_const _) fun v hv h =>
    hw₀ (sub_eq_zero.1 h ▸ B.maps hv)
  have hY0 : ∀ l, Y l 0 = (M.H μ).symm (z l) := fun l => M.start _
  obtain ⟨v, h1, h2, h3, h4⟩ := chain_lift B hw₀ (fun v hv => (hl1 v hv).continuousAt.continuousWithinAt) hl2 (z := fun l => Y l 0) hu
    (by rw [hY0]; simp only [z]; rw [pow_zero, mul_one, add_sub_cancel, ← hpu, (M.H μ).symm_apply_apply]) N (fun m _ w hw => by
      rw [notMem_compl_iff] at hw
      obtain ⟨j, rfl⟩ := hw
      have := hstep m j 0 h0I
      rwa [ofReal_zero] at this)
  refine ⟨v, h1, fun hvu => ?_, ?_, h3⟩
  · have h5 : T 0 = l v - l u := by rw [h4]; simp only [T, ofReal_zero]
    rw [hvu, sub_self, hT0] at h5
    exact two_pi_I_ne' h5
  · rw [h2, hYN, hY0]; simp only [z]; rw [pow_zero, mul_one, add_sub_cancel, ← hpu, (M.H μ).symm_apply_apply]

end GeneralMultibrot.MotionMarkedLoopTransport
