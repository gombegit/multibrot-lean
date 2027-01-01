/- Adapted from Kaarel Kurik, mandelbrot-mlc, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
Actual degree-d old multiplier speed and uniform continuation. The
polynomial derivative expression cancels the two possible denominators
at a multiple periodic point. No branch continuation is assumed. -/
module
public import GeneralMultibrot.UnboundedParameterChart
public import GeneralMultibrot.UnboundedCuspTransport
public import GeneralMultibrot.UnboundedKoebeGrowth
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedAreaMultiplierSpeed
set_option maxHeartbeats 2900000

lemma ahlfors_local {v h : ℂ → ℂ} {a μ₀ : ℂ} {r : ℝ} (hr : 0 < r) (hμ : μ₀ ∈ ball a r)
    (hv : AnalyticAt ℂ v μ₀) (hh : AnalyticAt ℂ h μ₀) (hv1 : ‖v μ₀‖ < 1) (h0 : h μ₀ ≠ 0)
    (hmax : ∀ᶠ μ in 𝓝 μ₀, ‖h μ‖ * (r ^ 2 - ‖μ - a‖ ^ 2) / (1 - ‖v μ‖ ^ 2) ≤
      ‖h μ₀‖ * (r ^ 2 - ‖μ₀ - a‖ ^ 2) / (1 - ‖v μ₀‖ ^ 2)) :
    ‖deriv v μ₀‖ * (r ^ 2 - ‖μ₀ - a‖ ^ 2) ≤ r * (1 - ‖v μ₀‖ ^ 2) := by
  set c := starRingEnd ℂ
  set w₀ := μ₀ - a
  set v₀ := v μ₀
  have hw₀ : ‖w₀‖ < r := by rwa [mem_ball_iff_norm] at hμ
  have hR : 0 < r ^ 2 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
  have hS : 0 < 1 - ‖v₀‖ ^ 2 := by nlinarith [norm_nonneg v₀]
  have id1 : ∀ w : ℂ, (r ^ 2 - ‖w₀‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2) =
      ‖(r : ℂ) ^ 2 - c w₀ * w‖ ^ 2 - r ^ 2 * ‖w - w₀‖ ^ 2 := fun w => by
    simp only [Complex.sq_norm, normSq_apply]
    simp [c, sq]; ring
  have id2 : ∀ w : ℂ, (1 - ‖v₀‖ ^ 2) * (1 - ‖w‖ ^ 2) = ‖1 - c v₀ * w‖ ^ 2 - ‖w - v₀‖ ^ 2 := fun w => by
    simp only [Complex.sq_norm, normSq_apply]
    simp [c]; ring
  have n1 : ‖(r : ℂ) ^ 2 - c w₀ * w₀‖ = r ^ 2 - ‖w₀‖ ^ 2 := by
    have := id1 w₀
    rw [sub_self, norm_zero] at this
    have h2 : ‖(r : ℂ) ^ 2 - c w₀ * w₀‖ ^ 2 = (r ^ 2 - ‖w₀‖ ^ 2) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hR.le).1 h2
  have n2 : ‖1 - c v₀ * v₀‖ = 1 - ‖v₀‖ ^ 2 := by
    have := id2 v₀
    rw [sub_self, norm_zero] at this
    have h2 : ‖1 - c v₀ * v₀‖ ^ 2 = (1 - ‖v₀‖ ^ 2) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hS.le).1 h2
  have hQ0 : 1 - c v₀ * v₀ ≠ 0 := norm_pos_iff.1 (by rw [n2]; exact hS)
  set H : ℂ → ℂ := fun μ => h μ * ((r : ℂ) ^ 2 - c w₀ * (μ - a)) ^ 2 / (1 - c v₀ * v μ) ^ 2
  have hHa : AnalyticAt ℂ H μ₀ := by
    refine (hh.mul ?_).div ?_ (pow_ne_zero 2 hQ0)
    · exact (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).pow 2
    · exact (analyticAt_const.sub (analyticAt_const.mul hv)).pow 2
  -- the maximum principle for `H`
  have hfreq : ∃ᶠ μ in 𝓝[≠] μ₀, ‖H μ₀‖ ≤ ‖H μ‖ := by
    intro hcon
    have h1 : IsLocalMax (norm ∘ H) μ₀ := by
      have h2 := eventually_nhdsWithin_iff.1 hcon
      filter_upwards [h2] with μ h3
      by_cases h4 : μ = μ₀
      · rw [h4]
      · exact (not_le.1 (h3 h4)).le
    have h2 := Complex.eventually_eq_of_isLocalMax_norm
      (hHa.eventually_analyticAt.mono fun _ h => h.differentiableAt) h1
    obtain ⟨μ, h3, h4⟩ := (hcon.and (h2.filter_mono nhdsWithin_le_nhds)).exists
    exact h3 (show ‖H μ₀‖ ≤ ‖H μ‖ by rw [h4])
  have hvc := hv.continuousAt
  have hball : ∀ᶠ μ in 𝓝 μ₀, μ ∈ ball a r := isOpen_ball.mem_nhds hμ
  have hv1' : ∀ᶠ μ in 𝓝 μ₀, ‖v μ‖ < 1 := hvc.norm.eventually (gt_mem_nhds hv1)
  have hh' : ∀ᶠ μ in 𝓝 μ₀, h μ ≠ 0 := hh.continuousAt.eventually_ne h0
  have hslope : ∃ᶠ μ in 𝓝[≠] μ₀, ‖(r : ℂ) ^ 2 - c w₀ * (μ - a)‖ * ‖slope v μ₀ μ‖ ≤ r * ‖1 - c v₀ * v μ‖ := by
    have hall := (hmax.and (hball.and (hv1'.and hh'))).filter_mono (nhdsWithin_le_nhds (s := {μ₀}ᶜ))
    refine (hfreq.and_eventually (hall.and self_mem_nhdsWithin)).mono ?_
    rintro μ ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩
    have hne : 0 < ‖μ - μ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h6)
    set w := μ - a
    have hw : ‖w‖ < r := by rwa [mem_ball_iff_norm] at h3
    have hrw : 0 < r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hsv : 0 < 1 - ‖v μ‖ ^ 2 := by nlinarith [norm_nonneg (v μ)]
    have hh1 : 0 < ‖h μ‖ := norm_pos_iff.2 h5
    have i1 := id1 w
    have i2 := id2 (v μ)
    have hQ : 0 < ‖1 - c v₀ * v μ‖ ^ 2 := by
      nlinarith [mul_pos hS hsv, sq_nonneg ‖v μ - v₀‖]
    have e1 : ‖H μ‖ = ‖h μ‖ * ‖(r : ℂ) ^ 2 - c w₀ * w‖ ^ 2 / ‖1 - c v₀ * v μ‖ ^ 2 := by
      simp only [H, norm_div, norm_mul, norm_pow]; rfl
    have e2 : ‖H μ₀‖ = ‖h μ₀‖ * (r ^ 2 - ‖w₀‖ ^ 2) ^ 2 / (1 - ‖v₀‖ ^ 2) ^ 2 := by
      have : ‖H μ₀‖ = ‖h μ₀‖ * ‖(r : ℂ) ^ 2 - c w₀ * w₀‖ ^ 2 / ‖1 - c v₀ * v₀‖ ^ 2 := by
        simp only [H, norm_div, norm_mul, norm_pow]; rfl
      rw [this, n1, n2]
    rw [e1, e2] at h1
    set P := ‖(r : ℂ) ^ 2 - c w₀ * w‖
    set Q := ‖1 - c v₀ * v μ‖
    set R := r ^ 2 - ‖w₀‖ ^ 2
    set S := 1 - ‖v₀‖ ^ 2
    -- combine
    have h7 : ‖h μ‖ * (r ^ 2 - ‖w‖ ^ 2) / (1 - ‖v μ‖ ^ 2) * R / S ≤ ‖h μ‖ * P ^ 2 / Q ^ 2 := by
      refine le_trans ?_ h1
      calc _ ≤ ‖h μ₀‖ * R / S * R / S := by gcongr
        _ = _ := by field_simp
    have h8 : (R * (r ^ 2 - ‖w‖ ^ 2)) * Q ^ 2 ≤ P ^ 2 * (S * (1 - ‖v μ‖ ^ 2)) := by
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hQ] at h7
      refine le_of_mul_le_mul_left ?_ hh1
      calc _ = ‖h μ‖ * (r ^ 2 - ‖w‖ ^ 2) * R * Q ^ 2 := by ring
        _ ≤ _ := h7
        _ = _ := by ring
    rw [i1, i2] at h8
    have h9 : (P * ‖v μ - v₀‖) ^ 2 ≤ (r * ‖w - w₀‖ * Q) ^ 2 := by nlinarith
    have h10 := (sq_le_sq₀ (by positivity) (by positivity)).1 h9
    have e3 : w - w₀ = μ - μ₀ := by simp only [w, w₀]; ring
    rw [e3] at h10
    rw [slope_def_module, norm_smul, norm_inv]
    refine le_of_mul_le_mul_right ?_ hne
    calc _ = P * ‖v μ - v₀‖ := by field_simp; rfl
      _ ≤ _ := h10
      _ = _ := by ring
  have t1 : Tendsto (fun μ => ‖(r : ℂ) ^ 2 - c w₀ * (μ - a)‖ * ‖slope v μ₀ μ‖) (𝓝[≠] μ₀)
      (𝓝 (‖(r : ℂ) ^ 2 - c w₀ * (μ₀ - a)‖ * ‖deriv v μ₀‖)) := by
    refine Tendsto.mul ?_ (hasDerivAt_iff_tendsto_slope.1 hv.differentiableAt.hasDerivAt).norm
    exact ((by fun_prop : Continuous fun μ : ℂ => ‖(r : ℂ) ^ 2 - c w₀ * (μ - a)‖).tendsto μ₀).mono_left
      nhdsWithin_le_nhds
  have t2 : Tendsto (fun μ => r * ‖1 - c v₀ * v μ‖) (𝓝[≠] μ₀) (𝓝 (r * ‖1 - c v₀ * v₀‖)) :=
    ((continuousAt_const.sub (continuousAt_const.mul hvc)).norm.const_mul r).tendsto.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto_of_frequently t1 t2 hslope
  have e : μ₀ - a = w₀ := rfl
  rw [e, n1, n2] at this
  linarith


variable [Deg:CuspDegree]
def f(c:ℂ)(z:ℂ):ℂ:=criticalIter Deg.d c z

def J (n : ℕ) (p : ℂ × ℂ) : ℂ := (f p.1)^[n] p.2

/-- The multiplier of `(f c)^[n]` at `z`. -/
noncomputable def m (n : ℕ) (c z : ℂ) : ℂ := deriv (f c)^[n] z

lemma contDiff_J (n : ℕ) : ContDiff ℂ ⊤ (J n) := by
  unfold J
  induction n with
  | zero => simpa using contDiff_snd
  | succ n ih => simp_rw [Function.iterate_succ_apply', f,criticalIter]; exact (ih.pow Deg.d).add contDiff_fst

lemma differentiable_J (n : ℕ) : Differentiable ℂ (J n) := (contDiff_J n).differentiable (by simp)

lemma hasDerivAt_iter (n : ℕ) (c z : ℂ) : HasDerivAt (f c)^[n] (fderiv ℂ (J n) (c, z) (0, 1)) z := by
  have h1 : HasDerivAt (fun w : ℂ => (c, w)) ((0 : ℂ), (1 : ℂ)) z := (hasDerivAt_const z c).prodMk (hasDerivAt_id z)
  exact ((differentiable_J n (c, z)).hasFDerivAt).comp_hasDerivAt z h1

lemma m_eq (n : ℕ) (c z : ℂ) : m n c z = fderiv ℂ (J n) (c, z) (0, 1) := (hasDerivAt_iter n c z).deriv

lemma contDiff_m (n : ℕ) : ContDiff ℂ ⊤ fun p : ℂ × ℂ => m n p.1 p.2 := by
  simp_rw [m_eq]
  exact ((contDiff_J n).fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

/-- `(u - 1)² du/dc` on a branch of periodic points, as a polynomial in the parameter and the point:
`(u-1) [(u-1) G_{zc} - G_{zz} G_c]` with `G = f_c^n(z) - z`. -/
noncomputable def g (n : ℕ) (p : ℂ × ℂ) : ℂ := (m n p.1 p.2 - 1) *
  ((m n p.1 p.2 - 1) * fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) p (1, 0) -
    fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) p (0, 1) * fderiv ℂ (J n) p (1, 0))

lemma continuous_g (n : ℕ) : Continuous (g n) := by
  have h1 := (contDiff_m n).continuous
  have h2 : Continuous fun p => fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) p :=
    (contDiff_m n).continuous_fderiv (by simp)
  have h3 : Continuous fun p => fderiv ℂ (J n) p := (contDiff_J n).continuous_fderiv (by simp)
  unfold g
  have h1' := h1.sub (continuous_const (y := (1 : ℂ)))
  exact h1'.mul ((h1'.mul (h2.clm_apply continuous_const)).sub
    ((h2.clm_apply continuous_const).mul (h3.clm_apply continuous_const)))

lemma split_pair (L : ℂ × ℂ →L[ℂ] ℂ) (x y : ℂ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have : ((x, y) : ℂ × ℂ) = x • ((1 : ℂ), (0 : ℂ)) + y • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The displayed formula for `(u-1)² u'` in the proof of Lemma 5.3. -/
lemma branch_deriv {n : ℕ} {ψ φ : ℂ → ℂ} {μ : ℂ} (hψ : DifferentiableAt ℂ ψ μ) (hφ : DifferentiableAt ℂ φ μ)
    (hroot : ∀ᶠ ν in 𝓝 μ, (f (ψ ν))^[n] (φ ν) = φ ν) :
    (m n (ψ μ) (φ μ) - 1) ^ 2 * deriv (fun ν => m n (ψ ν) (φ ν)) μ = deriv ψ μ * g n (ψ μ, φ μ) := by
  have hp : HasDerivAt (fun x : ℂ => (ψ x, φ x)) (deriv ψ μ, deriv φ μ) μ :=
    HasDerivAt.prodMk hψ.hasDerivAt hφ.hasDerivAt
  have h1 := ((differentiable_J n (ψ μ, φ μ)).hasFDerivAt).comp_hasDerivAt μ hp
  have h2 : HasDerivAt φ (fderiv ℂ (J n) (ψ μ, φ μ) (deriv ψ μ, deriv φ μ)) μ :=
    h1.congr_of_eventuallyEq (hroot.mono fun ν h => h.symm)
  have h3 := h2.deriv
  rw [split_pair, ← m_eq] at h3
  have h4 := ((((contDiff_m n).differentiable (by simp)) (ψ μ, φ μ)).hasFDerivAt).comp_hasDerivAt μ hp
  have h5 : deriv (fun ν => m n (ψ ν) (φ ν)) μ = _ := h4.deriv
  rw [h5, split_pair]
  unfold g
  simp only
  linear_combination -(m n (ψ μ) (φ μ) - 1) * (fderiv ℂ (fun q : ℂ × ℂ => m n q.1 q.2) (ψ μ, φ μ) (0, 1)) * h3

/-- The implicit function theorem at a simple periodic point: existence and uniqueness of the branch. -/
lemma simple_root {n : ℕ} {ψ : ℂ → ℂ} {μ₀ z₀ : ℂ} (hψ : AnalyticAt ℂ ψ μ₀) (h0 : (f (ψ μ₀))^[n] z₀ = z₀)
    (h1 : m n (ψ μ₀) z₀ ≠ 1) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ μ₀ ∧ φ μ₀ = z₀ ∧ (∀ᶠ μ in 𝓝 μ₀, (f (ψ μ))^[n] (φ μ) = φ μ) ∧
      ∀ᶠ p in 𝓝 (μ₀, z₀), (f (ψ p.1))^[n] p.2 = p.2 → φ p.1 = p.2 := by
  set H : ℂ × ℂ → ℂ := fun p => J n (ψ p.1, p.2) - p.2
  have hH : ContDiffAt ℂ ⊤ H (μ₀, z₀) := by
    have e1 : ContDiffAt ℂ ⊤ (fun p : ℂ × ℂ => (ψ p.1, p.2)) (μ₀, z₀) :=
      (ContDiffAt.comp (μ₀, z₀) (g := ψ) (f := Prod.fst) hψ.contDiffAt contDiffAt_fst).prodMk contDiffAt_snd
    exact (ContDiffAt.comp (μ₀, z₀) (g := J n) (contDiff_J n).contDiffAt e1).sub contDiffAt_snd
  have hd : HasDerivAt (fun z => H (μ₀, z)) (m n (ψ μ₀) z₀ - 1) z₀ := by
    rw [m_eq]; exact (hasDerivAt_iter n (ψ μ₀) z₀).sub (hasDerivAt_id' _)
  have hd2 : HasFDerivAt (fun z => H (μ₀, z)) (fderiv ℂ H (μ₀, z₀) ∘L .inr ℂ ℂ ℂ) z₀ :=
    (hH.differentiableAt (by simp)).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right μ₀ z₀)
  have hinv : (fderiv ℂ H (μ₀, z₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hd2.unique hd.hasFDerivAt]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (m n (ψ μ₀) z₀ - 1) (sub_ne_zero.2 h1)), ?_⟩
    ext; simp
  have e0 : H (μ₀, z₀) = 0 := sub_eq_zero.2 h0
  refine ⟨hH.implicitFunction (by simp) hinv, (hH.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
    hH.implicitFunction_apply_self (by simp) hinv, ?_, ?_⟩
  · filter_upwards [hH.eventually_apply_implicitFunction (by simp) hinv] with μ h
    rw [e0] at h; exact sub_eq_zero.1 h
  · filter_upwards [hH.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with p h hp
    rw [e0] at h
    exact h.1 (sub_eq_zero.2 hp)

lemma analyticAt_m {n : ℕ} {ψ φ : ℂ → ℂ} {μ : ℂ} (hψ : AnalyticAt ℂ ψ μ) (hφ : AnalyticAt ℂ φ μ) :
    AnalyticAt ℂ (fun ν => m n (ψ ν) (φ ν)) μ :=
  AnalyticAt.comp (g := fun p : ℂ × ℂ => m n p.1 p.2) (f := fun ν => (ψ ν, φ ν))
    ((contDiff_m n).contDiffAt (x := (ψ μ, φ μ))).analyticAt (hψ.prod hφ)

/-- Periodic points are bounded in terms of the parameter. -/
lemma periodic_le {c z:ℂ}{n:ℕ}(hn:0<n)(hz:(f c)^[n] z=z){B:ℝ}(hB:3≤B)(hc:‖c‖≤B):‖z‖≤1+B:=by
  have hPer:PeriodicPointOfPeriod Deg.d c z n:=⟨hn,hz⟩
  have h:=mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall Deg.hd c (periodicPoint_bounded_orbit hPer))
  linarith

/-- **A limit of points of exact period `n` is a point of exact period `n` or a multiple root.** -/
lemma period_of_closure {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {E : Set (ℂ × ℂ)}
    (hE : ∀ p ∈ E, minimalPeriod (f (ψ p.1)) p.2 = n) {μ₀ z₀ : ℂ} (hp : (μ₀, z₀) ∈ closure E)
    (hψ : AnalyticAt ℂ ψ μ₀) (h0 : (f (ψ μ₀))^[n] z₀ = z₀) (h1 : m n (ψ μ₀) z₀ ≠ 1) :
    minimalPeriod (f (ψ μ₀)) z₀ = n := by
  obtain ⟨φ, -, -, -, hu⟩ := simple_root hψ h0 h1
  set d := minimalPeriod (f (ψ μ₀)) z₀
  have hd : d ∣ n := IsPeriodicPt.minimalPeriod_dvd h0
  by_contra hne
  have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hfix : (f (ψ μ₀))^[d] z₀ = z₀ := iterate_minimalPeriod
  have hcont : Tendsto (fun p : ℂ × ℂ => (p.1, (f (ψ p.1))^[d] p.2)) (𝓝 (μ₀, z₀)) (𝓝 (μ₀, z₀)) := by
    have : ContinuousAt (fun p : ℂ × ℂ => (p.1, J d (ψ p.1, p.2))) (μ₀, z₀) := by
      refine continuousAt_fst.prodMk ?_
      refine ContinuousAt.comp (g := J d) (contDiff_J d).continuous.continuousAt ?_
      exact (ContinuousAt.comp (g := ψ) (f := Prod.fst) hψ.continuousAt continuousAt_fst).prodMk continuousAt_snd
    have h2 := this.tendsto
    simp only [J, hfix] at h2
    exact h2
  obtain ⟨p, hpE, h2, h3⟩ := (mem_closure_iff_frequently.1 hp).and_eventually (hu.and (hcont.eventually hu)) |>.exists
  have hpn : (f (ψ p.1))^[n] p.2 = p.2 := by
    have := iterate_minimalPeriod (f := f (ψ p.1)) (x := p.2); rwa [hE p hpE] at this
  have h4 := h2 hpn
  have h5 := h3 (by
    change (f (ψ p.1))^[n] ((f (ψ p.1))^[d] p.2) = (f (ψ p.1))^[d] p.2
    rw [← iterate_add_apply, add_comm, iterate_add_apply, hpn])
  have h6 : IsPeriodicPt (f (ψ p.1)) d p.2 := by
    change (f (ψ p.1))^[d] p.2 = p.2
    exact h5.symm.trans h4
  have := h6.minimalPeriod_le hd0
  rw [hE p hpE] at this
  omega

/-- `φ` is a holomorphic branch of points of exact period `n` over `U`. -/
structure Branch (ψ : ℂ → ℂ) (n : ℕ) (U : Set ℂ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ U
  per : ∀ μ ∈ U, minimalPeriod (f (ψ μ)) (φ μ) = n

lemma fix_of_period {c z : ℂ} {n : ℕ} (h : minimalPeriod (f c) z = n) : (f c)^[n] z = z := by
  rw [← h]; exact iterate_minimalPeriod

/-- Near a simple point of exact period `n` there is a branch of points of exact period `n`. -/
lemma exists_branch_near {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {μ₀ z₀ : ℂ} (hψ : AnalyticAt ℂ ψ μ₀)
    (h0 : minimalPeriod (f (ψ μ₀)) z₀ = n) (h1 : m n (ψ μ₀) z₀ ≠ 1) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ μ₀ ∧ φ μ₀ = z₀ ∧ ∀ᶠ μ in 𝓝 μ₀, minimalPeriod (f (ψ μ)) (φ μ) = n := by
  obtain ⟨φ, h2, h3, h4, -⟩ := simple_root hψ (fix_of_period h0) h1
  refine ⟨φ, h2, h3, ?_⟩
  have h5 : ∀ᶠ μ in 𝓝 μ₀, ∀ d ∈ Finset.Ico 1 n, (f (ψ μ))^[d] (φ μ) ≠ φ μ := by
    refine (Finset.eventually_all _).2 fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    have hc : ContinuousAt (fun μ => J d (ψ μ, φ μ) - φ μ) μ₀ :=
      (ContinuousAt.comp (g := J d) (contDiff_J d).continuous.continuousAt
        (hψ.continuousAt.prodMk h2.continuousAt)).sub h2.continuousAt
    have hne : J d (ψ μ₀, φ μ₀) - φ μ₀ ≠ 0 := fun h => by
      rw [h3] at h
      have h6 : IsPeriodicPt (f (ψ μ₀)) d z₀ := sub_eq_zero.1 h
      have := h6.minimalPeriod_le hd.1
      omega
    exact (hc.eventually_ne hne).mono fun μ h h' => h (sub_eq_zero.2 h')
  filter_upwards [h4, h5] with μ h6 h7
  have hp : IsPeriodicPt (f (ψ μ)) n (φ μ) := h6
  by_contra hne
  have hlt : minimalPeriod (f (ψ μ)) (φ μ) < n := lt_of_le_of_ne (hp.minimalPeriod_le hn) hne
  exact h7 _ (Finset.mem_Ico.2 ⟨hp.minimalPeriod_pos hn, hlt⟩) iterate_minimalPeriod

/-- `T` is the paper's `σ / λ`, up to the bounded factor `|1 - ε² v|²` and constants, as a function of the pair
(parameter, point). -/
noncomputable def T (n : ℕ) (ψ : ℂ → ℂ) (ε r : ℝ) (a : ℂ) (p : ℂ × ℂ) : ℝ :=
  ‖deriv ψ p.1 * g n (ψ p.1, p.2)‖ * ε ^ 6 / ‖m n (ψ p.1) p.2‖ ^ 4 *
    (r ^ 2 - ‖p.1 - a‖ ^ 2) / (1 - ε ^ 4 / ‖m n (ψ p.1) p.2‖ ^ 2)

lemma den_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {x : ℝ} (hx : ε ≤ x) : 0 < 1 - ε ^ 4 / x ^ 2 := by
  have hx0 : 0 < x := hε.trans_le hx
  rw [sub_pos, div_lt_one (by positivity)]
  calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
    _ < 1 * ε ^ 2 := by gcongr; exact pow_lt_one₀ hε.le hε1 two_ne_zero
    _ ≤ x ^ 2 := by rw [one_mul]; gcongr

lemma continuousAt_pair {ψ : ℂ → ℂ} {p : ℂ × ℂ} (hψ : ContinuousAt ψ p.1) :
    ContinuousAt (fun p : ℂ × ℂ => (ψ p.1, p.2)) p :=
  (ContinuousAt.comp (g := ψ) (f := Prod.fst) hψ continuousAt_fst).prodMk continuousAt_snd

lemma continuousAt_m {n : ℕ} {ψ : ℂ → ℂ} {p : ℂ × ℂ} (hψ : ContinuousAt ψ p.1) :
    ContinuousAt (fun p : ℂ × ℂ => m n (ψ p.1) p.2) p := by
  have h : Continuous fun p : ℂ × ℂ => m n p.1 p.2 := (contDiff_m n).continuous
  generalize m n = M at h ⊢
  exact (h.tendsto (ψ p.1, p.2)).comp (continuousAt_pair hψ)

lemma continuousAt_T {n : ℕ} {ψ : ℂ → ℂ} {ε r : ℝ} {a : ℂ} (hε : 0 < ε) (hε1 : ε < 1) {p : ℂ × ℂ}
    (hψ : AnalyticAt ℂ ψ p.1) (h1 : ε ≤ ‖m n (ψ p.1) p.2‖) : ContinuousAt (T n ψ ε r a) p := by
  have h2 : ‖m n (ψ p.1) p.2‖ ≠ 0 := (hε.trans_le h1).ne'
  have h3 : ContinuousAt (fun p : ℂ × ℂ => deriv ψ p.1) p :=
    ContinuousAt.comp (g := deriv ψ) (f := Prod.fst) hψ.deriv.continuousAt continuousAt_fst
  have h4 : ContinuousAt (fun p : ℂ × ℂ => g n (ψ p.1, p.2)) p :=
    ContinuousAt.comp (g := g n) (continuous_g n).continuousAt (continuousAt_pair hψ.continuousAt)
  have h5 := (continuousAt_m (n := n) hψ.continuousAt).norm
  have h6 : ContinuousAt (fun p : ℂ × ℂ => r ^ 2 - ‖p.1 - a‖ ^ 2) p := by fun_prop
  have h7 : ContinuousAt (fun p : ℂ × ℂ => 1 - ε ^ 4 / ‖m n (ψ p.1) p.2‖ ^ 2) p :=
    continuousAt_const.sub (continuousAt_const.div (h5.pow 2) (pow_ne_zero 2 h2))
  exact ((((h3.mul h4).norm.mul continuousAt_const).div (h5.pow 4) (pow_ne_zero 4 h2)).mul h6).div h7
    (den_pos hε hε1 h1).ne'

lemma norm_v {ε : ℝ} (hε : 0 < ε) (u : ℂ) : ‖(ε : ℂ) ^ 2 / u‖ ^ 2 = ε ^ 4 / ‖u‖ ^ 2 := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]; ring

/-- On a branch, with `v = ε² / u`, `T` is `|v'| |v - ε²|² (r² - |μ-a|²) / (1 - |v|²)`. -/
lemma T_branch {n : ℕ} {ψ φ : ℂ → ℂ} {ε : ℝ} {μ : ℂ} (hε : 0 < ε) (h1 : AnalyticAt ℂ ψ μ) (h2 : AnalyticAt ℂ φ μ)
    (h3 : ∀ᶠ ν in 𝓝 μ, minimalPeriod (f (ψ ν)) (φ ν) = n) (h5 : m n (ψ μ) (φ μ) ≠ 0) :
    ‖deriv ψ μ * g n (ψ μ, φ μ)‖ * ε ^ 6 / ‖m n (ψ μ) (φ μ)‖ ^ 4 =
      ‖deriv (fun ν => (ε : ℂ) ^ 2 / m n (ψ ν) (φ ν)) μ * ((ε : ℂ) ^ 2 / m n (ψ μ) (φ μ) - ε ^ 2) ^ 2‖ := by
  have h4 := analyticAt_m (n := n) h1 h2
  have h6 := branch_deriv h1.differentiableAt h2.differentiableAt (h3.mono fun ν h => fix_of_period h)
  have h7 := ((hasDerivAt_const μ ((ε : ℂ) ^ 2)).fun_div h4.differentiableAt.hasDerivAt h5).deriv
  rw [← h6, h7]
  set u := m n (ψ μ) (φ μ)
  set u' := deriv (fun ν => m n (ψ ν) (φ ν)) μ
  have h8 : (0 * u - (ε : ℂ) ^ 2 * u') / u ^ 2 * ((ε : ℂ) ^ 2 / u - ε ^ 2) ^ 2 =
      -((ε : ℂ) ^ 6 * ((u - 1) ^ 2 * u') / u ^ 4) := by field_simp; ring
  have h9 : ‖(ε : ℂ) ^ 6‖ = ε ^ 6 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
  rw [h8, norm_neg, norm_div, norm_mul (_ ^ 6), h9, norm_pow u]
  ring

/-- At a maximum over the closure of the set of pairs, `T ≤ 4 r`. -/
lemma T_max {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ψ : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    {μ₀ z₀ : ℂ} (hψ₀ : AnalyticAt ℂ ψ μ₀) (hμc : μ₀ ∈ closedBall a r) {E : Set (ℂ × ℂ)}
    (hE : ∀ p ∈ E, minimalPeriod (f (ψ p.1)) p.2 = n)
    (hE' : ∀ μ ∈ ball a r, ∀ z, minimalPeriod (f (ψ μ)) z = n → (μ, z) ∈ E)
    (hp : (μ₀, z₀) ∈ closure E) (hroot : (f (ψ μ₀))^[n] z₀ = z₀) (hm : ε ≤ ‖m n (ψ μ₀) z₀‖)
    (hmax : ∀ p ∈ E, T n ψ ε r a p ≤ T n ψ ε r a (μ₀, z₀)) : T n ψ ε r a (μ₀, z₀) ≤ 4 * r := by
  by_contra hcon
  push Not at hcon
  have hm0 : 0 < ‖m n (ψ μ₀) z₀‖ := hε.trans_le hm
  have hTpos : 0 < T n ψ ε r a (μ₀, z₀) := by linarith
  have hg0 : deriv ψ μ₀ * g n (ψ μ₀, z₀) ≠ 0 := fun h => by simp [T, h] at hTpos
  have hR : 0 < r ^ 2 - ‖μ₀ - a‖ ^ 2 := by
    have h1 : 0 ≤ r ^ 2 - ‖μ₀ - a‖ ^ 2 := by
      rw [mem_closedBall_iff_norm] at hμc; nlinarith [norm_nonneg (μ₀ - a)]
    refine h1.lt_of_ne fun h => ?_
    simp [T, ← h] at hTpos
  have hμb : μ₀ ∈ ball a r := by
    rw [mem_ball_iff_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
  have hm1 : m n (ψ μ₀) z₀ ≠ 1 := fun h => hg0 (by simp [g, h])
  have hper := period_of_closure hn hE hp hψ₀ hroot hm1
  obtain ⟨φ, hφ, hφ0, hφp⟩ := exists_branch_near hn hψ₀ hper hm1
  have hu : AnalyticAt ℂ (fun μ => m n (ψ μ) (φ μ)) μ₀ := analyticAt_m hψ₀ hφ
  have hune : m n (ψ μ₀) (φ μ₀) ≠ 0 := by rw [hφ0]; exact norm_pos_iff.1 hm0
  set v : ℂ → ℂ := fun μ => (ε : ℂ) ^ 2 / m n (ψ μ) (φ μ) with hvdef
  have hv : AnalyticAt ℂ v μ₀ := analyticAt_const.div hu hune
  have hh : AnalyticAt ℂ (fun μ => deriv v μ * (v μ - ε ^ 2) ^ 2) μ₀ :=
    hv.deriv.mul ((hv.sub analyticAt_const).pow 2)
  have hev : ∀ᶠ μ in 𝓝 μ₀, T n ψ ε r a (μ, φ μ) =
      ‖deriv v μ * (v μ - ε ^ 2) ^ 2‖ * (r ^ 2 - ‖μ - a‖ ^ 2) / (1 - ‖v μ‖ ^ 2) := by
    filter_upwards [hψ₀.eventually_analyticAt, hφ.eventually_analyticAt, hφp.eventually_nhds,
      hu.continuousAt.eventually_ne hune] with μ h1 h2 h3 h5
    have h6 := T_branch hε h1 h2 h3 h5
    simp only [T, hvdef]
    rw [h6, norm_v hε]
  have hT0 := hev.self_of_nhds
  rw [hφ0] at hT0
  have hmem : ∀ᶠ μ in 𝓝 μ₀, (μ, φ μ) ∈ E := by
    filter_upwards [isOpen_ball.mem_nhds hμb, hφp] with μ h1 h2
    exact hE' μ h1 _ h2
  have hv1 : 0 < 1 - ‖v μ₀‖ ^ 2 := by
    rw [hvdef]; simp only; rw [norm_v hε, hφ0]; exact den_pos hε hε1 hm
  have hvlt : ‖v μ₀‖ < 1 := by nlinarith [norm_nonneg (v μ₀)]
  have hh0 : deriv v μ₀ * (v μ₀ - ε ^ 2) ^ 2 ≠ 0 := fun h' => by rw [hT0, h'] at hTpos; simp at hTpos
  have hA := ahlfors_local hr hμb hv hh hvlt hh0 (by
    filter_upwards [hev, hmem] with μ h1 h2
    rw [← h1, ← hT0]; exact hmax _ h2)
  have h9 : ‖v μ₀ - ε ^ 2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1.le
    linarith
  refine absurd hcon (not_lt.2 ?_)
  rw [hT0, div_le_iff₀ hv1, norm_mul, norm_pow]
  calc _ = ‖v μ₀ - ε ^ 2‖ ^ 2 * (‖deriv v μ₀‖ * (r ^ 2 - ‖μ₀ - a‖ ^ 2)) := by ring
    _ ≤ 2 ^ 2 * (r * (1 - ‖v μ₀‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- **The speed of the multipliers**, the bound `σ ≤ λ` of the proof of Lemma 5.3, for ALL points of exact period
`n` at once, with a constant that does not depend on `n`, on their number, or on `ψ`. -/
theorem speed {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ψ : ℂ → ℂ} {a : ℂ} {r r₁ : ℝ} (hr : 0 < r)
    (hr1 : r < r₁) (hψ : DifferentiableOn ℂ ψ (ball a r₁))
    (hlow : ∀ μ ∈ ball a r₁, ∀ z, minimalPeriod (f (ψ μ)) z = n → ε ≤ ‖m n (ψ μ) z‖) :
    ∀ μ ∈ ball a r, ∀ z, minimalPeriod (f (ψ μ)) z = n →
      ‖deriv ψ μ * g n (ψ μ, z)‖ * ε ^ 6 / ‖m n (ψ μ) z‖ ^ 4 * (r ^ 2 - ‖μ - a‖ ^ 2) ≤ 4 * r := by
  set E : Set (ℂ × ℂ) := {p | p.1 ∈ closedBall a r ∧ minimalPeriod (f (ψ p.1)) p.2 = n}
  have hsub : closedBall a r ⊆ ball a r₁ := closedBall_subset_ball hr1
  have hψa : ∀ μ ∈ ball a r₁, AnalyticAt ℂ ψ μ := fun μ hμ => hψ.analyticAt (isOpen_ball.mem_nhds hμ)
  obtain ⟨B, hB⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn (hψ.continuousOn.mono hsub)
  have hEsub : E ⊆ closedBall a r ×ˢ closedBall 0 (1+max 3 B) := fun p hp =>
    ⟨hp.1, by simpa using periodic_le hn (fix_of_period hp.2) (le_max_left _ _) ((hB _ hp.1).trans (le_max_right _ _))⟩
  have hKc : IsCompact (closedBall a r ×ˢ closedBall (0 : ℂ) (1+max 3 B)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hclsub : closure E ⊆ closedBall a r ×ˢ closedBall 0 (1+max 3 B) := closure_minimal hEsub hKc.isClosed
  have hEc : IsCompact (closure E) := hKc.of_isClosed_subset isClosed_closure hclsub
  have hcl : ∀ p ∈ closure E, (f (ψ p.1))^[n] p.2 = p.2 ∧ ε ≤ ‖m n (ψ p.1) p.2‖ := fun p hp => by
    have hf : ∃ᶠ q in 𝓝 p, q ∈ E := mem_closure_iff_frequently.1 hp
    have hc := (hψa _ (hsub (hclsub hp).1)).continuousAt
    refine ⟨?_, ?_⟩
    · have hcJ : ContinuousAt (fun p : ℂ × ℂ => J n (ψ p.1, p.2) - p.2) p :=
        (ContinuousAt.comp (g := J n) (contDiff_J n).continuous.continuousAt (continuousAt_pair hc)).sub continuousAt_snd
      have h2 : ∃ᶠ q in 𝓝 p, J n (ψ q.1, q.2) - q.2 ∈ ({0} : Set ℂ) :=
        hf.mono fun q hq => sub_eq_zero.2 (fix_of_period hq.2)
      exact sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto h2 hcJ.tendsto)
    · exact ge_of_tendsto_of_frequently (continuousAt_m hc).norm.tendsto
        (hf.mono fun q hq => hlow _ (hsub hq.1) _ hq.2)
  intro μ hμ z hz
  have hmem : (μ, z) ∈ closure E := subset_closure ⟨ball_subset_closedBall hμ, hz⟩
  have h1 : T n ψ ε r a (μ, z) ≤ 4 * r := by
    obtain ⟨p, hp, hmax⟩ := hEc.exists_isMaxOn ⟨_, hmem⟩ (f := T n ψ ε r a) (fun p hp =>
      (continuousAt_T hε hε1 (hψa _ (hsub (hclsub hp).1)) (hcl p hp).2).continuousWithinAt)
    refine (hmax hmem).trans ?_
    exact T_max hn hε hε1 hr (hψa _ (hsub (hclsub hp).1)) (hclsub hp).1 (fun p (hp : p ∈ E) => hp.2)
      (fun μ hμ z hz => ⟨ball_subset_closedBall hμ, hz⟩) hp (hcl p hp).1 (hcl p hp).2
      (fun q hq => hmax (subset_closure hq))
  have h2 := hlow μ (hsub (ball_subset_closedBall hμ)) z hz
  have h3 := den_pos hε hε1 h2
  have h4 : 0 ≤ r ^ 2 - ‖μ - a‖ ^ 2 := by
    rw [mem_ball_iff_norm] at hμ; nlinarith [norm_nonneg (μ - a)]
  refine le_trans ?_ h1
  exact le_div_self (by positivity) h3 (sub_le_self _ (by positivity))

/-- `φ` is a holomorphic branch of fixed points of the `n`-th iterate over `U`. -/
structure Root (ψ : ℂ → ℂ) (n : ℕ) (U : Set ℂ) (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ U
  fix : ∀ μ ∈ U, (f (ψ μ))^[n] (φ μ) = φ μ

lemma Branch.root {ψ : ℂ → ℂ} {n : ℕ} {U : Set ℂ} {φ : ℂ → ℂ} (h : Branch ψ n U φ) : Root ψ n U φ :=
  ⟨h.diff, fun μ hμ => fix_of_period (h.per μ hμ)⟩

lemma Root.mono {ψ : ℂ → ℂ} {n : ℕ} {U V : Set ℂ} {φ : ℂ → ℂ} (h : Root ψ n U φ) (hV : V ⊆ U) : Root ψ n V φ :=
  ⟨h.diff.mono hV, fun μ hμ => h.fix μ (hV hμ)⟩

lemma Branch.mono {ψ : ℂ → ℂ} {n : ℕ} {U V : Set ℂ} {φ : ℂ → ℂ} (h : Branch ψ n U φ) (hV : V ⊆ U) :
    Branch ψ n V φ := ⟨h.diff.mono hV, fun μ hμ => h.per μ (hV hμ)⟩

/-- Two branches that agree at a simple root agree. -/
lemma Root.unique {ψ : ℂ → ℂ} {n : ℕ} {U : Set ℂ} {φ₁ φ₂ : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hψ : DifferentiableOn ℂ ψ U) (h1 : Root ψ n U φ₁) (h2 : Root ψ n U φ₂) {μ₀ : ℂ} (hμ : μ₀ ∈ U)
    (he : φ₁ μ₀ = φ₂ μ₀) (hm : m n (ψ μ₀) (φ₁ μ₀) ≠ 1) : EqOn φ₁ φ₂ U := by
  have hn := hU.mem_nhds hμ
  obtain ⟨φ, -, -, -, hu⟩ := simple_root (hψ.analyticAt hn) (h1.fix _ hμ) hm
  have t1 : Tendsto (fun μ => (μ, φ₁ μ)) (𝓝 μ₀) (𝓝 (μ₀, φ₁ μ₀)) :=
    (continuousAt_id.prodMk (h1.diff.analyticAt hn).continuousAt).tendsto
  have t2 : Tendsto (fun μ => (μ, φ₂ μ)) (𝓝 μ₀) (𝓝 (μ₀, φ₁ μ₀)) := by
    rw [he]; exact (continuousAt_id.prodMk (h2.diff.analyticAt hn).continuousAt).tendsto
  refine (h1.diff.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (h2.diff.analyticOnNhd hU) hUc hμ ?_
  filter_upwards [t1.eventually hu, t2.eventually hu, hn] with μ e1 e2 h3
  exact (e1 (h1.fix μ h3)).symm.trans (e2 (h2.fix μ h3))

/-- The exact period is constant along a branch of simple roots. -/
lemma Root.period {ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n) {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hψ : DifferentiableOn ℂ ψ U) (h : Root ψ n U φ) (hm : ∀ μ ∈ U, m n (ψ μ) (φ μ) ≠ 1) {μ₀ : ℂ} (hμ₀ : μ₀ ∈ U)
    (hp : minimalPeriod (f (ψ μ₀)) (φ μ₀) = n) : Branch ψ n U φ := by
  refine ⟨h.diff, fun μ hμ => ?_⟩
  by_contra hne
  have hpp : IsPeriodicPt (f (ψ μ)) n (φ μ) := h.fix μ hμ
  set d := minimalPeriod (f (ψ μ)) (φ μ)
  have hd : 0 < d := hpp.minimalPeriod_pos hn
  have hlt : d < n := lt_of_le_of_ne (hpp.minimalPeriod_le hn) hne
  have h2 : Root ψ n U fun μ => (f (ψ μ))^[d] (φ μ) := by
    refine ⟨fun ν hν => ?_, fun ν hν => ?_⟩
    · have h3 := (differentiable_J d (ψ ν, φ ν)).comp_differentiableWithinAt
        (f := fun μ => (ψ μ, φ μ)) (s := U) ν ((hψ ν hν).prodMk (h.diff ν hν))
      exact h3
    · rw [← iterate_add_apply, add_comm, iterate_add_apply, h.fix ν hν]
  have h3 := h.unique hU hUc hψ h2 hμ (by exact (iterate_minimalPeriod (f := f (ψ μ))).symm) (hm μ hμ) hμ₀
  have h4 : IsPeriodicPt (f (ψ μ₀)) d (φ μ₀) := h3.symm
  have := h4.minimalPeriod_le hd
  omega

/-- Gluing of functions on disks of the same radius with centers in a convex set `U`, which agree on `U`: "these
disks glue, since the overlaps contain the midpoints of their centers". -/
lemma glue {U S : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hS : S ⊆ U) {η : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {h : ℂ → ℂ → ℂ} (hh : ∀ c ∈ S, DifferentiableOn ℂ (h c) (ball c η))
    (he : ∀ c ∈ S, EqOn (h c) F (ball c η ∩ U)) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (U ∪ ⋃ c ∈ S, ball c η) ∧
      EqOn G F U ∧ ∀ c ∈ S, EqOn G (h c) (ball c η) := by
  classical
  have hcomp : ∀ c ∈ S, ∀ c' ∈ S, EqOn (h c) (h c') (ball c η ∩ ball c' η) := by
    intro c hc c' hc' x hx
    have hηd : dist c c' < 2 * η := by
      have := dist_triangle_left c c' x
      have h1 := mem_ball.1 hx.1; have h2 := mem_ball.1 hx.2; linarith
    set y := midpoint ℝ c c'
    have hy1 : y ∈ ball c η := by
      rw [mem_ball, dist_midpoint_left, Real.norm_of_nonneg (by norm_num)]; linarith
    have hy2 : y ∈ ball c' η := by
      rw [mem_ball, dist_midpoint_right, Real.norm_of_nonneg (by norm_num)]; linarith
    have hyU : y ∈ U := hUc.midpoint_mem (hS hc) (hS hc')
    have ho : IsOpen (ball c η ∩ ball c' η) := isOpen_ball.inter isOpen_ball
    refine ((hh c hc).mono inter_subset_left |>.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      ((hh c' hc').mono inter_subset_right |>.analyticOnNhd ho)
      ((convex_ball c η).inter (convex_ball c' η)).isPreconnected ⟨hy1, hy2⟩ ?_ hx
    filter_upwards [ho.mem_nhds ⟨hy1, hy2⟩, hU.mem_nhds hyU] with w hw hwU
    rw [he c hc ⟨hw.1, hwU⟩, he c' hc' ⟨hw.2, hwU⟩]
  let G : ℂ → ℂ := fun x => if x ∈ U then F x else if hx : ∃ c ∈ S, x ∈ ball c η then h hx.choose x else 0
  have hGU : EqOn G F U := fun x hx => by simp only [G, ite_eq_left hx]
  have hGc : ∀ c ∈ S, EqOn G (h c) (ball c η) := fun c hc x hx => by
    by_cases hxU : x ∈ U
    · rw [hGU hxU, he c hc ⟨hx, hxU⟩]
    · have hex : ∃ c ∈ S, x ∈ ball c η := ⟨c, hc, hx⟩
      simp only [G, ite_eq_right hxU, dite_eq_left hex]
      exact hcomp _ hex.choose_spec.1 c hc ⟨hex.choose_spec.2, hx⟩
  refine ⟨G, ?_, hGU, hGc⟩
  rintro x (hx | hx)
  · refine ((hF.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hx] with y hy using hGU hy
  · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    refine (((hh c hc).differentiableAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hGc c hc hy

/-- Branches through roots with `|u - 1| ≥ δ` exist on disks of a uniform radius. -/
lemma uniform_step {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {b : ℂ} {s₁ s₂ δ : ℝ} (hs : s₁ < s₂) (hδ : 0 < δ)
    (hψ : DifferentiableOn ℂ ψ (ball b s₂)) : ∃ η : ℝ, 0 < η ∧ ∀ μ₀ ∈ closedBall b s₁, ∀ z₀,
      (f (ψ μ₀))^[n] z₀ = z₀ → δ ≤ ‖m n (ψ μ₀) z₀ - 1‖ → ∃ φ, Root ψ n (ball μ₀ η) φ ∧ φ μ₀ = z₀ ∧
        ∀ μ ∈ ball μ₀ η, m n (ψ μ) (φ μ) ≠ 1 := by
  have hsub : closedBall b s₁ ⊆ ball b s₂ := closedBall_subset_ball hs
  have hψa : ∀ μ ∈ closedBall b s₁, AnalyticAt ℂ ψ μ := fun μ hμ => hψ.analyticAt (isOpen_ball.mem_nhds (hsub hμ))
  obtain ⟨B, hB⟩ := (isCompact_closedBall b s₁).exists_bound_of_continuousOn (hψ.continuousOn.mono hsub)
  set A := closedBall b s₁ ×ˢ closedBall (0 : ℂ) (1+max 3 B)
  have hA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcp : ContinuousOn (fun p : ℂ × ℂ => (ψ p.1, p.2)) A := fun p hp =>
    (continuousAt_pair (hψa _ hp.1).continuousAt).continuousWithinAt
  set K := A ∩ {p | J n (ψ p.1, p.2) - p.2 = 0 ∧ δ ≤ ‖m n (ψ p.1) p.2 - 1‖}
  have hK : IsCompact K := by
    have c1 : ContinuousOn (fun p : ℂ × ℂ => J n (ψ p.1, p.2) - p.2) A :=
      ((contDiff_J n).continuous.comp_continuousOn hcp).sub continuousOn_snd
    have c2 : ContinuousOn (fun p : ℂ × ℂ => ‖m n (ψ p.1) p.2 - 1‖) A := fun p hp =>
      (((continuousAt_m (hψa _ hp.1).continuousAt).sub continuousAt_const).norm).continuousWithinAt
    have k1 := c1.preimage_isClosed_of_isClosed hA.isClosed (isClosed_singleton (x := (0 : ℂ)))
    have k2 := c2.preimage_isClosed_of_isClosed hA.isClosed (isClosed_Ici (a := δ))
    refine hA.of_isClosed_subset ?_ inter_subset_left
    have : K = (A ∩ (fun p : ℂ × ℂ => J n (ψ p.1, p.2) - p.2) ⁻¹' {0}) ∩
        (A ∩ (fun p : ℂ × ℂ => ‖m n (ψ p.1) p.2 - 1‖) ⁻¹' Ici δ) := by
      ext p; simp only [K, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, mem_Ici]; tauto
    rw [this]; exact k1.inter k2
  have hloc : ∀ p : ℂ × ℂ, ∃ ρ : ℝ, 0 < ρ ∧ (p ∈ K → ∃ φ, Root ψ n (ball p.1 ρ) φ ∧
      (∀ μ ∈ ball p.1 ρ, m n (ψ μ) (φ μ) ≠ 1) ∧
      ∀ q ∈ ball p ρ, (f (ψ q.1))^[n] q.2 = q.2 → φ q.1 = q.2) := by
    intro p
    by_cases hp : p ∈ K
    · have hm1 : m n (ψ p.1) p.2 ≠ 1 := fun h => by
        have := hp.2.2; rw [h, sub_self, norm_zero] at this; linarith
      obtain ⟨φ, h1, h2, h3, h4⟩ := simple_root (hψa _ hp.1.1) (sub_eq_zero.1 hp.2.1) hm1
      have h5 := (analyticAt_m (n := n) (hψa _ hp.1.1) h1).continuousAt.eventually_ne (y := 1) (by rwa [h2])
      obtain ⟨ρ₁, hρ₁, k1⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually_analyticAt.and (h3.and h5))
      obtain ⟨ρ₂, hρ₂, k2⟩ := Metric.eventually_nhds_iff_ball.1 h4
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun _ => ⟨φ, ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩, fun μ hμ => ?_, fun q hq => ?_⟩⟩
      · exact (k1 μ (ball_subset_ball (min_le_left _ _) hμ)).1.differentiableAt.differentiableWithinAt
      · exact (k1 μ (ball_subset_ball (min_le_left _ _) hμ)).2.1
      · exact (k1 μ (ball_subset_ball (min_le_left _ _) hμ)).2.2
      · exact k2 q (ball_subset_ball (min_le_right _ _) hq)
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose ρ hρ hφ using hloc
  obtain ⟨η, hη, hL⟩ := lebesgue_number_lemma_of_metric (c := fun p : K => ball (p : ℂ × ℂ) (ρ p)) hK
    (fun p => isOpen_ball) (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hρ p)⟩)
  refine ⟨η, hη, fun μ₀ hμ₀ z₀ h0 h1 => ?_⟩
  have hmem : (μ₀, z₀) ∈ K := ⟨⟨hμ₀, by
    simpa using periodic_le hn h0 (le_max_left _ _) ((hB _ hμ₀).trans (le_max_right _ _))⟩, sub_eq_zero.2 h0, h1⟩
  obtain ⟨⟨p, hpK⟩, hp⟩ := hL _ hmem
  simp only at hp
  obtain ⟨φ, k1, k2, k3⟩ := hφ p hpK
  have hsub' : ball μ₀ η ⊆ ball p.1 (ρ p) := fun μ hμ => by
    have h2 : (μ, z₀) ∈ ball (μ₀, z₀) η := by
      rw [mem_ball, Prod.dist_eq, dist_self]
      exact max_lt (mem_ball.1 hμ) hη
    have h3 := hp h2
    rw [mem_ball, Prod.dist_eq] at h3
    exact (le_max_left _ _).trans_lt h3
  exact ⟨φ, k1.mono hsub', k3 _ (hp (mem_ball_self hη)) h0, fun μ hμ => k2 μ (hsub' hμ)⟩

/-- **Continuation of a point of exact period `n` over a disk**, provided its multiplier stays at a definite distance
from `1` on every concentric disk over which it is continued. -/
theorem continuation {n : ℕ} (hn : 0 < n) {ψ : ℂ → ℂ} {b z₀ : ℂ} {s₁ s₂ δ : ℝ} (hs0 : 0 < s₁) (hs : s₁ < s₂)
    (hδ : 0 < δ) (hψ : DifferentiableOn ℂ ψ (ball b s₂)) (hz : minimalPeriod (f (ψ b)) z₀ = n)
    (h0 : δ ≤ ‖m n (ψ b) z₀ - 1‖)
    (hap : ∀ r', 0 < r' → r' ≤ s₁ → ∀ φ, Branch ψ n (ball b r') φ → φ b = z₀ →
      ∀ μ ∈ ball b r', δ ≤ ‖m n (ψ μ) (φ μ) - 1‖) :
    ∃ φ, Branch ψ n (ball b s₁) φ ∧ φ b = z₀ := by
  obtain ⟨η, hη, hstep⟩ := uniform_step hn hs hδ hψ
  have hne : ∀ {x : ℂ}, δ ≤ ‖x - 1‖ → x ≠ 1 := fun h h' => by
    rw [h', sub_self, norm_zero] at h; linarith
  have key : ∀ k : ℕ, ∃ φ, Branch ψ n (ball b (min s₁ ((k + 1) * η))) φ ∧ φ b = z₀ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨φ, h1, h2, h3⟩ := hstep b (mem_closedBall_self hs0.le) z₀ (fix_of_period hz) h0
      have hsub : ball b (min s₁ (((0 : ℕ) + 1) * η)) ⊆ ball b η := ball_subset_ball (by
        refine (min_le_right _ _).trans ?_; simp)
      have hpos : 0 < min s₁ (((0 : ℕ) + 1) * η) := lt_min hs0 (by positivity)
      refine ⟨φ, (h1.mono hsub).period hn isOpen_ball (convex_ball _ _).isPreconnected
        (hψ.mono (ball_subset_ball ((min_le_left _ _).trans hs.le))) (fun μ hμ => h3 μ (hsub hμ))
        (mem_ball_self hpos) (by rwa [h2]), h2⟩
    | succ k ih =>
      obtain ⟨φ, h1, h2⟩ := ih
      set r' := min s₁ ((k + 1) * η)
      have hr' : 0 < r' := lt_min hs0 (by positivity)
      have hr's : r' ≤ s₁ := min_le_left _ _
      have hd := hap r' hr' hr's φ h1 h2
      have hcs : ∀ c ∈ ball b r', ∃ φc, Root ψ n (ball c η) φc ∧ φc c = φ c ∧
          ∀ μ ∈ ball c η, m n (ψ μ) (φc μ) ≠ 1 := fun c hc =>
        hstep c (ball_subset_closedBall (ball_subset_ball hr's hc)) _ (h1.root.fix c hc) (hd c hc)
      choose! h k1 k2 k3 using hcs
      have hagree : ∀ c ∈ ball b r', EqOn (h c) φ (ball c η ∩ ball b r') := fun c hc => by
        refine ((k1 c hc).mono inter_subset_left).unique (isOpen_ball.inter isOpen_ball)
          ((convex_ball c η).inter (convex_ball b r')).isPreconnected
          (hψ.mono (inter_subset_right.trans (ball_subset_ball (hr's.trans hs.le))))
          (h1.root.mono inter_subset_right) ⟨mem_ball_self hη, hc⟩ (k2 c hc) (k3 c hc c (mem_ball_self hη))
      obtain ⟨G, g1, g2, g3⟩ := glue isOpen_ball (convex_ball b r') Subset.rfl h1.diff (fun c hc => (k1 c hc).diff) hagree
      have hcov : ∀ μ ∈ ball b (r' + η), ∃ c ∈ ball b r', μ ∈ ball c η := by
        intro μ hμ
        rw [mem_ball_iff_norm] at hμ
        have hq : 0 < r' + η := by positivity
        have e2 : 1 - r' / (r' + η) = η / (r' + η) := by field_simp; ring
        refine ⟨b + ((r' / (r' + η) : ℝ) : ℂ) * (μ - b), ?_, ?_⟩
        · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_eq_mul_div, div_lt_iff₀ hq]
          gcongr
        · have e : μ - (b + ((r' / (r' + η) : ℝ) : ℂ) * (μ - b)) = ((1 - r' / (r' + η) : ℝ) : ℂ) * (μ - b) := by
            push_cast; ring
          rw [mem_ball_iff_norm, e, norm_mul, e2, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_eq_mul_div, div_lt_iff₀ hq]
          gcongr
      have hsub : ball b (min s₁ (((k + 1 : ℕ) + 1) * η)) ⊆ ball b (r' + η) := ball_subset_ball (by
        rw [← min_add_add_right]
        refine min_le_min (by linarith) ?_
        push_cast; linarith)
      have hroot : Root ψ n (ball b (min s₁ (((k + 1 : ℕ) + 1) * η))) G := by
        refine ⟨g1.mono fun μ hμ => ?_, fun μ hμ => ?_⟩
        · obtain ⟨c, hc, hμc⟩ := hcov μ (hsub hμ)
          exact Or.inr (mem_iUnion₂.2 ⟨c, hc, hμc⟩)
        · obtain ⟨c, hc, hμc⟩ := hcov μ (hsub hμ)
          rw [g3 c hc hμc]; exact (k1 c hc).fix μ hμc
      have hGb : G b = z₀ := by rw [g2 (mem_ball_self hr'), h2]
      refine ⟨G, hroot.period hn isOpen_ball (convex_ball _ _).isPreconnected
        (hψ.mono (ball_subset_ball ((min_le_left _ _).trans hs.le))) (fun μ hμ => ?_)
        (mem_ball_self (lt_min hs0 (by positivity))) (by rwa [hGb]), hGb⟩
      obtain ⟨c, hc, hμc⟩ := hcov μ (hsub hμ)
      rw [g3 c hc hμc]; exact k3 c hc μ hμc
  obtain ⟨k, hk⟩ := exists_nat_ge (s₁ / η)
  obtain ⟨φ, h1, h2⟩ := key k
  rw [min_eq_left] at h1
  · exact ⟨φ, h1, h2⟩
  · rw [div_le_iff₀ hη] at hk; nlinarith

/-- **The multiplier stays away from `1` on a short disk** (the paper: "the last two bounds show that `μ₋` cannot
reach `1` along a short segment"). -/
lemma stay_away {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ψ : ℂ → ℂ} {a : ℂ} {r r₁ : ℝ}
    (hr : 0 < r) (hr1 : r < r₁) (hψ : DifferentiableOn ℂ ψ (ball a r₁))
    (hlow : ∀ μ ∈ ball a r₁, ∀ z, minimalPeriod (f (ψ μ)) z = n → ε ≤ ‖m n (ψ μ) z‖)
    {b : ℂ} {s d : ℝ} (hb : ball b s ⊆ ball a (r / 2)) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 32 * s ≤ r * (ε ^ 2 * d / 2) ^ 3) {φ : ℂ → ℂ} (hφ : Branch ψ n (ball b s) φ)
    (h0 : d ≤ ‖m n (ψ b) (φ b) - 1‖) : ∀ μ ∈ ball b s, ε * d / 4 ≤ ‖m n (ψ μ) (φ μ) - 1‖ := by
  intro μ₁ hμ₁
  have hs0 : 0 < s := nonempty_ball.1 ⟨_, hμ₁⟩
  have hbb : b ∈ ball b s := mem_ball_self hs0
  have hin : ∀ μ ∈ ball b s, μ ∈ ball a r₁ := fun μ hμ => ball_subset_ball (by linarith) (hb hμ)
  set u : ℂ → ℂ := fun μ => m n (ψ μ) (φ μ)
  have hua : ∀ μ ∈ ball b s, AnalyticAt ℂ u μ := fun μ hμ =>
    analyticAt_m (hψ.analyticAt (isOpen_ball.mem_nhds (hin μ hμ))) (hφ.diff.analyticAt (isOpen_ball.mem_nhds hμ))
  have hul : ∀ μ ∈ ball b s, ε ≤ ‖u μ‖ := fun μ hμ => hlow μ (hin μ hμ) _ (hφ.per μ hμ)
  have hu0 : ∀ μ ∈ ball b s, u μ ≠ 0 := fun μ hμ => norm_pos_iff.1 (hε.trans_le (hul μ hμ))
  set v : ℂ → ℂ := fun μ => (ε : ℂ) ^ 2 / u μ
  set W : ℂ → ℂ := fun μ => (v μ - ε ^ 2) ^ 3
  have hva : ∀ μ ∈ ball b s, DifferentiableAt ℂ v μ := fun μ hμ =>
    (differentiableAt_const _).div (hua μ hμ).differentiableAt (hu0 μ hμ)
  have hW : ∀ μ ∈ ball b s, HasDerivAt W (3 * (v μ - ε ^ 2) ^ 2 * deriv v μ) μ := fun μ hμ => by
    simpa using (((hva μ hμ).hasDerivAt).sub_const ((ε : ℂ) ^ 2)).fun_pow 3
  have hWb : ∀ μ ∈ ball b s, ‖deriv W μ‖ ≤ 16 / r := fun μ hμ => by
    have hμa := hb hμ
    rw [mem_ball_iff_norm] at hμa
    have h1 := speed hn hε hε1 hr hr1 hψ hlow μ (by rw [mem_ball_iff_norm]; linarith) _ (hφ.per μ hμ)
    rw [T_branch hε (hψ.analyticAt (isOpen_ball.mem_nhds (hin μ hμ))) (hφ.diff.analyticAt (isOpen_ball.mem_nhds hμ))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hμ) hφ.per) (hu0 μ hμ)] at h1
    change ‖deriv v μ * (v μ - ε ^ 2) ^ 2‖ * _ ≤ _ at h1
    rw [(hW μ hμ).deriv]
    have e : 3 * (v μ - ε ^ 2) ^ 2 * deriv v μ = 3 * (deriv v μ * (v μ - ε ^ 2) ^ 2) := by ring
    rw [e, norm_mul, le_div_iff₀ hr]
    set X := ‖deriv v μ * (v μ - ε ^ 2) ^ 2‖
    have hX : 0 ≤ X := norm_nonneg _
    have h4 : 3 / 4 * r ^ 2 ≤ r ^ 2 - ‖μ - a‖ ^ 2 := by nlinarith [norm_nonneg (μ - a)]
    have h5 : X * (3 / 4 * r ^ 2) ≤ 4 * r := le_trans (by gcongr) h1
    have h6 : r * (3 * X * r) ≤ r * 16 := by nlinarith
    rw [Complex.norm_ofNat]
    exact le_of_mul_le_mul_left h6 hr
  have h1 := (convex_ball b s).norm_image_sub_le_of_norm_deriv_le (fun μ hμ => (hW μ hμ).differentiableAt) hWb hbb hμ₁
  have h2 : ‖W μ₁ - W b‖ ≤ (ε ^ 2 * d / 2) ^ 3 / 2 := by
    refine h1.trans ?_
    rw [mem_ball_iff_norm] at hμ₁
    calc _ ≤ 16 / r * s := by gcongr
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
  have hεn : ‖(ε : ℂ) ^ 2‖ = ε ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hvn : ∀ μ ∈ ball b s, ‖v μ - ε ^ 2‖ * ‖u μ‖ = ε ^ 2 * ‖u μ - 1‖ := fun μ hμ => by
    have h3 := hu0 μ hμ
    rw [← norm_mul, ← hεn, ← norm_mul, ← norm_neg]
    congr 1; simp only [v]; field_simp; ring
  have h3 : ε ^ 2 * d / 2 ≤ ‖v b - ε ^ 2‖ := by
    have h4 := hvn b hbb
    have h5 := hε.trans_le (hul b hbb)
    refine le_of_mul_le_mul_right ?_ h5
    rw [h4]
    have h6 : d / 2 * ‖u b‖ ≤ ‖u b - 1‖ := by
      have h7 := norm_sub_norm_le (u b) 1
      rw [norm_one] at h7
      by_cases h8 : ‖u b‖ ≤ 2
      · have : d / 2 * ‖u b‖ ≤ d / 2 * 2 := by gcongr
        change d ≤ ‖u b - 1‖ at h0
        linarith
      · push Not at h8
        have : d / 2 * ‖u b‖ ≤ 1 / 2 * ‖u b‖ := by gcongr
        linarith
    calc _ = ε ^ 2 * (d / 2 * ‖u b‖) := by ring
      _ ≤ _ := by gcongr
  have h4 : (ε ^ 2 * d / 2) ^ 3 ≤ ‖W b‖ := by simp only [W, norm_pow]; gcongr
  have h5 : (ε ^ 2 * d / 4) ^ 3 ≤ ‖v μ₁ - ε ^ 2‖ ^ 3 := by
    have h6 := norm_sub_norm_le (W b) (W μ₁)
    rw [norm_sub_rev] at h6
    have h7 : ‖W μ₁‖ = ‖v μ₁ - ε ^ 2‖ ^ 3 := norm_pow _ _
    rw [← h7]
    have h8 : (ε ^ 2 * d / 4) ^ 3 ≤ (ε ^ 2 * d / 2) ^ 3 / 2 := by
      have : 0 < (ε ^ 2 * d) ^ 3 := by positivity
      nlinarith
    linarith
  have h6 := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h5
  have h7 := hvn μ₁ hμ₁
  have h8 : ε ^ 2 * (ε * d / 4) ≤ ε ^ 2 * ‖u μ₁ - 1‖ := by
    rw [← h7]
    calc _ = ε ^ 2 * d / 4 * ε := by ring
      _ ≤ _ := mul_le_mul h6 (hul μ₁ hμ₁) hε.le (norm_nonneg _)
  exact le_of_mul_le_mul_left h8 (by positivity)


lemma m_eq_actual (n:ℕ)(c z:ℂ):m n c z=cycleMultiplier Deg.d c z n:=by
  unfold m f
  exact deriv_iterate_eq_cycleMultiplier _ _ _ _
end GeneralMultibrot.UnboundedAreaMultiplierSpeed
