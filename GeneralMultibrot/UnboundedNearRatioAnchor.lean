/-
Private GeneralMultibrot research development.
Adapted from Kaarel Kurik MLC/NearRatio.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Apache-2.0. Prop. 15.3 for an arbitrary normalized positive radial
anchor r<1, in particular r=(1−ε)^(1/(d−1)).
-/
module
public import GeneralMultibrot.ElementarySchottkyConsequences

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedNearRatioAnchor
open ElementarySchottkyConsequences
set_option maxHeartbeats 1500000
theorem prop_15_3_radial_anchor (hS : Schottky) (C₀ ε r : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hr : 0≤r) (hr1 : r<1) : ∃ C : ℝ, 0 < C ∧
    ∀ (n k h : ℕ) (ω w : ℤ → ℂ → ℂ), 0 < k → (n : ℤ) ∣ k * h → (∀ i, w (i + n) = w i) →
      (∀ i, DifferentiableOn ℂ (ω i) (ball 0 1)) →
      (∀ i j, ∀ μ ∈ ball (0 : ℂ) 1, ¬ (n : ℤ) ∣ j - i → ω j μ ≠ ω i μ) →
      (∀ i, ∀ s : ℂ, s.re < Real.log (2 * ε) → DifferentiableAt ℂ (w i) s) →
      (∀ i j, ∀ s : ℂ, s.re < Real.log (2 * ε) → ¬ (n : ℤ) ∣ j - i → w j s ≠ w i s) →
      (∀ i, ∀ s : ℂ, s.re < Real.log (2 * ε) → w i (s + 2 * π * I) = w (i + h) s) →
      (∀ i, w i (Real.log ε + π * I) = ω i (r:ℂ)) →
      (∀ i j, ¬ (n : ℤ) ∣ j - i → ‖ω (i + h) 0 - ω i 0‖ ≤ C₀ * ‖ω j 0 - ω i 0‖) →
      (∀ i j, ¬ (n : ℤ) ∣ j - i → ∃ l, Tendsto (fun s => (w (i + h) s - w i s) / (w j s - w i s))
        (comap re atBot) (𝓝 l)) →
      ∀ i j, ∀ s : ℂ, s.re ≤ Real.log ε → ¬ (n : ℤ) ∣ j - i →
        ‖w (i + h) s - w i s‖ ≤ C * ‖w j s - w i s‖ := by
  have hpi := Real.pi_pos
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : Real.log (2 * ε) = Real.log ε + Real.log 2 := by
    rw [Real.log_mul (by norm_num) hε.ne', add_comm]
  obtain ⟨S₁, H₁⟩ := hS.along C₀ (1-r) 1 (by linarith)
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
    have hQ : q a (Real.log ε + π * I) = Q (r:ℂ) := by simp only [q, Q]; rw [hglue, hglue, hglue]
    rw [hQ]
    have h0 := norm_pos_iff.2 (sub_ne_zero.2 (hωne _ _ 0 (mem_ball_self one_pos) (hij' a)))
    refine H₁ Q 0 (r:ℂ) ?_ (fun x hx => ?_) ?_
    · rw [sub_zero,norm_real,Real.norm_of_nonneg hr];linarith
    · have hx' : ‖x‖≤r := by
        obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (segment_eq_image' ℝ (0 : ℂ) (r:ℂ)) ▸ hx
        simp only [zero_add, sub_zero]
        rw [norm_smul,Real.norm_of_nonneg hu0,norm_real,Real.norm_of_nonneg hr]
        exact mul_le_of_le_one_left hr hu1
      have hsub : ball x (1-r) ⊆ ball (0 : ℂ) 1 := fun z hz => by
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



end GeneralMultibrot.UnboundedNearRatioAnchor
