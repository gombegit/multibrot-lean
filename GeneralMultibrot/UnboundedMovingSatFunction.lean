/- General-degree source SatFun with genuine inactive (co-root) sheet
markers. The same satellite excursion tests are used only at non-1
physical multipliers. All constants remain independent of k,n. -/
module
public import GeneralMultibrot.UnboundedMovingSatFunctionAux
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedMovingSatFunctionAux
namespace GeneralMultibrot.UnboundedMovingSatFunction
set_option maxHeartbeats 2500000
variable {m:ℕ}
structure SatFun (m:ℕ) (c C A x₀ : ℝ) (Z : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Z (ball 0 (1 + c))
  bdd : ∀ μ ∈ ball (0 : ℂ) (1 + c), ‖Z μ‖ ≤ C
  one : Z 1 = 0
  der : deriv Z 1 = -1
  pos : ∀ μ ∈ ball (0 : ℂ) 1, 0 < (Z μ).re
  inactive : ∀ η:ℂ,‖η‖=1→η^m=1→η≠1→deriv Z η=0
  sat : ∀ (r : ℕ) (η : ℂ), 2 ≤ r → IsPrimitiveRoot η r → η^m≠1 → ∀ x : ℝ, 0 < x → x ≤ x₀ →
    ∃ δ : ℂ, ‖δ‖ ≤ A * x ^ 2 ∧ 0 ≤ (Z (η * exp ((x + δ) / r ^ 2))).re

/-- Taylor expansions of `Z` in the coordinate `t`, `μ = ζ e^t`, about the points of the circle. -/
lemma SatFun.expand {c C A x₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ K ∧
    ∀ Z, SatFun m c C A x₀ Z → ∀ ζ : ℂ, ‖ζ‖ = 1 → ∃ D b : ℂ, ‖D‖ ≤ K ∧ ‖b‖ ≤ K ∧ (ζ = 1 → D = -1) ∧ (ζ^m=1→ζ≠1→D=0) ∧
      (∀ t : ℂ, ‖t‖ < ρ → ‖Z (ζ * exp t) - (Z ζ + D * t)‖ ≤ K * ‖t‖ ^ 2) ∧
      ∀ t : ℂ, ‖t‖ < ρ → ‖Z (ζ * exp t) - (Z ζ + D * t + b * t ^ 2)‖ ≤ K * ‖t‖ ^ 3 := by
  have hl : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  set ρ := min (Real.log (1 + c)) 1
  have hρ : 0 < ρ := lt_min hl one_pos
  obtain ⟨K, hK, hT⟩ := taylor hρ hC
  refine ⟨ρ, K, hρ, min_le_right _ _, hK, fun Z hZ ζ hζ => ?_⟩
  have hm : ∀ t ∈ ball (0 : ℂ) ρ, ζ * exp t ∈ ball (0 : ℂ) (1 + c) := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, hζ, one_mul, Complex.norm_exp, ← Real.lt_log_iff_exp_lt (by linarith)]
    exact (re_le_norm t).trans_lt (ht.trans_le (min_le_left _ _))
  obtain ⟨b, h1, h2, h3, h4⟩ := hT (fun t => Z (ζ * exp t))
    (hZ.diff.comp (by fun_prop) hm) (fun t ht => hZ.bdd _ (hm t ht))
  simp only [exp_zero, mul_one] at h3 h4
  refine ⟨_, b, h1, h2, ?_, ?_, fun t ht => h3 t (by simpa using ht), fun t ht => h4 t (by simpa using ht)⟩
  · rintro rfl
    have hd : HasDerivAt Z (-1) (1 * exp 0) := by
      rw [exp_zero, mul_one, ← hZ.der]
      exact (hZ.diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using hc))).hasDerivAt
    have := (hd.comp (0 : ℂ) ((hasDerivAt_exp 0).const_mul 1)).deriv
    simpa [Function.comp_def] using this
  · intro hζP hζne
    have hd:HasDerivAt Z 0 (ζ*exp 0):=by
      rw [exp_zero,mul_one,←hZ.inactive ζ hζ hζP hζne]
      exact (hZ.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))).hasDerivAt
    simpa [Function.comp_def] using (hd.comp (0:ℂ) ((hasDerivAt_exp 0).const_mul ζ)).deriv

lemma half_le_one_sub_exp {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : v / 2 ≤ 1 - Real.exp (-v) := by
  have h2 := Real.add_one_le_exp v
  have h3 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-v)
  nlinarith

/-- A lower bound at the center, and with it at the points `ζ e^{-v}` (Harnack). -/
lemma SatFun.inner {c C A x₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ Z, SatFun m c C A x₀ Z →
    p₀ ≤ (Z 0).re ∧ ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ v : ℝ, 0 < v → v ≤ 1 → p₀ * v / 4 ≤ (Z (ζ * exp (-v : ℝ))).re := by
  obtain ⟨ρ, K, hρ, hρ1, hK, H⟩ := SatFun.expand (A := A) (x₀ := x₀) hc hC
  set v := ρ / (2 * K)
  have hK0 : 0 < K := by linarith
  have hv : 0 < v := by positivity
  have hvρ : v < ρ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hvK : K * v = ρ / 2 := by simp only [v]; field_simp
  have hZd : ∀ Z, SatFun m c C A x₀ Z → DifferentiableOn ℂ Z (ball 0 1) := fun Z hZ =>
    hZ.diff.mono (ball_subset_ball (by linarith))
  have hn : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w : ℝ, ‖ζ * exp (-w : ℝ)‖ = Real.exp (-w) := fun ζ hζ w => by
    rw [norm_mul, hζ, one_mul, Complex.norm_exp, ofReal_re]
  have key : ∀ Z, SatFun m c C A x₀ Z → v ^ 2 / 8 ≤ (Z 0).re := fun Z hZ => by
    obtain ⟨D, b, -, -, hD, _, h, -⟩ := H Z hZ 1 (by simp)
    have h1 := h (-v : ℝ) (by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hv.le]; exact hvρ)
    rw [hD rfl, hZ.one, Complex.norm_real, norm_neg, Real.norm_of_nonneg hv.le] at h1
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
    simp only [sub_re, zero_add, neg_mul, one_mul, neg_re, ofReal_re] at h2
    have h3 : v / 2 ≤ (Z (exp (-v : ℝ))).re := by
      have e : K * v ^ 2 = ρ / 2 * v := by rw [← hvK]; ring
      nlinarith
    have h4 := (harnack (hZd Z hZ) hZ.pos (z := exp (-v : ℝ)) (by
      have := hn 1 (by simp) v; rw [one_mul] at this
      rw [this]; exact Real.exp_lt_one_iff.2 (by linarith))).2
    have h5 := hn 1 (by simp) v
    rw [one_mul] at h5
    rw [h5] at h4
    have h6 := half_le_one_sub_exp hv.le (hvρ.le.trans hρ1)
    have h7 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h8 := hZ.pos 0 (by simp)
    nlinarith
  refine ⟨v ^ 2 / 8, by positivity, fun Z hZ => ⟨key Z hZ, fun ζ hζ w hw hw1 => ?_⟩⟩
  have h7 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h4 := (harnack (hZd Z hZ) hZ.pos (z := ζ * exp (-w : ℝ)) (by rw [hn ζ hζ]; exact h7)).1
  have h8 := hZ.pos (ζ * exp (-w : ℝ)) (by rw [mem_ball_zero_iff, hn ζ hζ]; exact h7)
  rw [hn ζ hζ] at h4
  have h6 := half_le_one_sub_exp hw.le hw1
  have := key Z hZ
  have hp : 0 < v ^ 2 / 8 := by positivity
  nlinarith

/-- The points of the components attached to `H`, with `x` fixed. -/
lemma SatFun.sat' {c C A x₀ x : ℝ} {Z : ℂ → ℂ} (hZ : SatFun m c C A x₀ Z) (hx : 0 < x) (hx0 : x ≤ x₀)
    (hA : A * x ≤ 1 / 2) {r : ℕ} {η : ℂ} (hr : 2 ≤ r) (hη : IsPrimitiveRoot η r) (hηM:η^m≠1) :
    ∃ s : ℂ, x / (2 * r ^ 2) ≤ s.re ∧ ‖s‖ ≤ 2 * x / r ^ 2 ∧ 0 ≤ (Z (η * exp s)).re := by
  obtain ⟨δ, h1, h2⟩ := hZ.sat r η hr hη hηM x hx hx0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h3 : ‖δ‖ ≤ x / 2 := by nlinarith
  have e : ((x : ℂ) + δ) / (r : ℂ) ^ 2 = ((1 / (r : ℝ) ^ 2 : ℝ) : ℂ) * (x + δ) := by push_cast; ring
  refine ⟨_, ?_, ?_, h2⟩
  · rw [e, re_ofReal_mul, add_re, ofReal_re]
    have := (abs_le.1 (abs_re_le_norm δ)).1
    calc x / (2 * r ^ 2) = 1 / (r : ℝ) ^ 2 * (x / 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖(x : ℂ) + δ‖ ≤ 2 * x := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith
    calc _ ≤ 1 / (r : ℝ) ^ 2 * (2 * x) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **Near `ζ = 1`**: the coefficient of `τ²` in `Re Z(e^{iτ})` is at least `x / 160`, by the satellite at
`e(1/N)`; so `Re Z(e^{iτ}) ≥ (x / 320) τ²` for `|τ| ≤ 7 / N`. -/
lemma SatFun.near_one {c C A x₀ x ρ K : ℝ} {Z : ℂ → ℂ} (hZ : SatFun m c C A x₀ Z) (hx : 0 < x) (hx0 : x ≤ x₀)
    (hA : A * x ≤ 1 / 2) (hx1 : x ≤ 1) (hK : 1 ≤ K) {b : ℂ} (hb : ‖b‖ ≤ K)
    (h3 : ∀ t : ℂ, ‖t‖ < ρ → ‖Z (exp t) - (-t + b * t ^ 2)‖ ≤ K * ‖t‖ ^ 3)
    {N : ℕ} (hN2 : 2 ≤ N) (hMN:m<N) (hM:0<m) (hN : 4000 * K / x ≤ N) (hNρ : 9 / N < ρ) {τ : ℝ} (hτ : |τ| ≤ 7 / N) :
    x / 320 * τ ^ 2 ≤ (Z (exp (τ * I))).re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hK0 : 0 < K := by linarith
  have hpi := Real.pi_pos
  have hNx : 4000 * K ≤ N * x := by rwa [div_le_iff₀ hx] at hN
  have hbre := abs_le.1 (abs_re_le_norm b)
  have ha : x / 160 ≤ -b.re := by
    obtain ⟨s, s1, s2, s3⟩ := hZ.sat' hx hx0 hA hN2 (Complex.isPrimitiveRoot_exp N (by omega))
      (fun he=> (not_le_of_gt hMN) (Nat.le_of_dvd hM ((Complex.isPrimitiveRoot_exp N (by omega)).dvd_of_pow_eq_one _ he)))
    set T : ℝ := 2 * π / N
    have hT0 : 0 < T := by positivity
    have hT7 : T ≤ 7 / N := by simp only [T]; gcongr; linarith [Real.pi_lt_d2]
    have hNN : (N : ℝ) ≤ N ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    have hs' : ‖s‖ ≤ 2 / N := s2.trans (by
      rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith)
    set t : ℂ := T * I + s
    have ht : ‖t‖ ≤ 9 / N := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      calc _ ≤ 7 / (N : ℝ) + 2 / N := add_le_add hT7 hs'
        _ = _ := by ring
    have e : exp (2 * π * I / N) * exp s = exp t := by
      rw [← exp_add]; congr 1; simp only [t, T]; push_cast; ring
    rw [e] at s3
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h3 t (ht.trans_lt hNρ)))).2
    have et : b * t ^ 2 = -((T ^ 2 : ℝ) : ℂ) * b + b * (2 * T * I * s + s ^ 2) := by
      simp only [t]; push_cast; ring_nf; rw [I_sq]; ring
    have h5 : ‖b * (2 * T * I * s + s ^ 2)‖ ≤ K * (2 * T * ‖s‖ + ‖s‖ ^ 2) := by
      rw [norm_mul]; gcongr
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp [abs_of_pos hT0]
    have h6 := (abs_le.1 ((abs_re_le_norm _).trans h5)).2
    have h7 : t.re = s.re := by simp [t]
    rw [et] at h4
    simp only [sub_re, add_re, neg_re, h7, ← ofReal_neg, re_ofReal_mul] at h4
    -- multiply by `N²`
    have m1 : N ^ 2 * (K * (2 * T * ‖s‖ + ‖s‖ ^ 2)) ≤ K * (32 / N) := by
      calc _ ≤ (N : ℝ) ^ 2 * (K * (2 * (7 / N) * (2 * x / N ^ 2) + 2 / N * (2 * x / N ^ 2))) := by
            rw [sq ‖s‖]; gcongr
        _ = K * (32 / N) * x := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hx1
    have m2 : N ^ 2 * (K * ‖t‖ ^ 3) ≤ K * (729 / N) := by
      calc _ ≤ (N : ℝ) ^ 2 * (K * (9 / N) ^ 3) := by gcongr
        _ = _ := by field_simp; ring
    have m3 : (N : ℝ) ^ 2 * T ^ 2 = 4 * π ^ 2 := by simp only [T]; field_simp; ring
    have m4 : x / 2 ≤ (N : ℝ) ^ 2 * s.re := by
      calc x / 2 = (N : ℝ) ^ 2 * (x / (2 * N ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    have m5 : K * (761 / N) ≤ x / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
    have m5' : K * (32 / N) + K * (729 / N) = K * (761 / N) := by ring
    have m6 : (0 : ℝ) ≤ N ^ 2 * (-s.re + (-T ^ 2 * b.re + K * (2 * T * ‖s‖ + ‖s‖ ^ 2)) + K * ‖t‖ ^ 3) := by
      apply mul_nonneg (by positivity); linarith
    have m7 : x / 4 ≤ 4 * π ^ 2 * (-b.re) := by rw [← m3]; linarith
    have hb0 : 0 < -b.re := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * π ^ 2) hc
      linarith
    have hpi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have m8 : 4 * π ^ 2 * (-b.re) ≤ 40 * (-b.re) := by gcongr; linarith
    linarith
  have ht : ‖(τ : ℂ) * I‖ = |τ| := by simp
  have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h3 (τ * I) (by
    rw [ht]; refine (hτ.trans ?_).trans_lt hNρ; gcongr; norm_num)))).1
  have et : b * (τ * I) ^ 2 = ((-τ ^ 2 : ℝ) : ℂ) * b := by
    rw [mul_pow, I_sq]; push_cast; ring
  rw [ht, et] at h4
  simp only [sub_re, add_re, neg_re, re_ofReal_mul, I_re, mul_zero, neg_zero, zero_add] at h4
  have h5 : K * |τ| ≤ x / 320 := by
    calc K * |τ| ≤ K * (7 / N) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have h6 : K * |τ| ^ 3 ≤ x / 320 * τ ^ 2 := by
    rw [← sq_abs τ]
    calc _ = K * |τ| * |τ| ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg τ)]

set_option maxHeartbeats 800000 in
/-- **Away from `1`**: the contradiction of the paper, with Hopf's lemma and the tangential derivative made explicit. -/
lemma SatFun.far {c C A x₀ x ρ K p₀ : ℝ} {Z : ℂ → ℂ} (hZ : SatFun m c C A x₀ Z) (hx : 0 < x) (hx0 : x ≤ x₀)
    (hA : A * x ≤ 1 / 2) (hx1 : x ≤ 1) (hK : 1 ≤ K) (hp₀ : 0 < p₀) (hxρ : x ≤ ρ / 4)
    (hxp : 512 * K * x ≤ p₀) {ζ D : ℂ}
    (hin : ∀ v : ℝ, 0 < v → v ≤ 1 → p₀ * v / 4 ≤ (Z (ζ * exp (-v : ℝ))).re)
    (h2 : ∀ t : ℂ, ‖t‖ < ρ → ‖Z (ζ * exp t) - (Z ζ + D * t)‖ ≤ K * ‖t‖ ^ 2)
    (hcirc : ∀ τ : ℝ, 0 ≤ (Z (ζ * exp (τ * I))).re)
    {N : ℕ} (hN : 6400 * K / (p₀ * x) ≤ N) (hNρ : 28 / N < ρ)
    {v τ' : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hvρ : v < ρ) (hvK : K * v ≤ p₀ / 16) (hτ' : 0 < τ') (hτρ : τ' < ρ)
    (hτK : K * τ' ≤ p₀ * x / 2304)
    (q1 : (Z ζ).re ≤ p₀ * v / 16) (q2 : N ^ 2 * (Z ζ).re ≤ p₀ * x / 128) (q3 : (Z ζ).re ≤ τ' * (p₀ * x / 2304))
    {r : ℕ} {η : ℂ} {τ : ℝ} (hr : 2 ≤ r) (hrN : r ≤ N) (hη : IsPrimitiveRoot η r) (he : η = ζ * exp (τ * I))
    (hτ : |τ| ≤ 7 / (N * r)) (hηM:η^m≠1) : False := by
  have hK0 : 0 < K := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hN0 : (0 : ℝ) < N := hr0.trans_le hrN'
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hN1 : (1 : ℝ) ≤ N := hr1.trans hrN'
  set p := (Z ζ).re
  have hp : 0 ≤ p := by simpa using hcirc 0
  -- Hopf
  have hR : D.re ≤ -(p₀ / 8) := by
    have hn : ‖((-v : ℝ) : ℂ)‖ = v := by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hv.le]
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h2 (-v : ℝ) (by rw [hn]; exact hvρ)))).2
    rw [hn, mul_comm D] at h4
    simp only [sub_re, add_re, re_ofReal_mul] at h4
    have h5 := hin v hv hv1
    have h6 : v * D.re ≤ v * -(p₀ / 8) := by nlinarith
    exact le_of_mul_le_mul_left h6 hv
  -- the tangential derivative
  have hT : ∀ σ : ℝ, |σ| < ρ → 0 ≤ p - σ * D.im + K * σ ^ 2 := fun σ hσ => by
    have hn : ‖(σ : ℂ) * I‖ = |σ| := by simp
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h2 (σ * I) (by rw [hn]; exact hσ)))).2
    have e : (D * (σ * I)).re = -(σ * D.im) := by simp [mul_comm]
    rw [hn, sq_abs] at h4
    simp only [sub_re, add_re, e] at h4
    linarith [hcirc σ]
  have hI : |D.im| ≤ p₀ * x / 1152 := by
    have a1 := hT τ' (by rwa [abs_of_pos hτ'])
    have a2 := hT (-τ') (by rwa [abs_neg, abs_of_pos hτ'])
    have a3 : K * τ' ^ 2 ≤ τ' * (p₀ * x / 2304) := by
      calc _ = τ' * (K * τ') := by ring
        _ ≤ _ := by gcongr
    have a4 : (-τ') ^ 2 = τ' ^ 2 := by ring
    rw [a4] at a2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hτ' <;> linarith
  obtain ⟨s, s1, s2, s3⟩ := hZ.sat' hx hx0 hA hr hη hηM
  set t : ℂ := τ * I + s
  have ht : ‖t‖ ≤ |τ| + ‖s‖ := (norm_add_le _ _).trans (by simp)
  have hτN : |τ| ≤ 7 / N := hτ.trans (by gcongr; exact le_mul_of_one_le_right hN0.le hr1)
  have hsx : ‖s‖ ≤ 2 * x := s2.trans (div_le_self (by positivity) (one_le_pow₀ hr1))
  have htρ : ‖t‖ < ρ := by
    have : 7 / (N : ℝ) = 28 / N / 4 := by ring
    rw [this] at hτN
    linarith
  rw [he, mul_assoc, ← exp_add] at s3
  have h4 := (abs_le.1 ((abs_re_le_norm _).trans (h2 t htρ))).2
  have et : (D * t).re = D.re * s.re - D.im * (τ + s.im) := by simp [t]
  simp only [sub_re, add_re, et] at h4
  have h5 : |D.im * (τ + s.im)| ≤ p₀ * x / 1152 * (|τ| + ‖s‖) := by
    rw [abs_mul]; gcongr
    exact (abs_add_le _ _).trans (by gcongr; exact abs_im_le_norm s)
  have h6 := (abs_le.1 h5).1
  have hsre : 0 ≤ s.re := le_trans (by positivity) s1
  have h7 : D.re * s.re ≤ -(p₀ / 8) * (x / (2 * r ^ 2)) := by nlinarith
  have h8 : K * ‖t‖ ^ 2 ≤ K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2) := by
    gcongr
    have : ‖t‖ ^ 2 ≤ (|τ| + ‖s‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (|τ| - ‖s‖)]
  -- multiply by `r²`
  have m1 : (r : ℝ) ^ 2 * p ≤ p₀ * x / 128 := le_trans (by gcongr) q2
  have m2 : (r : ℝ) ^ 2 * (p₀ * x / 1152 * (|τ| + ‖s‖)) ≤ p₀ * x / 128 := by
    calc _ ≤ (r : ℝ) ^ 2 * (p₀ * x / 1152 * (7 / (N * r) + 2 * x / r ^ 2)) := by gcongr
      _ = p₀ * x / 1152 * (7 * (r / N) + 2 * x) := by field_simp
      _ ≤ p₀ * x / 1152 * (7 * 1 + 2 * 1) := by gcongr; exact (div_le_one hN0).2 hrN'
      _ = _ := by ring
  have m3 : (r : ℝ) ^ 2 * (-(p₀ / 8) * (x / (2 * r ^ 2))) = -(p₀ * x / 16) := by field_simp; ring
  have m4 : (r : ℝ) ^ 2 * (K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2)) ≤ K * (98 / N) + 8 * K * x ^ 2 := by
    calc _ ≤ (r : ℝ) ^ 2 * (K * (2 * (7 / (N * r)) ^ 2 + 2 * (2 * x / r ^ 2) ^ 2)) := by gcongr
      _ = K * (98 / N ^ 2) + 8 * K * x ^ 2 * (1 / r ^ 2) := by field_simp; ring
      _ ≤ K * (98 / N) + 8 * K * x ^ 2 * 1 := by
          gcongr
          · nlinarith
          · exact (div_le_one (by positivity)).2 (one_le_pow₀ hr1)
      _ = _ := by ring
  have m5 : K * (98 / N) ≤ p₀ * x / 64 := by
    rw [div_le_iff₀ (by positivity)] at hN
    rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have m6 : (0 : ℝ) ≤ r ^ 2 * (p + -(p₀ / 8) * (x / (2 * r ^ 2)) + p₀ * x / 1152 * (|τ| + ‖s‖)
      + K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2)) := by
    apply mul_nonneg (by positivity); linarith
  have hpx : 0 < p₀ * x := by positivity
  have m7 : 8 * K * x ^ 2 ≤ p₀ * x / 64 := by
    calc 8 * K * x ^ 2 = 512 * K * x * x / 64 := by ring
      _ ≤ _ := by gcongr
  have m8 : (r : ℝ) ^ 2 * (p + -(p₀ / 8) * (x / (2 * r ^ 2)) + p₀ * x / 1152 * (|τ| + ‖s‖)
      + K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2)) = r ^ 2 * p + r ^ 2 * (-(p₀ / 8) * (x / (2 * r ^ 2)))
      + r ^ 2 * (p₀ * x / 1152 * (|τ| + ‖s‖)) + r ^ 2 * (K * (2 * |τ| ^ 2 + 2 * ‖s‖ ^ 2)) := by ring
  rw [m8] at m6
  linarith


end GeneralMultibrot.UnboundedMovingSatFunction
