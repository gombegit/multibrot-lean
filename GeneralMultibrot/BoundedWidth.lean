/-
Private GeneralMultibrot research development.
Scalar arguments independently proved here. Apache-2.0 reference: Kaarel Kurik,
mandelbrot-mlc commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/WzD.lean (degree-two wave assembly), and notes-review/DL-bridge.md.
The present statements allow every natural degree d ≥ 2; no claim about
the geometric hypotheses is made by these scalar lemmas.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GeneralMultibrot.BoundedWidth

/-- Numerical series inequality after normalizing the reference rectangle
    area to 1. The length-area inequality itself is an explicit input. -/
theorem normalized_series_lower {C η : ℝ}
    (hC : 0 ≤ C) (hη0 : 0 < η) (hη : η < 1 / 4)
    (hLA : ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
      (1 - η) * (1 + h)^2 ≤ 1 + 4 * h * Real.sqrt (h * C) + h^2 * C) :
    1 / (100 * η) ≤ C := by
  by_cases hbig : 1 / 32 ≤ C
  · have hCp : 0 < C := by linarith
    let h : ℝ := 1 / (64 * C)
    have hh0 : 0 < h := by dsimp [h]; positivity
    have hh1 : h ≤ 1 / 2 := by
      dsimp [h]
      apply (div_le_iff₀ (by positivity : 0 < 64 * C)).2
      linarith
    have hhC : h * C = 1 / 64 := by
      dsimp [h]
      field_simp [hCp.ne']
    have hs : Real.sqrt (h * C) = 1 / 8 := by
      rw [hhC, show (1 : ℝ) / 64 = (1 / 8)^2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsC : h^2 * C = h / 64 := by
      calc
        h^2 * C = h * (h * C) := by ring
        _ = h / 64 := by rw [hhC]; ring
    have H := hLA h hh0 hh1
    rw [hs, hsC] at H
    have hineq1 : (95 / 64 : ℝ) * h ≤ η * (1 + h)^2 := by
      nlinarith [sq_nonneg h]
    have hsquare : (1 + h)^2 ≤ 9 / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh1)
        (by linarith : 0 ≤ h + 5 / 2)]
    have hineq2 : (95 / 64 : ℝ) * h ≤ (9 / 4) * η := by
      calc
        (95 / 64 : ℝ) * h ≤ η * (1 + h)^2 := hineq1
        _ ≤ η * (9 / 4) := mul_le_mul_of_nonneg_left hsquare hη0.le
        _ = (9 / 4) * η := by ring
    have H' := mul_le_mul_of_nonneg_right hineq2 hC
    have he : (95 / 64 : ℝ) * h * C = 95 / 4096 := by
      rw [mul_assoc, hhC]
      norm_num
    rw [he] at H'
    apply (div_le_iff₀ (by positivity : 0 < 100 * η)).2
    nlinarith [H']
  · have hsmall : C < 1 / 32 := lt_of_not_ge hbig
    have hs : Real.sqrt ((1 / 2) * C) ≤ 1 / 8 := by
      calc
        Real.sqrt ((1 / 2) * C) ≤ Real.sqrt ((1 : ℝ) / 64) :=
          Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 8 := by
          rw [show (1 : ℝ) / 64 = (1 / 8)^2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
    have H := hLA (1 / 2) (by norm_num) le_rfl
    exfalso
    nlinarith [hs, H]

/-- Numerical descendant of the overlap-safe series estimate. The
    displayed length-area inequality is supplied, rather than asserted
    for arbitrary path families. -/
theorem area_series_lower {K A δ : ℝ}
    (hK : 0 < K) (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ : δ < 1 / 8)
    (hLA : ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
      (1 - 2 * δ) * K * (1 + h)^2 ≤
      K + 4 * h * Real.sqrt (h * K * A) + h^2 * A) :
    K / (200 * δ) ≤ A := by
  let C := A / K
  have hC : 0 ≤ C := div_nonneg hA hK.le
  have hAC : A = K * C := by
    dsimp [C]
    field_simp [hK.ne']
  have hnorm : ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
      (1 - 2 * δ) * (1 + h)^2 ≤
        1 + 4 * h * Real.sqrt (h * C) + h^2 * C := by
    intro h hh0 hh1
    have H := hLA h hh0 hh1
    have hrad : h * K * A = K^2 * (h * C) := by
      rw [hAC]
      ring
    have hs : Real.sqrt (h * K * A) = K * Real.sqrt (h * C) := by
      rw [hrad, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
    rw [hs, hAC] at H
    refine le_of_mul_le_mul_left ?_ hK
    calc
      K * ((1 - 2 * δ) * (1 + h)^2) =
          (1 - 2 * δ) * K * (1 + h)^2 := by ring
      _ ≤ K + 4 * h * (K * Real.sqrt (h * C)) + h^2 * (K * C) := H
      _ = K * (1 + 4 * h * Real.sqrt (h * C) + h^2 * C) := by ring
  have Hb := normalized_series_lower hC (by linarith : 0 < 2 * δ)
    (by linarith : 2 * δ < 1 / 4) hnorm
  calc
    K / (200 * δ) = K * (1 / (100 * (2 * δ))) := by
      field_simp [hδ0.ne']
      ring
    _ ≤ K * C := mul_le_mul_of_nonneg_left Hb hK.le
    _ = A := hAC.symm

/-- Assembly of the two scalar wave estimates: overlap-safe series lower
    bound and the sum of upper bounds for escaping, side-crossing, and
    inter-component paths. -/
theorem wave_amplification {R W A δ wp wj wn : ℝ}
    (hR : 1 ≤ R) (hA : 0 < A) (hδ : 0 < δ)
    (hLower : R / (200 * δ) ≤ W)
    (hUpper : W ≤ A * (max (wp + wj) wn + 1)) :
    (1 / (200 * A * δ) - 1) * R ≤ max (wp + wj) wn := by
  have he : A * ((1 / (200 * A * δ)) * R) = R / (200 * δ) := by
    field_simp [hA.ne', hδ.ne']
  have hstep : (1 / (200 * A * δ)) * R ≤ max (wp + wj) wn + 1 := by
    refine le_of_mul_le_mul_left ?_ hA
    rw [he]
    exact hLower.trans hUpper
  linarith

/-- The amplification factor can dominate any prescribed positive growth
    factor, uniformly in the level n. The degree is explicit. -/
theorem choose_loss {d : ℕ} (hd : 2 ≤ d) {A gain : ℝ}
    (hA : 0 < A) (hg : 0 < gain) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      8 * (d : ℝ) * gain ≤ 1 / (200 * A * δ) - 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let T : ℝ := 1 + 8 * (d : ℝ) * gain
  have hT : 0 < T := by dsimp [T]; positivity
  have hden : 0 < 400 * A * T := by positivity
  let δ : ℝ := min (1 / 16) (1 / (400 * A * T))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 8 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs : δ ≤ 1 / (400 * A * T) := min_le_right _ _
  have hprod : δ * (400 * A * T) ≤ 1 := (le_div_iff₀ hden).1 hs
  have hprod' : T * (200 * A * δ) ≤ 1 := by
    calc
      T * (200 * A * δ) = δ * (400 * A * T) / 2 := by ring
      _ ≤ 1 := by linarith
  have hT' : T ≤ 1 / (200 * A * δ) :=
    (le_div_iff₀ (by positivity : 0 < 200 * A * δ)).2 hprod'
  refine ⟨δ, hδ0, hδ1, ?_⟩
  dsimp [T] at hT'
  linarith

/-- The actual AL rectangle gain uses w/(8d), rather than the binary
    specialization. Here both the rectangle lower bound and the wave
    bounds are hypotheses. -/
theorem gain_from_rectangle {d : ℕ} (hd : 2 ≤ d)
    {w R W A δ gain wp wj wn : ℝ}
    (hR : 1 ≤ R) (hA : 0 < A) (hδ : 0 < δ) (hg : 0 ≤ gain)
    (hfactor : 8 * (d : ℝ) * gain ≤ 1 / (200 * A * δ) - 1)
    (hAL : w / (8 * (d : ℝ)) ≤ R)
    (hLower : R / (200 * δ) ≤ W)
    (hUpper : W ≤ A * (max (wp + wj) wn + 1)) :
    gain * w ≤ max (wp + wj) wn := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hcoef : 0 ≤ 8 * (d : ℝ) * gain := by positivity
  have he : (8 * (d : ℝ) * gain) * (w / (8 * (d : ℝ))) = gain * w := by
    field_simp [hd'.ne']
  calc
    gain * w = (8 * (d : ℝ) * gain) * (w / (8 * (d : ℝ))) := he.symm
    _ ≤ (8 * (d : ℝ) * gain) * R := mul_le_mul_of_nonneg_left hAL hcoef
    _ ≤ (1 / (200 * A * δ) - 1) * R := mul_le_mul_of_nonneg_right hfactor (by linarith)
    _ ≤ max (wp + wj) wn := wave_amplification hR hA hδ hLower hUpper

/-- Every finite initial portion of a real sequence has a record. -/
theorem finite_record (w : ℕ → ℝ) (n : ℕ) :
    ∃ k : ℕ, k ≤ n ∧ ∀ i : ℕ, i ≤ n → w i ≤ w k := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ n ih =>
    obtain ⟨k, hk, hrec⟩ := ih
    by_cases h : w (n + 1) ≤ w k
    · refine ⟨k, by omega, fun i hi => ?_⟩
      by_cases hn : i ≤ n
      · exact hrec i hn
      · have : i = n + 1 := by omega
        subst i
        exact h
    · have h' : w k ≤ w (n + 1) := le_of_lt (lt_of_not_ge h)
      refine ⟨n + 1, le_rfl, fun i hi => ?_⟩
      by_cases hn : i ≤ n
      · exact (hrec i hn).trans h'
      · have : i = n + 1 := by omega
        subst i
        exact le_rfl

/-- A sufficiently large record cannot be amplified backward: the sum of
    the two older widths is at most twice the record. It must amplify
    forward, becoming the next record. -/
theorem next_record {w : ℕ → ℝ} {K gain : ℝ} {depth n : ℕ}
    (hK : 0 < K) (hg : 2 < gain)
    (hnK : K ≤ w n) (hrec : ∀ i : ℕ, i ≤ n → w i ≤ w n)
    (hamp : gain * w n ≤ max (w (n - 1) + w (n - depth)) (w (n + 1))) :
    gain * w n ≤ w (n + 1) ∧ K ≤ w (n + 1) ∧
      ∀ i : ℕ, i ≤ n + 1 → w i ≤ w (n + 1) := by
  have hpos : 0 < w n := hK.trans_le hnK
  have hleft : w (n - 1) + w (n - depth) < gain * w n := by
    calc
      w (n - 1) + w (n - depth) ≤ 2 * w n := by
        linarith [hrec (n - 1) (Nat.sub_le _ _), hrec (n - depth) (Nat.sub_le _ _)]
      _ < gain * w n := mul_lt_mul_of_pos_right hg hpos
  have hnext : gain * w n ≤ w (n + 1) := by
    by_contra! h
    exact (not_lt_of_ge hamp) (max_lt_iff.mpr ⟨hleft, h⟩)
  have hinc : w n ≤ w (n + 1) := by
    calc
      w n = 1 * w n := by ring
      _ ≤ gain * w n := mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ ≤ w (n + 1) := hnext
  refine ⟨hnext, hnK.trans hinc, fun i hi => ?_⟩
  by_cases hn : i ≤ n
  · exact (hrec i hn).trans hinc
  · have : i = n + 1 := by omega
    subst i
    exact le_rfl

/-- Degree-neutral record contradiction. The eventual growth input is
    a uniform-in-level exponential upper bound; the amplification
    hypothesis is only required at sufficiently large record indices.
    The integer subtraction is the truncated depth cut. -/
theorem bounded_by_record {w : ℕ → ℝ} {K gain B Δ : ℝ} {depth : ℕ}
    (hK : 0 < K) (hzero : w 0 < K)
    (hg : 2 < gain) (hΔ : 0 < Δ) (hgΔ : Δ < gain) (_hB : 0 < B)
    (hGR : ∀ n : ℕ, w n ≤ B * Δ^n)
    (hamp : ∀ n : ℕ, 0 < n → K ≤ w n →
      (∀ i : ℕ, i ≤ n → w i ≤ w n) →
      gain * w n ≤ max (w (n - 1) + w (n - depth)) (w (n + 1))) :
    ∀ n : ℕ, w n < K := by
  intro n
  by_contra! hn
  obtain ⟨k, hk, hrec⟩ := finite_record w n
  have hkK : K ≤ w k := hn.trans (hrec n le_rfl)
  have hkr : ∀ i : ℕ, i ≤ k → w i ≤ w k := fun i hi => hrec i (hi.trans hk)
  have hgp : 0 < gain := by linarith
  have hgrowth : ∀ t : ℕ, gain^t * w k ≤ w (k + t) ∧
      K ≤ w (k + t) ∧ ∀ i : ℕ, i ≤ k + t → w i ≤ w (k + t) := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero, one_mul, Nat.add_zero]
      exact ⟨le_rfl, hkK, hkr⟩
    | succ t ih =>
      have hpos : 0 < k + t := by
        by_contra! he
        have hk0 : k + t = 0 := by omega
        rw [hk0] at ih
        exact (not_le_of_gt hzero) ih.2.1
      obtain ⟨hnext, hKnext, hrecnext⟩ :=
        next_record hK hg ih.2.1 ih.2.2 (hamp _ hpos ih.2.1 ih.2.2)
      refine ⟨?_, hKnext, hrecnext⟩
      calc
        gain^(t + 1) * w k = gain * (gain^t * w k) := by rw [pow_succ]; ring
        _ ≤ gain * w (k + t) := mul_le_mul_of_nonneg_left ih.1 hgp.le
        _ ≤ w (k + (t + 1)) := hnext
  have hwkp : 0 < w k := hK.trans_le hkK
  have hratio : 1 < gain / Δ := (one_lt_div hΔ).2 hgΔ
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (B * Δ^k / w k) hratio
  have ht' : B * Δ^k < (gain / Δ)^t * w k := (div_lt_iff₀ hwkp).1 ht
  have ht'' := mul_lt_mul_of_pos_right ht' (pow_pos hΔ t)
  have hleft : B * Δ^k * Δ^t = B * Δ^(k+t) := by rw [pow_add]; ring
  have hright : (gain / Δ)^t * w k * Δ^t = gain^t * w k := by
    rw [div_pow]
    field_simp [pow_ne_zero t hΔ.ne']
  rw [hleft, hright] at ht''
  exact (not_lt_of_ge ((hgrowth t).1.trans (hGR (k+t)))) ht''

/-- Finite-lag record envelope. Choose the scalar bound using the
exponential growth bound on the initial lag, so the geometric record
gain is only required from sufficiently late records. -/
theorem finite_lag_envelope {w : ℕ → ℝ} {K₀ gain B Δ : ℝ} {lag : ℕ}
    (hK₀ : 0 < K₀) (hB : 0 < B) (hΔ : 1 ≤ Δ)
    (hg : 2 < gain) (hgΔ : Δ < gain)
    (hGR : ∀ n : ℕ, w n ≤ B * Δ^n)
    (hamp : ∀ n : ℕ, lag ≤ n → K₀ ≤ w n →
      (∀ i : ℕ, i ≤ n → w i ≤ w n) →
      gain * w n ≤ max (w (n - 1) + w (n - lag)) (w (n + 1))) :
    ∀ n : ℕ, w n < max K₀ (B * Δ^lag + 1) := by
  let C := max K₀ (B * Δ^lag + 1)
  have hC : 0 < C := hK₀.trans_le (le_max_left _ _)
  have hzero : w 0 < C := by
    have h0 : w 0 ≤ B * Δ^lag := (hGR 0).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΔ (Nat.zero_le _)) hB.le)
    exact (show w 0 < B * Δ^lag + 1 by linarith).trans_le (le_max_right _ _)
  apply bounded_by_record (depth := lag) hC hzero hg
    (zero_lt_one.trans_le hΔ) hgΔ hB hGR
  intro n hn hCn hrec
  have hLate : lag ≤ n := by
    by_contra! h
    have hu : w n ≤ B * Δ^lag := (hGR n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΔ h.le) hB.le)
    have hlow : B * Δ^lag + 1 ≤ w n := (le_max_right _ _).trans hCn
    linarith
  exact hamp n hLate ((le_max_left _ _).trans hCn) hrec

/-- Explicit scalar input required of the geometric AL/bridge construction at
    one record: rectangle width R, family width W, and their two bounds. -/
def WaveBounds (d depth : ℕ) (A δ : ℝ) (w : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ R W : ℝ,
    6 / δ ≤ R ∧
    w n / (8 * (d : ℝ)) ≤ R ∧
    R / (200 * δ) ≤ W ∧
    W ≤ A * (max (w (n - 1) + w (n - depth)) (w (n + 1)) + 1)

/-- The final scalar bounded-width implication for a fixed degree d ≥ 2.
    A (uniform bridge constant) and B, Δ (growth constants) do not depend
    on the level. The depth cut and threshold may be chosen *after* δ,
    as in the proof of AL. This is not a theorem that actual Multibrot
    bushes satisfy these geometric inputs. -/
theorem bounded_width_from_wave (d : ℕ) (hd : 2 ≤ d) (w : ℕ → ℝ)
    {A B Δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hΔ : 0 < Δ)
    (hGR : ∀ n : ℕ, w n ≤ B * Δ^n)
    (hWave : ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
      ∃ depth : ℕ, 1 ≤ depth ∧ ∃ K₀ : ℝ,
        ∀ n : ℕ, 0 < n → K₀ ≤ w n →
          (∀ i : ℕ, i ≤ n → w i ≤ w n) → WaveBounds d depth A δ w n) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, w n < K := by
  let gain : ℝ := max 3 (Δ + 1)
  have hg : 2 < gain := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hgΔ : Δ < gain := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨δ, hδ0, hδ, hfactor⟩ := choose_loss hd hA (by linarith : 0 < gain)
  obtain ⟨depth, _, K₀, HP⟩ := hWave δ hδ0 hδ
  let K : ℝ := max 1 (max (w 0 + 1) K₀)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hzero : w 0 < K := by
    apply lt_of_lt_of_le (show w 0 < w 0 + 1 by linarith)
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hK₀ : K₀ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, bounded_by_record (depth := depth) hK hzero hg hΔ hgΔ hB hGR ?_⟩
  intro n hn hKn hrec
  obtain ⟨R, W, hR, hAL, hLower, hUpper⟩ := HP n hn (hK₀.trans hKn) hrec
  have hR' : 1 ≤ R := by
    apply le_trans _ hR
    apply (le_div_iff₀ hδ0).2
    linarith
  exact gain_from_rectangle hd hR' hA hδ0 (by linarith) hfactor hAL hLower hUpper

/-- The non-spiral return time used by the geometric bridge can be chosen
    as the least multiple of q not below 3q+10. The bound is independent
    of the absolute period. -/
theorem bounded_turn_time (q : ℕ) (hq : 0 < q) :
    ∃ s : ℕ, q ∣ s ∧ 3 * q + 10 ≤ s ∧ s < 4 * q + 10 ∧
      ∀ t : ℕ, q ∣ t → 3 * q + 10 ≤ t → s ≤ t := by
  let N := 3 * q + 10
  have hrem := Nat.mod_lt N hq
  have hdec := Nat.mod_add_div N q
  by_cases hr : N % q = 0
  · refine ⟨N, Nat.dvd_of_mod_eq_zero hr, le_rfl, ?_, ?_⟩
    · dsimp [N]
      omega
    · intro t _ ht
      exact ht
  · let s := q * (N / q + 1)
    have hs : s = q * (N / q) + q := by simp [s, Nat.mul_add]
    have hrp : 0 < N % q := Nat.pos_of_ne_zero hr
    refine ⟨s, ⟨N / q + 1, rfl⟩, ?_, ?_, ?_⟩
    · change N ≤ s
      omega
    · have hlt : s < N + q := by omega
      dsimp [N] at hlt
      omega
    · intro t hdiv ht
      obtain ⟨a, rfl⟩ := hdiv
      by_cases ha : N / q + 1 ≤ a
      · exact Nat.mul_le_mul_left q ha
      · have hb : a ≤ N / q := by omega
        have hc := Nat.mul_le_mul_left q hb
        change N ≤ q * a at ht
        omega

/-- If all relative periods are bounded by b, the local inverse-iterate
    power used by the bridge is bounded independently of the global
    period; here s is the chosen bounded-turn or spiral return time. -/
theorem local_cover_degree_bound (d b q p s : ℕ) (hd : 0 < d)
    (hq : q ≤ b) (hp : p ≤ b) (hs : s ≤ 4 * q + 10) :
    d^(s * p) ≤ d^(b * (4 * b + 10)) := by
  apply Nat.pow_le_pow_right hd
  have hs' : s ≤ 4 * b + 10 := by omega
  calc
    s * p ≤ (4 * b + 10) * b := Nat.mul_le_mul hs' hp
    _ = b * (4 * b + 10) := Nat.mul_comm _ _

end GeneralMultibrot.BoundedWidth
