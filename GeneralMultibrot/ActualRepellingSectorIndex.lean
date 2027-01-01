/-
Degree-free logarithmic repelling-petal index of actual ray tails.
Core estimates adapted from Kaarel Kurik, mandelbrot-mlc,
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/MilSF.lean
(Apache-2.0). The multiplier is now arbitrary-degree actual phaseAngle.
-/
module
public import GeneralMultibrot.ActualDynamicalRayOrder

@[expose] public section
open Set Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot.ArcOrder GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualRepellingSectorIndex
variable {v : ℂ} {L L' : ℝ→ℂ}
/-! ## The index -/

/-- the arc is in the repelling sector of index `k` near `v` -/
def Idx (a : ℂ) (q : ℕ) (L : ℝ → ℂ) (k : ℤ) : Prop := ∀ᶠ s in atBot, |q * (L s).im + arg a - 2 * π * k| < π / 2

variable {a : ℂ} {q : ℕ} {k k' : ℤ}

lemma Idx.add (h : Idx a q L k) (n : ℤ) : Idx a q (fun s => L s + (2 * π * n : ℝ) * I) (k + q * n) := by
  filter_upwards [h] with s hs
  have : (L s + (2 * π * n : ℝ) * I).im = (L s).im + 2 * π * n := by simp
  rw [this]; push_cast
  convert hs using 2; ring

lemma int_le {x y : ℤ} (h : 2 * π * x < 2 * π * y + π) : x ≤ y := by
  have h1 : (x : ℝ) < y + 1 := by nlinarith [Real.pi_pos]
  have : x < y + 1 := by exact_mod_cast h1
  omega

lemma Idx.mono (h : Idx a q L k) (h' : Idx a q L' k') (hL : Arc L) (hL' : Arc L') (hd : Dis L L') (hb : Below L L') : k ≤ k' := by
  obtain ⟨S, hS⟩ := eventually_atBot.1 (h.and h')
  obtain ⟨s, hs, t, ht, h1, h2, h3⟩ := exists_good2 hL hL' S
  have h4 := hb.good hL hL' hd h1 h2 h3
  have h5 := abs_lt.1 (hS s hs).1; have h6 := abs_lt.1 (hS t ht).2
  have h7 : (q : ℝ) * (L s).im ≤ q * (L' t).im := mul_le_mul_of_nonneg_left h4.le (Nat.cast_nonneg q)
  exact int_le (by linarith [h5.1, h6.2])

lemma Idx.unique (h : Idx a q L k) (h' : Idx a q L k') : k = k' := by
  obtain ⟨s, h1, h2⟩ := (h.and h').exists
  have h5 := abs_lt.1 h1; have h6 := abs_lt.1 h2
  exact le_antisymm (int_le (by linarith [h5.1, h6.2])) (int_le (by linarith [h5.2, h6.1]))

/-- an arc in the repelling sectors has an index -/
lemma exists_idx (ha : a ≠ 0) (hL : Continuous L) (h : ∀ᶠ s in atBot, 0 < (a * exp (L s) ^ q).re) : ∃ k, Idx a q L k := by
  obtain ⟨S, hS⟩ := eventually_atBot.1 h
  have hsl : ∀ s ∈ Iic S, a * exp (L s) ^ q ∈ slitPlane := fun s hs => Or.inl (hS s hs)
  obtain ⟨k, hk⟩ := log_unique (S := Iic S) isPreconnected_Iic ⟨S, self_mem_Iic⟩ (L := fun s => q * L s + log a) (M := fun s => log (a * exp (L s) ^ q)) (by fun_prop)
    (ContinuousOn.clog (by fun_prop) hsl) fun s hs => by rw [exp_add, exp_log ha, exp_log (slitPlane_ne_zero (hsl s hs)), ← exp_nat_mul, mul_comm]
  refine ⟨k, eventually_atBot.2 ⟨S, fun s hs => ?_⟩⟩
  have h1 := congrArg Complex.im (hk s hs)
  have h2 : (q * L s + log a).im = q * (L s).im + arg a := by simp [log_im]
  have h3 : (log (a * exp (L s) ^ q) + (2 * π * k : ℝ) * I).im = arg (a * exp (L s) ^ q) + 2 * π * k := by simp [log_im]
  simp only [h2, h3] at h1
  rw [h1, add_sub_cancel_right]
  exact abs_arg_lt_pi_div_two_iff.2 (Or.inl (hS s hs))

/-- **The map turns the index by the numerator of the multiplier.** -/
lemma idx_map {F : ℂ → ℂ} (hq : 0 < q) {b : ℕ} (hF : HasDerivAt F (phaseAngle ((b : ℝ) / q)) v) (hv : F v = v) (h : Idx a q L k) (h' : Idx a q L' k') (hL : Arc L) {d : ℝ} (he : ∀ s, exp (L' (s + d)) = F (v + exp (L s)) - v) : ∃ m : ℤ, k' = k + b + q * m := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set lam := phaseAngle ((b : ℝ) / q) with hlam
  have hlam' : lam = exp (((2 * π * (b / q) : ℝ) : ℂ) * I) := by rw [hlam, phaseAngle]
  -- the quotient tends to the multiplier
  have h0 : Tendsto (fun s => exp (L s)) atBot (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => exp_ne_zero _⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp]; exact Real.tendsto_exp_atBot.comp hL.bot
  have h1 : Tendsto (fun s => exp (L' (s + d) - L s - ((2 * π * (b / q) : ℝ) : ℂ) * I)) atBot (𝓝 1) := by
    have h2 := ((hasDerivAt_iff_tendsto_slope_zero.1 hF).comp h0).div_const lam
    rw [div_self (by rw [hlam']; exact exp_ne_zero _)] at h2
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply, smul_eq_mul]
    rw [exp_sub, exp_sub, he, hv, hlam']; field_simp
  have h2 : Tendsto (fun s => |arg (exp (L' (s + d) - L s - ((2 * π * (b / q) : ℝ) : ℂ) * I))|) atBot (𝓝 0) := by
    have := ((continuousAt_arg one_mem_slitPlane).tendsto.comp h1).abs
    rw [arg_one, abs_zero] at this; exact this
  obtain ⟨s, h3, h4, h5⟩ := ((h2.eventually_lt_const (show 0 < π / (2 * q) by positivity)).and (h.and ((tendsto_atBot_add_const_right _ d tendsto_id).eventually h'))).exists
  set x := L' (s + d) - L s - ((2 * π * (b / q) : ℝ) : ℂ) * I with hx
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x.im = arg (exp x) + 2 * π * n := by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero x)).symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    rw [this, add_im, log_im]; congr 1; simp; ring
  have h6 : x.im = (L' (s + d)).im - (L s).im - 2 * π * (b / q) := by rw [hx, sub_im, sub_im, im_ofReal_mul, I_im, mul_one]
  have h7 : q * x.im = q * (L' (s + d)).im - q * (L s).im - 2 * π * b := by rw [h6]; field_simp
  have h8 : |q * arg (exp x)| < π / 2 := by
    rw [abs_mul, abs_of_pos hq0]
    calc q * |arg (exp x)| < q * (π / (2 * q)) := mul_lt_mul_of_pos_left h3 hq0
      _ = π / 2 := by field_simp
  rw [hn, mul_add] at h7
  have a1 := abs_lt.1 h4; have a2 := abs_lt.1 h5; have a3 := abs_lt.1 h8
  simp only [id] at a2
  have e1 : (2 * π * ((k' - (k + b + q * n) : ℤ) : ℝ)) = 2 * π * k' - 2 * π * k - 2 * π * b - q * (2 * π * n) := by push_cast; ring
  have b1 : 2 * π * ((k' - (k + b + q * n) : ℤ) : ℝ) < 2 * π * 1 := by rw [e1]; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, Real.pi_pos]
  have b2 : 2 * π * (-1) < 2 * π * ((k' - (k + b + q * n) : ℤ) : ℝ) := by rw [e1]; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, Real.pi_pos]
  have b3 := lt_of_mul_lt_mul_left b1 Real.two_pi_pos.le
  have b4 := lt_of_mul_lt_mul_left b2 Real.two_pi_pos.le
  have b5 : k' - (k + b + q * n) < 1 := by exact_mod_cast b3
  have b6 : -1 < k' - (k + b + q * n) := by exact_mod_cast b4
  exact ⟨n, by omega⟩


end GeneralMultibrot.ActualRepellingSectorIndex
