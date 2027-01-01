/-
Private general-degree Multibrot.
Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/CoverB.lean §3, LemmaA2.lean disk automorphism argument,
Apache-2.0. The disk involution is the already checked Koebe one.
Actual analytic comparison of lower halves of universal strips.
-/
module
public import GeneralMultibrot.CanonicalQuadCore
public import GeneralMultibrot.BoundedUniversalCoverCore

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate
noncomputable section
namespace GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S S_mono)
open GeneralMultibrot.BoundedUniversalCoverCore (T T_den T_mem T_T T_zero T_self T_diff)

lemma convex_S (h : ℝ) : Convex ℝ (S h) := (convex_Ioo 0 h).linear_preimage Complex.imLm

/-- A disk automorphism with its actual biholomorphic inverse. -/
structure Aut (φ φ' : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 1)
  maps : MapsTo φ (ball 0 1) (ball 0 1)
  diff' : DifferentiableOn ℂ φ' (ball 0 1)
  maps' : MapsTo φ' (ball 0 1) (ball 0 1)
  left : ∀ z ∈ ball (0 : ℂ) 1, φ' (φ z) = z
  right : ∀ z ∈ ball (0 : ℂ) 1, φ (φ' z) = z

lemma Aut.formula {φ φ' : ℂ → ℂ} (h : Aut φ φ') : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
    φ z * (1 + (starRingEnd ℂ) (φ 0) * (ω * z)) = ω * z + φ 0 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let w := φ 0
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp (h.maps h00)
  have hφ : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1 := fun z hz => mem_ball_zero_iff.mp (h.maps hz)
  let F : ℂ → ℂ := fun z => T w (φ z)
  have hF0 : F 0 = 0 := T_self w
  have hFd : DifferentiableOn ℂ F (ball 0 1) := (T_diff hw).comp h.diff h.maps
  have hFm : MapsTo F (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.mpr (T_mem hw (hφ z hz))
  let F' : ℂ → ℂ := fun z => φ' (T w z)
  have hm : MapsTo (T w) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.mpr (T_mem hw (mem_ball_zero_iff.mp hz))
  have hF'0 : F' 0 = 0 := by change φ' (T w 0) = 0; rw [T_zero]; exact h.left 0 h00
  have hF'd : DifferentiableOn ℂ F' (ball 0 1) := h.diff'.comp (T_diff hw) hm
  have hF'm : MapsTo F' (ball 0 1) (ball 0 1) := h.maps'.comp hm
  have hFF : ∀ z ∈ ball (0 : ℂ) 1, F' (F z) = z := fun z hz => by
    change φ' (T w (T w (φ z))) = z
    rw [T_T hw (hφ z hz)]
    exact h.left z hz
  have hnorm : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ = ‖z‖ := fun z hz => by
    refine le_antisymm (norm_le_norm_of_mapsTo_ball hFd (hFm.mono_right ball_subset_closedBall) hF0 (by simpa using hz)) ?_
    have := norm_le_norm_of_mapsTo_ball hF'd (hF'm.mono_right ball_subset_closedBall) hF'0 (z := F z) (by simpa using hFm hz)
    rwa [hFF z hz] at this
  have hz₀ : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  obtain ⟨ω, hω, hE⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) hFd
    (by rw [hF0]; exact hFm.mono_right ball_subset_closedBall) ⟨_, hz₀, by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, hF0, sub_zero, sub_zero, norm_div, hnorm _ hz₀, div_self (by norm_num), div_one]⟩
  refine ⟨-ω,by rw [norm_neg,hω]; norm_num,fun z hz => ?_⟩
  have he : F z = ω * z := by have := hE hz; simp only [hF0] at this; rw [this]; simp [mul_comm]
  have h2 : φ z = T w (ω*z) := by rw [← he]; exact (T_T hw (hφ z hz)).symm
  have h3 : ‖ω*z‖ < 1 := by rw [norm_mul,hω]; simpa using hz
  have h4 := T_den hw h3
  change φ z * (1 + (starRingEnd ℂ) w * (-ω*z)) = -ω*z + w
  rw [h2,GeneralMultibrot.BoundedUniversalCoverCore.T,
    show 1 + (starRingEnd ℂ) w * (-ω*z) = 1 - (starRingEnd ℂ) w * (ω*z) by ring,
    div_mul_cancel₀ _ h4]
  ring

lemma add_I_ne {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [add_im,I_im,zero_im] at h'
  linarith

lemma disk_half {ω a z : ℂ} (hω : ‖ω‖ = 1) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hz0 : 0 < z.re) (h : 0 < ((ω * z + a) / (1 + conj a * (ω * z))).re) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 0 < ζ.re ∧ 0 < ((ω * ζ + a) / (1 + conj a * (ω * ζ))).re := by
  have hD : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + conj a * (ω * z) ≠ 0 := fun z hz h0 => by
    have h1 : ‖conj a * (ω * z)‖ < 1 := by rw [norm_mul, norm_mul, hω, one_mul, RCLike.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1; exact lt_irrefl _ h1
  have key : ∀ z : ℂ, ‖z‖ ≤ 1 → (0 < ((ω * z + a) / (1 + conj a * (ω * z))).re ↔ 0 < a.re * (1 + ‖z‖ ^ 2) + ((1 + conj a ^ 2) * ω * z).re) := fun z hz => by
    have h1 : 0 < normSq (1 + conj a * (ω * z)) := normSq_pos.2 (hD z hz)
    have h2 : ((ω * z + a) / (1 + conj a * (ω * z))).re = (a.re * (1 + ‖z‖ ^ 2) + ((1 + conj a ^ 2) * ω * z).re) / normSq (1 + conj a * (ω * z)) := by
      have h3 : ‖z‖ ^ 2 = ‖ω * z‖ ^ 2 := by rw [norm_mul, hω, one_mul]
      rw [h3, mul_assoc _ ω z]
      generalize ω * z = v
      rw [div_re, ← add_div, Complex.sq_norm]
      congr 1
      simp [normSq_apply, pow_two]; ring
    rw [h2, lt_div_iff₀ h1, zero_mul]
  rw [key z hz.le] at h
  set γ := (1 + conj a ^ 2) * ω with hγ
  set r2 := 1 + ‖z‖ ^ 2 with hr2
  have hr2p : 0 < r2 := by positivity
  set x := 2 * z.re / r2 with hx
  have hx0 : 0 < x := by positivity
  have hzz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  set y := 2 * z.im / r2 with hy
  have hxy : x ^ 2 + y ^ 2 < 1 := by
    rw [hx, hy, div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
    have h2 : (2 * z.re) ^ 2 + (2 * z.im) ^ 2 = 4 * ‖z‖ ^ 2 := by rw [hzz]; ring
    have h3 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [h2, hr2]; nlinarith [sq_pos_of_pos (sub_pos.2 h3)]
  have hL : 0 < 2 * a.re + (γ.re * x - γ.im * y) := by
    have h2 : 2 * a.re + (γ.re * x - γ.im * y) = (2 / r2) * (a.re * r2 + (γ * z).re) := by
      have h3 : (γ * z).re = γ.re * z.re - γ.im * z.im := mul_re _ _
      rw [h3, hx, hy]; field_simp
    rw [h2]; positivity
  set s := √(1 - x ^ 2) with hs
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hys : |y| ≤ s := Real.abs_le_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have fin : ∀ σ : ℝ, σ ^ 2 = s ^ 2 → γ.im * σ ≤ γ.im * y → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 0 < ζ.re ∧ 0 < ((ω * ζ + a) / (1 + conj a * (ω * ζ))).re := fun σ h1 h2 => by
    have hn : ‖(⟨x, σ⟩ : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm, normSq_apply]; nlinarith
    have hn1 : ‖(⟨x, σ⟩ : ℂ)‖ = 1 := by nlinarith [norm_nonneg (⟨x, σ⟩ : ℂ)]
    refine ⟨⟨x, σ⟩, hn1, hx0, (key _ hn1.le).2 ?_⟩
    rw [hn, mul_re]; simp only []; linarith
  rcases le_total 0 γ.im with hg | hg
  · exact fin (-s) (by ring) (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le y]) hg)
  · exact fin s rfl (mul_le_mul_of_nonpos_left (by linarith [le_abs_self y]) hg)

/-- the strip and the disk -/
noncomputable def cs (h : ℝ) (z : ℂ) : ℂ := I * (exp (π * z / h) - I) / (exp (π * z / h) + I)
noncomputable def wd (u : ℂ) : ℂ := (1 - I * u) / (u - I)
noncomputable def ds (h : ℝ) (u : ℂ) : ℂ := h / π * log (wd u)

lemma wd_eq (u : ℂ) : wd u = (((2 * u.re / normSq (u - I) : ℝ)) : ℂ) + ((1 - ‖u‖ ^ 2) / normSq (u - I) : ℝ) * I := by
  have h1 : (1 - I * u) * conj (u - I) = ((2 * u.re : ℝ) : ℂ) + ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.sq_norm, normSq_apply] <;> ring
  rw [wd, div_eq_mul_inv, inv_def, ← mul_assoc, h1]; push_cast; ring

lemma sub_I_ne {u : ℂ} (hu : ‖u‖ < 1) : u - I ≠ 0 := fun h => by rw [sub_eq_zero.1 h, norm_I] at hu; exact lt_irrefl _ hu

lemma wd_im {u : ℂ} (hu : ‖u‖ < 1) : 0 < (wd u).im := by
  rw [wd_eq]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_add, add_zero]
  exact div_pos (by nlinarith [norm_nonneg u]) (normSq_pos.2 (sub_I_ne hu))

lemma wd_re {u : ℂ} : (wd u).re = 2 * u.re / normSq (u - I) := by
  rw [wd_eq]; simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_self, add_zero]

lemma ds_im {h : ℝ} (u : ℂ) : (ds h u).im = h / π * arg (wd u) := by
  rw [ds, show ((h : ℂ) / π) = ((h / π : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, log_im]

lemma ds_mem {h : ℝ} (hh : 0 < h) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : ds h u ∈ S h := by
  have hp := Real.pi_pos
  have h1 := wd_im (mem_ball_zero_iff.1 hu)
  have h2 : 0 < arg (wd u) := lt_of_le_of_ne (arg_nonneg_iff.2 h1.le) fun h => by
    have := (arg_eq_zero_iff.1 h.symm).2; linarith
  have h3 : arg (wd u) < π := lt_of_le_of_ne (arg_le_pi _) fun h => by have := (arg_eq_pi_iff.1 h).2; linarith
  refine ⟨?_, ?_⟩ <;> rw [ds_im]
  · positivity
  · calc h / π * arg (wd u) < h / π * π := by gcongr
      _ = h := by field_simp

lemma ds_diff (h : ℝ) : DifferentiableOn ℂ (ds h) (ball 0 1) := fun u hu => by
  have h1 := sub_I_ne (mem_ball_zero_iff.1 hu)
  have h2 : wd u ∈ slitPlane := Or.inr (wd_im (mem_ball_zero_iff.1 hu)).ne'
  have h3 : DifferentiableAt ℂ wd u := by unfold wd; fun_prop (disch := assumption)
  exact ((h3.clog h2).const_mul _).differentiableWithinAt

lemma exp_im {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : 0 < (exp (π * z / h)).im ∧ (π * z / h).im ∈ Ioo 0 π := by
  have hp := Real.pi_pos
  have e : (π * z / h : ℂ).im = π * z.im / h := by rw [div_ofReal_im, im_ofReal_mul]
  have h1 : (π * z / h : ℂ).im ∈ Ioo 0 π := by
    rw [e]; exact ⟨div_pos (mul_pos hp hz.1) hh, by rw [div_lt_iff₀ hh]; have := hz.2; gcongr⟩
  exact ⟨by rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo h1), h1⟩

lemma cs_mem {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : cs h z ∈ ball (0 : ℂ) 1 := by
  have h1 := (exp_im hh hz).1
  have h0 := add_I_ne h1
  rw [mem_ball_zero_iff, cs, norm_div, norm_mul, norm_I, one_mul, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]; nlinarith

lemma wd_cs {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : wd (cs h z) = exp (π * z / h) := by
  have h0 := add_I_ne (exp_im hh hz).1
  rw [wd, div_eq_iff (sub_I_ne (mem_ball_zero_iff.1 (cs_mem hh hz))), cs]
  generalize exp (π * z / h) = w at *
  field_simp
  linear_combination (I + w) * I_sq

lemma ds_cs {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : ds h (cs h z) = z := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 := (exp_im hh hz).2
  rw [ds, wd_cs hh hz, log_exp (by linarith [h1.1, Real.pi_pos]) h1.2.le]; field_simp

lemma cs_ds {h : ℝ} (hh : 0 < h) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : cs h (ds h u) = u := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 := wd_im (mem_ball_zero_iff.1 hu)
  have h2 := sub_I_ne (mem_ball_zero_iff.1 hu)
  have h3 : exp (π * ds h u / h) = wd u := by
    rw [ds, show (π * (h / π * log (wd u)) / h : ℂ) = log (wd u) by field_simp, exp_log fun h => by rw [h] at h1; simp at h1]
  have h0 := add_I_ne h1
  rw [cs, h3, div_eq_iff h0, wd]
  field_simp
  linear_combination (I - u) * I_sq

lemma cs_diff {h : ℝ} (hh : 0 < h) : DifferentiableOn ℂ (cs h) (S h) := fun z hz => by
  have h0 := add_I_ne (exp_im hh hz).1
  unfold cs
  exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ (fun z => I * (exp (π * z / h) - I) / (exp (π * z / h) + I)) z).differentiableWithinAt

lemma cs_re {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S (h / 2)) : 0 < (cs h z).re := by
  have hz' : z ∈ S h := S_mono (by linarith) hz
  have hp := Real.pi_pos
  have h1 := ds_im (h := h) (cs h z)
  rw [ds_cs hh hz'] at h1
  have h2 : arg (wd (cs h z)) < π / 2 := by
    have h3 := hz.2
    rw [h1] at h3
    have h4 : h / π * arg (wd (cs h z)) < h / π * (π / 2) := by rw [show h / π * (π / 2) = h / 2 by field_simp]; exact h3
    exact lt_of_mul_lt_mul_left h4 (by positivity)
  have h5 := wd_im (mem_ball_zero_iff.1 (cs_mem hh hz'))
  have h6 : 0 < (wd (cs h z)).re := by
    rcases abs_arg_lt_pi_div_two_iff.1 (show |arg (wd (cs h z))| < π / 2 by rw [abs_of_nonneg (arg_nonneg_iff.2 h5.le)]; exact h2) with h | h
    · exact h
    · rw [h] at h5; simp at h5
  rw [wd_re] at h6
  by_contra! hc
  exact absurd h6 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)))

/-- at the right half of the circle the height tends to zero -/
lemma ds_tendsto (h : ℝ) {ζ : ℂ} (h1 : ‖ζ‖ = 1) (h2 : 0 < ζ.re) : Tendsto (fun u => (ds h u).im) (𝓝 ζ) (𝓝 0) := by
  have h0 : ζ - I ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at h2; simp at h2
  have h3 : 0 < (wd ζ).re := by rw [wd_re]; exact div_pos (by linarith) (normSq_pos.2 h0)
  have h4 : (wd ζ).im = 0 := by rw [wd_eq, h1]; simp
  have h5 : ContinuousAt wd ζ := by unfold wd; fun_prop (disch := assumption)
  have h6 : ContinuousAt (fun u => h / π * arg (wd u)) ζ := continuousAt_const.mul (ContinuousAt.comp (g := arg) (continuousAt_arg (Or.inl h3)) h5)
  have h7 : h / π * arg (wd ζ) = 0 := by rw [arg_eq_zero_iff.2 ⟨h3.le, h4⟩, mul_zero]
  have h8 := h6.tendsto
  rw [h7] at h8
  exact h8.congr fun u => (ds_im u).symm

/-- A conformal isomorphism of strips that maps a point of the lower half into the lower half maps points of arbitrarily small height to such points. -/
lemma low_points {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {T T' : ℂ → ℂ} (hT : DifferentiableOn ℂ T (S h)) (hTm : MapsTo T (S h) (S h'))
    (hT' : DifferentiableOn ℂ T' (S h')) (hTm' : MapsTo T' (S h') (S h)) (hl : ∀ z ∈ S h, T' (T z) = z) (hr : ∀ w ∈ S h', T (T' w) = w)
    {z : ℂ} (hz : z ∈ S (h / 2)) (hTz : T z ∈ S (h' / 2)) {ε : ℝ} (hε : 0 < ε) : ∃ z' ∈ S h, z'.im < ε ∧ (T z').im < ε := by
  have hz' : z ∈ S h := S_mono (by linarith) hz
  have hm1 : MapsTo (cs h) (S h) (ball 0 1) := fun z hz => cs_mem hh hz
  have hm1' : MapsTo (cs h') (S h') (ball 0 1) := fun z hz => cs_mem hh' hz
  have hm2 : MapsTo (ds h) (ball 0 1) (S h) := fun z hz => ds_mem hh hz
  have hm2' : MapsTo (ds h') (ball 0 1) (S h') := fun z hz => ds_mem hh' hz
  have hA : Aut (fun u => cs h' (T (ds h u))) (fun u => cs h (T' (ds h' u))) :=
    ⟨(cs_diff hh').comp (hT.comp (ds_diff h) hm2) (hTm.comp hm2), fun u hu => hm1' (hTm (hm2 hu)), (cs_diff hh).comp (hT'.comp (ds_diff h') hm2') (hTm'.comp hm2'),
      fun u hu => hm1 (hTm' (hm2' hu)), fun u hu => by rw [ds_cs hh' (hTm (hm2 hu)), hl _ (hm2 hu), cs_ds hh hu],
      fun u hu => by rw [ds_cs hh (hTm' (hm2' hu)), hr _ (hm2' hu), cs_ds hh' hu]⟩
  obtain ⟨ω, hω, hF⟩ := hA.formula
  set a := cs h' (T (ds h 0)) with ha
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hm1' (hTm (hm2 (mem_ball_self one_pos))))
  have hD : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + conj a * (ω * z) ≠ 0 := fun z hz h0 => by
    have h1 : ‖conj a * (ω * z)‖ < 1 := by rw [norm_mul, norm_mul, hω, one_mul, RCLike.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1; exact lt_irrefl _ h1
  have hF' : ∀ u ∈ ball (0 : ℂ) 1, cs h' (T (ds h u)) = (ω * u + a) / (1 + conj a * (ω * u)) := fun u hu => by
    rw [eq_div_iff (hD u (mem_ball_zero_iff.1 hu).le)]; exact hF u hu
  have k1 := hm1 hz'
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ := disk_half (z := cs h z) hω ha1 (mem_ball_zero_iff.1 k1) (cs_re hh hz) (by
    rw [← hF' _ k1, ds_cs hh hz']; exact cs_re hh' hTz)
  have hn : ‖(ω * ζ + a) / (1 + conj a * (ω * ζ))‖ = 1 := by
    have h1 : ‖ω * ζ‖ = 1 := by rw [norm_mul, hω, hζ, one_mul]
    have h2 : 1 + conj a * (ω * ζ) = (ω * ζ) * conj (ω * ζ + a) := by
      have h3 : (ω * ζ) * conj (ω * ζ) = 1 := by rw [mul_conj, normSq_eq_norm_sq, h1]; simp
      rw [map_add, mul_add, h3]; ring
    have h4 : ‖1 + conj a * (ω * ζ)‖ = ‖ω * ζ + a‖ := by rw [h2, norm_mul, h1, one_mul, RCLike.norm_conj]
    rw [norm_div, h4, div_self]; rw [← h4]; exact norm_ne_zero_iff.2 (hD ζ hζ.le)
  have hc : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
    have : ContinuousAt (fun r : ℝ => (r : ℂ) * ζ) 1 := by fun_prop
    have h1 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)); simpa using h1
  have l1 := (ds_tendsto h hζ hζ0).comp hc
  have hc2 : Tendsto (fun u : ℂ => (ω * u + a) / (1 + conj a * (ω * u))) (𝓝 ζ) (𝓝 ((ω * ζ + a) / (1 + conj a * (ω * ζ)))) := by
    have h1 := hD ζ hζ.le
    exact (by fun_prop (disch := assumption) : ContinuousAt (fun u : ℂ => (ω * u + a) / (1 + conj a * (ω * u))) ζ)
  have l2 := (ds_tendsto h' hn hζ1).comp (hc2.comp hc)
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((l1.eventually_lt_const hε).and (l2.eventually_lt_const hε)).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hrb : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, norm_real, Real.norm_of_nonneg h3.1.le]; exact h3.2
  refine ⟨ds h (r * ζ), hm2 hrb, h1, ?_⟩
  have h4 : T (ds h (r * ζ)) = ds h' ((ω * (r * ζ) + a) / (1 + conj a * (ω * (r * ζ)))) := by
    rw [← hF' _ hrb, ds_cs hh' (hTm (hm2 hrb))]
  rw [h4]; exact h2


end GeneralMultibrot.CanonicalStripAutomorphism
