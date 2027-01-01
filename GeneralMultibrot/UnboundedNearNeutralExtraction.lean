/-
Private GeneralMultibrot research development.
Degree-independent analytic extraction and tangent identity for
normalized meromorphic Levin differentials.
Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/QuadDiff.lean,
MLC/LemmaA2.lean and MLC/PropositionA3.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache License 2.0).
Changes: extract the degree-free sections, replace the local
analytic real-valued lemma and Montel dependency by independently
checked general-degree project's versions. License retained at
ported/LICENSE-Kurik-Apache-2.0.
-/
module
public import GeneralMultibrot.LevinStrict
public import GeneralMultibrot.RayNormalFamily
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate BigOperators
namespace GeneralMultibrot.UnboundedNearNeutralExtraction
open GeneralMultibrot.RayNormalFamily
set_option maxHeartbeats 1000000

def IdAt {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r > 0, ∀ ε > 0, ∀ᶠ j in l, ∀ w ∈ ball x r, ‖F j w - w‖ ≤ ε

def LocConv {ι : Type*} (l : Filter ι) (A : ι → Set ℂ) (S : Set ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, (∀ x ∈ A i, ‖x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε) ∧
    ∀ y ∈ S, ‖y‖ ≤ R → ∃ x ∈ A i, ‖x - y‖ ≤ ε

lemma LocConv.mem {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ} (h : LocConv l A S)
    (hS : IsClosed S) {x : ι → ℂ} {a : ℂ} (hx : ∀ᶠ n in l, x n ∈ A n) (hxa : Tendsto x l (𝓝 a)) : a ∈ S := by
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, h1, h2, h3⟩ := (hx.and ((hxa.eventually (ball_mem_nhds a (show 0 < min (ε / 2) 1 by positivity))).and
    (h (‖a‖ + 1) (ε / 3) (by positivity)))).exists
  have h2' : dist (x n) a < min (ε / 2) 1 := h2
  have h4 : ‖x n‖ ≤ ‖a‖ + 1 := by
    have := norm_add_le (x n - a) a
    rw [sub_add_cancel, ← dist_eq_norm] at this
    linarith [h2'.trans_le (min_le_right _ _)]
  obtain ⟨y, hy, hxy⟩ := h3.1 _ h1 h4
  rw [← dist_eq_norm] at hxy
  refine ⟨y, hy, ?_⟩
  have := dist_triangle a (x n) y
  rw [dist_comm a (x n)] at this
  linarith [h2'.trans_le (min_le_left _ _)]

lemma LocConv.exists_tendsto {ι : Type*} {l : Filter ι} {A : ι → Set ℂ} {S : Set ℂ} (h : LocConv l A S)
    (hf : ∀ n, (A n).Finite) (hne : ∀ n, (A n).Nonempty) {a : ℂ} (ha : a ∈ S) :
    ∃ x : ι → ℂ, (∀ n, x n ∈ A n) ∧ Tendsto x l (𝓝 a) := by
  have := fun n => (hf n).isCompact.exists_isMinOn (hne n) (f := fun x => ‖x - a‖) (by fun_prop)
  choose x hx hm using this
  refine ⟨x, hx, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ‖a‖ (ε / 2) (by positivity)] with n hn
  obtain ⟨y, hy, hya⟩ := hn.2 a ha le_rfl
  rw [dist_eq_norm]
  exact ((hm n hy).trans hya).trans_lt (by linarith)


lemma ratio_of_defect {A q : ℂ} (hq : q ≠ 0) (h : ‖A‖ + ‖q - A‖ - ‖q‖ = 0) :
    A / q = (‖A / q‖ : ℝ) ∧ ‖A / q‖ ≤ 1 := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  have e : ‖A / q‖ + ‖1 - A / q‖ = 1 := by
    have : 1 - A / q = (q - A) / q := by field_simp
    rw [this, norm_div, norm_div, ← add_div, div_eq_one_iff_eq hq'.ne']; linarith
  have h1 := re_le_norm (A / q)
  have h2 := re_le_norm (1 - A / q)
  rw [sub_re, one_re] at h2
  have h3 : (A / q).re = ‖A / q‖ := by linarith
  refine ⟨?_, by linarith [norm_nonneg (1 - A / q)]⟩
  exact Complex.ext (by simpa using h3) (by simpa using (Complex.nonneg_iff.1 (Complex.re_eq_norm.1 h3)).2.symm)


noncomputable def tau0 (e w a : ℂ) : ℂ := w / e ^ 2 - a / e
/-- Linear Taylor coefficient at `0`. -/
noncomputable def tau1 (e w a : ℂ) : ℂ := 2 * w / e ^ 3 - a / e ^ 2
/-- The summand minus its affine Taylor part at `0`. -/
noncomputable def rem (e w a x : ℂ) : ℂ :=
  w / (x - e) ^ 2 + a / (x - e) - (tau0 e w a + tau1 e w a * x)

lemma rem_zero (e x : ℂ) : rem e 0 0 x = 0 := by simp [rem, tau0, tau1]

/-- The remainder is `O_R(|e|^{-3})`. -/
lemma norm_rem_le {e w a x : ℂ} {R C : ℝ} (hR : 0 < R) (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ C) (hx : ‖x‖ ≤ R)
    (he : 2 * R ≤ ‖e‖) : ‖rem e w a x‖ ≤ (8 * R + 2 * C * R ^ 2) / ‖e‖ ^ 3 := by
  have hC : 0 ≤ C := (norm_nonneg a).trans ha
  have he0 : 0 < ‖e‖ := by linarith
  have hd : ‖e‖ / 2 ≤ ‖x - e‖ := by
    have := norm_sub_norm_le e x; rw [norm_sub_rev] at this; linarith
  have hd0 : 0 < ‖x - e‖ := by linarith
  have n1 : e ≠ 0 := norm_pos_iff.1 he0
  have n2 : x - e ≠ 0 := norm_pos_iff.1 hd0
  have key : rem e w a x = w * (x ^ 2 * (3 * e - 2 * x) / (e ^ 3 * (x - e) ^ 2)) +
      a * (x ^ 2 / (e ^ 2 * (x - e))) := by
    unfold rem tau0 tau1; field_simp; ring
  have b1 : ‖x ^ 2 * (3 * e - 2 * x) / (e ^ 3 * (x - e) ^ 2)‖ ≤ 8 * R / ‖e‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 : ‖3 * e - 2 * x‖ ≤ 4 * ‖e‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]; linarith
    calc ‖x‖ ^ 2 * ‖3 * e - 2 * x‖ / (‖e‖ ^ 3 * ‖x - e‖ ^ 2)
        ≤ R ^ 2 * (4 * ‖e‖) / (‖e‖ ^ 3 * (‖e‖ / 2) ^ 2) := by gcongr
      _ = 8 * R * (2 * R) / (‖e‖ ^ 3 * ‖e‖) := by field_simp; ring
      _ ≤ 8 * R * ‖e‖ / (‖e‖ ^ 3 * ‖e‖) := by gcongr
      _ = 8 * R / ‖e‖ ^ 3 := by field_simp
  have b2 : ‖x ^ 2 / (e ^ 2 * (x - e))‖ ≤ 2 * R ^ 2 / ‖e‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    calc ‖x‖ ^ 2 / (‖e‖ ^ 2 * ‖x - e‖) ≤ R ^ 2 / (‖e‖ ^ 2 * (‖e‖ / 2)) := by gcongr
      _ = 2 * R ^ 2 / ‖e‖ ^ 3 := by field_simp
  rw [key]
  calc _ ≤ ‖w‖ * ‖x ^ 2 * (3 * e - 2 * x) / (e ^ 3 * (x - e) ^ 2)‖ + ‖a‖ * ‖x ^ 2 / (e ^ 2 * (x - e))‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ 1 * (8 * R / ‖e‖ ^ 3) + C * (2 * R ^ 2 / ‖e‖ ^ 3) := by gcongr
    _ = _ := by ring

abbrev Cell := Fin 2 → ℤ

/-- center of a cell of the square grid of mesh `h` -/
noncomputable def ctr (h : ℝ) (k : Cell) : ℂ := ⟨h * k 0, h * k 1⟩

/-- The cell that contains `z`. -/
noncomputable def cell (h : ℝ) (z : ℂ) : Cell := ![round (z.re / h), round (z.im / h)]

lemma cell_zero (h : ℝ) : cell h 0 = 0 := by
  ext i; fin_cases i <;> simp [cell]

lemma norm_ctr_ge {h : ℝ} (hh : 0 < h) (k : Cell) : h * ‖k‖ ≤ ‖ctr h k‖ := by
  have : ∀ i, ‖k i‖ ≤ ‖ctr h k‖ / h := by
    intro i
    rw [le_div_iff₀ hh, mul_comm]
    fin_cases i
    · have := abs_re_le_norm (ctr h k)
      simpa [ctr, abs_mul, abs_of_pos hh, Int.norm_eq_abs] using this
    · have := abs_im_le_norm (ctr h k)
      simpa [ctr, abs_mul, abs_of_pos hh, Int.norm_eq_abs] using this
  have := (pi_norm_le_iff_of_nonneg (by positivity)).2 this
  rw [le_div_iff₀ hh] at this; linarith

lemma abs_sub_round_mul {h : ℝ} (hh : 0 < h) (t : ℝ) : |t - h * round (t / h)| ≤ h / 2 := by
  have h1 := abs_sub_round (t / h)
  have : t - h * round (t / h) = h * (t / h - round (t / h)) := by field_simp
  rw [this, abs_mul, abs_of_pos hh]; nlinarith

lemma dist_ctr_cell {h : ℝ} (hh : 0 < h) (z : ℂ) : ‖z - ctr h (cell h z)‖ ≤ h := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_sub_round_mul hh z.re
  have h2 := abs_sub_round_mul hh z.im
  simp only [ctr, cell, sub_re, sub_im, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma summable_cell : Summable fun k : Cell => 1 / ‖k‖ ^ 3 := by
  have := EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)
  refine this.congr fun k => ?_
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast,
    one_div]


section pfrac


/-- a sum of principal parts with one common double coefficient -/
noncomputable def pfr {κ : Type} [Fintype κ] (e : κ → ℂ) (w : ℂ) (a : κ → ℂ) (x : ℂ) : ℂ :=
  ∑ i, (w / (x - e i) ^ 2 + a i / (x - e i))

lemma pfr_split {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → ℂ) (w : ℂ) (a : κ → ℂ) (i₀ : κ) (x : ℂ) :
    pfr e w a x = w / (x - e i₀) ^ 2 + a i₀ / (x - e i₀) + ∑ i ∈ Finset.univ.erase i₀, rem (e i) w (a i) x +
      (∑ i ∈ Finset.univ.erase i₀, tau0 (e i) w (a i) + (∑ i ∈ Finset.univ.erase i₀, tau1 (e i) w (a i)) * x) := by
  have : ∑ i ∈ Finset.univ.erase i₀, rem (e i) w (a i) x = ∑ i ∈ Finset.univ.erase i₀, (w / (x - e i) ^ 2 + a i / (x - e i))
      - (∑ i ∈ Finset.univ.erase i₀, tau0 (e i) w (a i) + (∑ i ∈ Finset.univ.erase i₀, tau1 (e i) w (a i)) * x) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; rfl
  rw [pfr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), this]; ring

/-- separated points: the sum of `|e|^{-3}` is bounded -/
lemma exists_cube {σ : ℝ} (hσ : 0 < σ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : κ → ℂ) (i₀ : κ),
    e i₀ = 0 → (∀ i k, i ≠ k → σ ≤ ‖e i - e k‖) → ∑ i ∈ Finset.univ.erase i₀, 1 / ‖e i‖ ^ 3 ≤ K := by
  set h := σ / 4 with hh
  have hh0 : 0 < h := by positivity
  refine ⟨∑' k : Cell, (2 / h) ^ 3 * (1 / ‖k‖ ^ 3), tsum_nonneg fun k => by positivity, ?_⟩
  intro κ _ _ e i₀ h0 hs
  have hge : ∀ i ∈ Finset.univ.erase i₀, 4 * h ≤ ‖e i‖ := fun i hi => by
    have := hs i i₀ (Finset.ne_of_mem_erase hi); rw [h0, sub_zero] at this; linarith
  have hinj : InjOn (fun i => cell h (e i)) (Finset.univ.erase i₀ : Finset κ) := by
    intro i _ k _ hik
    by_contra hne
    have h1 := dist_ctr_cell hh0 (e i)
    have h2 := dist_ctr_cell hh0 (e k)
    have hik : cell h (e i) = cell h (e k) := hik
    rw [← hik, norm_sub_rev] at h2
    have h3 := hs i k hne
    have h4 := norm_sub_le_norm_sub_add_norm_sub (e i) (ctr h (cell h (e i))) (e k)
    linarith
  have hsum : Summable fun k : Cell => (2 / h) ^ 3 * (1 / ‖k‖ ^ 3) := summable_cell.mul_left _
  calc _ ≤ ∑ i ∈ Finset.univ.erase i₀, (2 / h) ^ 3 * (1 / ‖cell h (e i)‖ ^ 3) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := hge i hi
        have h1 := dist_ctr_cell hh0 (e i)
        have h2 := norm_ctr_ge hh0 (cell h (e i))
        have h3 : ‖ctr h (cell h (e i))‖ ≤ ‖e i‖ + ‖e i - ctr h (cell h (e i))‖ := by
          have := norm_sub_norm_le (ctr h (cell h (e i))) (e i); rw [norm_sub_rev] at this; linarith
        have h4 : h * ‖cell h (e i)‖ ≤ 2 * ‖e i‖ := by linarith
        have h5 : 0 < ‖cell h (e i)‖ := by
          rw [norm_pos_iff]; intro hz
          rw [hz] at h1
          have : ctr h 0 = 0 := by simp [ctr, Complex.ext_iff]
          rw [this, sub_zero] at h1; linarith
        have h6 : 0 < ‖e i‖ := by linarith
        have h7 : (2 / h) ^ 3 * (1 / ‖cell h (e i)‖ ^ 3) = 1 / (h * ‖cell h (e i)‖ / 2) ^ 3 := by field_simp
        rw [h7]
        refine one_div_le_one_div_of_le (by positivity) ?_
        gcongr; linarith
    _ = ∑ k ∈ (Finset.univ.erase i₀).image fun i => cell h (e i), (2 / h) ^ 3 * (1 / ‖k‖ ^ 3) :=
        (Finset.sum_image (f := fun k : Cell => (2 / h) ^ 3 * (1 / ‖k‖ ^ 3)) hinj).symm
    _ ≤ _ := hsum.sum_le_tsum _ fun k _ => by positivity

/-- the sum of the remainders grows at most like `|x|⁴`, away from the poles -/
lemma exists_core {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (e : κ → ℂ) (i₀ : κ) (w : ℂ) (a : κ → ℂ), e i₀ = 0 → (∀ i k, i ≠ k → σ ≤ ‖e i - e k‖) → ‖w‖ ≤ 1 → (∀ i, ‖a i‖ ≤ C) →
    ∀ (x : ℂ) (d : ℝ), 0 < d → d ≤ 1 → (∀ i, i ≠ i₀ → d ≤ ‖x - e i‖) →
      ‖∑ i ∈ Finset.univ.erase i₀, rem (e i) w (a i) x‖ ≤ M * (1 + ‖x‖) ^ 4 / d ^ 2 := by
  obtain ⟨K, hK, hKs⟩ := exists_cube hσ
  set D : ℝ := 8 * (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)) + (8 + 2 * C) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * K, by positivity, ?_⟩
  intro κ _ _ e i₀ w a h0 hs hw ha x d hd hd1 hx
  set R := 1 + ‖x‖ with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [norm_nonneg x]
  have hd2 : (1 : ℝ) ≤ 1 / d ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (norm_sum_le _ _).trans ?_
  have term : ∀ i ∈ Finset.univ.erase i₀, ‖rem (e i) w (a i) x‖ ≤ D * R ^ 4 / d ^ 2 * (1 / ‖e i‖ ^ 3) := by
    intro i hi
    have hi' := Finset.ne_of_mem_erase hi
    have hge : σ ≤ ‖e i‖ := by have := hs i i₀ hi'; rwa [h0, sub_zero] at this
    have he0 : 0 < ‖e i‖ := by linarith
    have hxi := hx i hi'
    by_cases h2 : 2 * R ≤ ‖e i‖
    · refine (norm_rem_le (by linarith : 0 < R) hw (ha i) (by linarith) h2).trans ?_
      rw [div_eq_mul_one_div]
      gcongr
      have h5 : 8 * R + 2 * C * R ^ 2 ≤ (8 + 2 * C) * R ^ 4 := by
        have a1 : R ≤ R ^ 4 := by simpa using pow_le_pow_right₀ hR1 (by norm_num : 1 ≤ 4)
        have a2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
        nlinarith
      calc _ ≤ (8 + 2 * C) * R ^ 4 := h5
        _ ≤ D * R ^ 4 := by gcongr; rw [hD]; have : 0 ≤ 8 * (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)) := by positivity
                            linarith
        _ ≤ D * R ^ 4 / d ^ 2 := by rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right (by positivity) hd2
    · push Not at h2
      have b : ‖rem (e i) w (a i) x‖ ≤ (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)) * R / d ^ 2 := by
        have t1 : ‖w / (x - e i) ^ 2‖ ≤ 1 / d ^ 2 := by rw [norm_div, norm_pow]; gcongr
        have t2 : ‖a i / (x - e i)‖ ≤ C / d ^ 2 := by
          rw [norm_div]
          have := ha i
          have hd3 : d ^ 2 ≤ ‖x - e i‖ := by nlinarith
          gcongr
        have t3 : ‖tau0 (e i) w (a i)‖ ≤ 1 / σ ^ 2 + C / σ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_div, norm_div, norm_pow]; have := ha i; gcongr
        have t4 : ‖tau1 (e i) w (a i)‖ ≤ 2 / σ ^ 3 + C / σ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat]; have := ha i
          gcongr; linarith
        have t5 : ‖rem (e i) w (a i) x‖ ≤ 1 / d ^ 2 + C / d ^ 2 + ((1 / σ ^ 2 + C / σ) + (2 / σ ^ 3 + C / σ ^ 2) * R) := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
            ((norm_add_le _ _).trans (add_le_add t3 ?_)))
          rw [norm_mul]; gcongr; linarith
        refine t5.trans ?_
        have e1 : (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)) * R / d ^ 2 =
          (1 + C) * R * (1 / d ^ 2) + ((1 / σ ^ 2 + C / σ) * R + (2 / σ ^ 3 + C / σ ^ 2) * R) * (1 / d ^ 2) := by ring
        rw [e1]
        refine add_le_add ?_ ?_
        · calc 1 / d ^ 2 + C / d ^ 2 = (1 + C) * 1 * (1 / d ^ 2) := by ring
            _ ≤ _ := by gcongr
        · calc _ ≤ (1 / σ ^ 2 + C / σ) * R + (2 / σ ^ 3 + C / σ ^ 2) * R := by
                gcongr; exact le_mul_of_one_le_right (by positivity) hR1
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hd2
      refine b.trans ?_
      have h3 : 1 ≤ (2 * R) ^ 3 * (1 / ‖e i‖ ^ 3) := by
        rw [mul_one_div, ← div_pow]; exact one_le_pow₀ ((one_le_div he0).2 h2.le)
      set E := 1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)
      have hE : 0 ≤ E := by positivity
      calc E * R / d ^ 2 ≤ E * R / d ^ 2 * ((2 * R) ^ 3 * (1 / ‖e i‖ ^ 3)) := le_mul_of_one_le_right (by positivity) h3
        _ = 8 * E * R ^ 4 / d ^ 2 * (1 / ‖e i‖ ^ 3) := by ring
        _ ≤ _ := by gcongr; rw [hD]; linarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ D * R ^ 4 / d ^ 2 * K := by gcongr; exact hKs κ e i₀ h0 hs
    _ = _ := by ring

end pfrac

section plim
variable {ι : Type*} {𝒰 : Ultrafilter ι} {κ : ι → Type} [∀ n, Fintype (κ n)]

lemma diff_term (w a e : ℂ) {x : ℂ} (h : x - e ≠ 0) :
    DifferentiableAt ℂ (fun x => w / (x - e) ^ 2 + a / (x - e)) x := by
  have h1 : DifferentiableAt ℂ (fun x : ℂ => x - e) x := by fun_prop
  exact ((differentiableAt_const w).div (h1.pow 2) (pow_ne_zero 2 h)).add ((differentiableAt_const a).div h1 h)

/-- `q` is the limit of the sums `pfr` divided by `N ≥ 1`, off the limit set `S` of the poles. -/
structure PLim (𝒰 : Ultrafilter ι) (e : ∀ n, κ n → ℂ) (w : ι → ℂ) (a : ∀ n, κ n → ℂ) (S : Set ℂ) (σ : ℝ)
    (N : ι → ℝ) (q : ℂ → ℂ) : Prop where
  one_le : ∀ n, 1 ≤ N n
  diff : DifferentiableOn ℂ q Sᶜ
  conv : TendstoLocallyUniformlyOn (fun n x => pfr (e n) (w n) (a n) x / N n) q 𝒰 Sᶜ
  growth : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∉ S, ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ s ∈ S, d ≤ ‖x - s‖) →
    ‖q x‖ ≤ M * (1 + ‖x‖) ^ 4 / d ^ 2
  pole : ∀ b ∈ S, ∀ i : ∀ n, κ n, Tendsto (fun n => e n (i n)) 𝒰 (𝓝 b) → ∃ h : ℂ → ℂ,
    DifferentiableOn ℂ h (ball b (σ / 4)) ∧ (∀ x ∈ ball b (σ / 4), x ≠ b → h x = (x - b) ^ 2 * q x) ∧
    Tendsto (fun n => w n / N n) 𝒰 (𝓝 (h b)) ∧ Tendsto (fun n => a n (i n) / N n) 𝒰 (𝓝 (deriv h b))
  affine : Tendsto N 𝒰 atTop → ∃ t₀ t₁ : ℂ, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧ ∀ x ∉ S, q x = t₀ + t₁ * x

theorem exists_plim {e : ∀ n, κ n → ℂ} {w : ι → ℂ} {a : ∀ n, κ n → ℂ} {S : Set ℂ} {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 ≤ C) (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0) (hs : ∀ n, ∀ i k, i ≠ k → σ ≤ ‖e n i - e n k‖)
    (hw : ∀ n, ‖w n‖ ≤ 1) (ha : ∀ n i, ‖a n i‖ ≤ C) (hS : IsClosed S) (hSs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖)
    (hc : LocConv (𝒰 : Filter ι) (fun n => range (e n)) S) : ∃ N q, PLim 𝒰 e w a S σ N q := by
  classical
  obtain ⟨M, hM, hcore⟩ := exists_core hσ hC
  set T0 : ι → ℂ := fun n => ∑ i ∈ Finset.univ.erase (i₀ n), tau0 (e n i) (w n) (a n i)
  set T1 : ι → ℂ := fun n => ∑ i ∈ Finset.univ.erase (i₀ n), tau1 (e n i) (w n) (a n i)
  set N : ι → ℝ := fun n => max 1 (max ‖T0 n‖ ‖T1 n‖)
  have hN1 : ∀ n, 1 ≤ N n := fun n => le_max_left _ _
  have hN0 : ∀ n, ‖T0 n‖ ≤ N n := fun n => (le_max_left _ _).trans (le_max_right _ _)
  have hN2 : ∀ n, ‖T1 n‖ ≤ N n := fun n => (le_max_right _ _).trans (le_max_right _ _)
  have hNn : ∀ n, ‖(N n : ℂ)‖ = N n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hN1 n))]
  set P : ι → ℂ → ℂ := fun n x => pfr (e n) (w n) (a n) x
  have hsplit : ∀ n x, P n x = w n / x ^ 2 + a n (i₀ n) / x +
      ∑ i ∈ Finset.univ.erase (i₀ n), rem (e n i) (w n) (a n i) x + (T0 n + T1 n * x) := fun n x => by
    have := pfr_split (e n) (w n) (a n) (i₀ n) x
    rwa [h0 n, sub_zero] at this
  -- the part without the affine term
  have hb0 : ∀ n x d, 0 < d → d ≤ 1 → (∀ i, d ≤ ‖x - e n i‖) →
      ‖P n x - (T0 n + T1 n * x)‖ ≤ (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 := by
    intro n x d hd hd1 hx
    have hx0 : d ≤ ‖x‖ := by simpa [h0 n] using hx (i₀ n)
    have h1 := hcore (κ n) (e n) (i₀ n) (w n) (a n) (h0 n) (hs n) (hw n) (ha n) x d hd hd1 fun i _ => hx i
    have hR : 1 ≤ (1 + ‖x‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg x])
    have t1 : ‖w n / x ^ 2‖ ≤ 1 / d ^ 2 := by rw [norm_div, norm_pow]; have := hw n; gcongr
    have t2 : ‖a n (i₀ n) / x‖ ≤ C / d ^ 2 := by
      rw [norm_div]; have := ha n (i₀ n); have : d ^ 2 ≤ ‖x‖ := by nlinarith
      gcongr
    rw [hsplit, add_sub_cancel_right]
    calc _ ≤ 1 / d ^ 2 + C / d ^ 2 + M * (1 + ‖x‖) ^ 4 / d ^ 2 :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) h1)
      _ = (1 + C) * 1 / d ^ 2 + M * (1 + ‖x‖) ^ 4 / d ^ 2 := by ring
      _ ≤ (1 + C) * (1 + ‖x‖) ^ 4 / d ^ 2 + M * (1 + ‖x‖) ^ 4 / d ^ 2 := by gcongr
      _ = _ := by ring
  have hb1 : ∀ n x d, 0 < d → d ≤ 1 → (∀ i, d ≤ ‖x - e n i‖) →
      ‖P n x / N n‖ ≤ (M + C + 2) * (1 + ‖x‖) ^ 4 / d ^ 2 := by
    intro n x d hd hd1 hx
    have h1 := hb0 n x d hd hd1 hx
    have hN := hN1 n
    have hN' : 0 < N n := by linarith
    have hR : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hd2 : (1 : ℝ) ≤ 1 / d ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [norm_div, hNn, div_le_iff₀ hN']
    have h2 : ‖T0 n + T1 n * x‖ ≤ (1 + ‖x‖) * N n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]; have := hN0 n; have := mul_le_mul_of_nonneg_right (hN2 n) (norm_nonneg x); nlinarith
    have h3 : ‖P n x‖ ≤ ‖P n x - (T0 n + T1 n * x)‖ + ‖T0 n + T1 n * x‖ := by
      simpa using norm_add_le (P n x - (T0 n + T1 n * x)) (T0 n + T1 n * x)
    have h4 : (1 + ‖x‖) ≤ (1 + ‖x‖) ^ 4 / d ^ 2 := by
      calc (1 + ‖x‖) ≤ (1 + ‖x‖) ^ 4 := by simpa using pow_le_pow_right₀ hR (by norm_num : 1 ≤ 4)
        _ ≤ _ := by rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right (by positivity) hd2
    have h5 : (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 ≤ (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 * N n :=
      le_mul_of_one_le_right (by positivity) hN
    calc _ ≤ (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 * N n + (1 + ‖x‖) ^ 4 / d ^ 2 * N n := by
          refine h3.trans (add_le_add (h1.trans h5) (h2.trans ?_)); gcongr
      _ = _ := by ring
  -- distance to the poles
  have hdist : ∀ x : ℂ, ∀ d ε : ℝ, 0 < d → 0 < ε → ε < d → (∀ s ∈ S, d ≤ ‖x - s‖) → ∀ᶠ n in 𝒰, ∀ i, d - ε ≤ ‖x - e n i‖ := by
    intro x d ε hd hε hεd hx
    filter_upwards [hc (‖x‖ + d) ε hε] with n hn i
    by_contra hlt
    push Not at hlt
    have h1 : ‖e n i‖ ≤ ‖x‖ + d := by
      have := norm_sub_norm_le (e n i) x; rw [norm_sub_rev] at this; linarith
    obtain ⟨y, hy, hy'⟩ := hn.1 _ (mem_range_self i) h1
    have h2 := hx y hy
    have h3 := norm_sub_le_norm_sub_add_norm_sub x (e n i) y
    linarith
  have hopen : IsOpen Sᶜ := hS.isOpen_compl
  have hsep : ∀ x ∈ Sᶜ, ∃ δ > 0, δ ≤ 1 ∧ ∀ s ∈ S, 3 * δ ≤ ‖x - s‖ := by
    intro x hx
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hopen x hx
    refine ⟨min 1 (r / 3), by positivity, min_le_left _ _, fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    have : s ∈ ball x r := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith [min_le_right 1 (r / 3)]
    exact hr' this hs
  have dP : ∀ n, ∀ x, (∀ i, x ≠ e n i) → DifferentiableAt ℂ (fun x => P n x / N n) x := by
    intro n x hx
    refine DifferentiableAt.div_const (DifferentiableAt.fun_sum fun i _ => ?_) _
    have := sub_ne_zero.2 (hx i)
    exact diff_term _ _ _ this
  obtain ⟨q, hq, hqc⟩ := montel (𝒰 := 𝒰) hopen (F := fun n x => P n x / N n) (by
    intro x hx
    obtain ⟨δ, hδ, hδ1, hδs⟩ := hsep x hx
    refine ⟨δ, hδ, (M + C + 2) * (1 + (‖x‖ + 1)) ^ 4 / δ ^ 2, ?_⟩
    filter_upwards [hdist x (3 * δ) δ (by positivity) hδ (by linarith) hδs] with n hn
    have hy : ∀ y ∈ ball x δ, ∀ i, δ ≤ ‖y - e n i‖ := by
      intro y hy i
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_sub_le_norm_sub_add_norm_sub x y (e n i)
      rw [norm_sub_rev x y] at h1
      linarith [hn i]
    refine ⟨fun y hy' => (dP n y fun i h => ?_).differentiableWithinAt, fun y hy' => ?_⟩
    · have := hy y hy' i; rw [h, sub_self, norm_zero] at this; linarith
    · refine (hb1 n y δ hδ hδ1 (hy y hy')).trans ?_
      rw [mem_ball, dist_eq_norm] at hy'
      have : ‖y‖ ≤ ‖x‖ + 1 := by have := norm_sub_norm_le y x; linarith
      gcongr)
  have hpt : ∀ x ∉ S, Tendsto (fun n => P n x / N n) 𝒰 (𝓝 (q x)) := fun x hx => hqc.tendsto_at hx
  refine ⟨N, q, hN1, hq, hqc, ⟨4 * (M + C + 2), by positivity, ?_⟩, ?_, ?_⟩
  · intro x hx d hd hd1 hds
    refine le_of_tendsto (hpt x hx).norm ?_
    filter_upwards [hdist x d (d / 2) hd (by positivity) (by linarith) hds] with n hn
    refine (hb1 n x (d / 2) (by positivity) (by linarith) fun i => by linarith [hn i]).trans (le_of_eq ?_)
    ring
  · intro b hb i hi
    set r := σ / 4 with hr
    have hr0 : 0 < r := by positivity
    set h : ι → ℂ → ℂ := fun n x => (w n + a n (i n) * (x - e n (i n)) + (x - e n (i n)) ^ 2 *
      ∑ k ∈ Finset.univ.erase (i n), (w n / (x - e n k) ^ 2 + a n k / (x - e n k))) / N n with hh
    have heq : ∀ n x, x ≠ e n (i n) → h n x = (x - e n (i n)) ^ 2 * (P n x / N n) := by
      intro n x hx
      have h1 := sub_ne_zero.2 hx
      have : P n x = (w n / (x - e n (i n)) ^ 2 + a n (i n) / (x - e n (i n))) +
          ∑ k ∈ Finset.univ.erase (i n), (w n / (x - e n k) ^ 2 + a n k / (x - e n k)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      simp only [h]
      rw [this]; field_simp
    have hnear : ∀ᶠ n in 𝒰, ‖e n (i n) - b‖ < r / 2 := by
      have := Metric.tendsto_nhds.1 hi (r / 2) (by positivity)
      simpa [dist_eq_norm] using this
    have hfar : ∀ᶠ n in 𝒰, ∀ x, ‖x - b‖ ≤ r → ∀ k, k ≠ i n → r ≤ ‖x - e n k‖ := by
      filter_upwards [hnear] with n hn x hx k hk
      have h1 := hs n k (i n) hk
      have h2 : ‖e n k - e n (i n)‖ ≤ ‖x - e n k‖ + ‖x - b‖ + ‖e n (i n) - b‖ := by
        calc _ = ‖-(x - e n k) + (x - b) - (e n (i n) - b)‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)
      linarith
    have hdh : ∀ᶠ n in 𝒰, ∀ x, ‖x - b‖ ≤ r → DifferentiableAt ℂ (h n) x := by
      filter_upwards [hfar] with n hn x hx
      refine DifferentiableAt.div_const (DifferentiableAt.add (by fun_prop) (DifferentiableAt.mul (by fun_prop)
        (DifferentiableAt.fun_sum fun k hk => ?_))) _
      have := hn x hx k (Finset.ne_of_mem_erase hk)
      have : x - e n k ≠ 0 := norm_pos_iff.1 (by linarith)
      exact diff_term _ _ _ this
    set d := min 1 (r / 2)
    have hd : 0 < d := by positivity
    set K := (2 * r) ^ 2 * ((M + C + 2) * (1 + (‖b‖ + r)) ^ 4 / d ^ 2)
    have hbd : ∀ᶠ n in 𝒰, ∀ x ∈ closedBall b r, ‖h n x‖ ≤ K := by
      filter_upwards [hnear, hfar, hdh] with n h1 h2 h3 x hx
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball b r) isBounded_ball ?_ ?_
        (by rw [closure_ball b hr0.ne']; exact hx)
      · refine ⟨fun y hy => (h3 y (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le)).differentiableWithinAt, ?_⟩
        rw [closure_ball b hr0.ne']
        exact fun y hy => (h3 y (by rw [← dist_eq_norm]; exact hy)).continuousAt.continuousWithinAt
      · intro y hy
        rw [frontier_ball b hr0.ne', mem_sphere, dist_eq_norm] at hy
        have h4 : r / 2 ≤ ‖y - e n (i n)‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub y (e n (i n)) b; linarith
        have h5 : ‖y - e n (i n)‖ ≤ 2 * r := by
          have := norm_sub_le_norm_sub_add_norm_sub y b (e n (i n)); rw [norm_sub_rev b] at this; linarith
        rw [heq n y (fun h => by rw [h, sub_self, norm_zero] at h4; linarith), norm_mul, norm_pow]
        have h6 : ‖y‖ ≤ ‖b‖ + r := by have := norm_sub_norm_le y b; linarith
        refine mul_le_mul (by gcongr) ((hb1 n y d hd (min_le_left _ _) fun k => ?_).trans (by gcongr))
          (norm_nonneg _) (by positivity)
        by_cases hk : k = i n
        · rw [hk]; exact (min_le_right _ _).trans h4
        · exact (min_le_right _ _).trans (by linarith [h2 y hy.le k hk])
    obtain ⟨g, hg, hgc⟩ := montel (𝒰 := 𝒰) (isOpen_ball (x := b) (ε := r)) (F := h) (by
      intro x hx
      obtain ⟨s, hs0, hs'⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
      refine ⟨s, hs0, K, ?_⟩
      filter_upwards [hbd, hdh] with n h1 h2
      refine ⟨fun y hy => (h2 y ?_).differentiableWithinAt, fun y hy => h1 y (ball_subset_closedBall (hs' hy))⟩
      have := hs' hy; rw [mem_ball, dist_eq_norm] at this; exact this.le)
    have hbb : b ∈ ball b r := mem_ball_self hr0
    have hib : Tendsto (fun n => e n (i n)) 𝒰 (𝓝[ball b r] b) :=
      tendsto_nhdsWithin_iff.2 ⟨hi, hi.eventually (isOpen_ball.mem_nhds hbb)⟩
    refine ⟨g, hg, ?_, ?_, ?_⟩
    · intro x hx hxb
      have hxS : x ∉ S := fun hxS => by
        have h1 := hSs x hxS b hb hxb
        rw [mem_ball, dist_eq_norm] at hx; linarith
      have h1 : Tendsto (fun n => (x - e n (i n)) ^ 2 * (P n x / N n)) 𝒰 (𝓝 ((x - b) ^ 2 * q x)) :=
        ((tendsto_const_nhds.sub hi).pow 2).mul (hpt x hxS)
      refine tendsto_nhds_unique (hgc.tendsto_at hx) (h1.congr' ?_)
      filter_upwards [hi.eventually (isOpen_ne.mem_nhds (Ne.symm hxb))] with n hn
      exact (heq n x (Ne.symm hn)).symm
    · have := hgc.tendsto_comp (hg.continuousOn b hbb) hbb hib
      refine this.congr fun n => ?_
      simp [h]
    · have h1 : TendstoLocallyUniformlyOn (fun n => deriv (h n)) (deriv g) 𝒰 (ball b r) := by
        refine hgc.deriv ?_ isOpen_ball
        filter_upwards [hdh] with n hn x hx
        rw [mem_ball, dist_eq_norm] at hx
        exact (hn x hx.le).differentiableWithinAt
      have := h1.tendsto_comp ((hg.deriv isOpen_ball).continuousOn b hbb) hbb hib
      refine this.congr' ?_
      filter_upwards [hfar, hnear] with n hn hn'
      have h2 : DifferentiableAt ℂ (fun x => ∑ k ∈ Finset.univ.erase (i n), (w n / (x - e n k) ^ 2 + a n k / (x - e n k)))
          (e n (i n)) := by
        refine DifferentiableAt.fun_sum fun k hk => ?_
        have := hn (e n (i n)) (by linarith) k (Finset.ne_of_mem_erase hk)
        have : e n (i n) - e n k ≠ 0 := norm_pos_iff.1 (by linarith)
        exact diff_term _ _ _ this
      have h3 := (hasDerivAt_id (e n (i n))).sub_const (e n (i n))
      have h4 := ((((h3.const_mul (a n (i n))).const_add (w n)).add ((h3.pow 2).mul h2.hasDerivAt)).div_const (N n : ℂ))
      have h5 := h4.deriv
      simp only [id, sub_self, Pi.pow_apply] at h5
      rw [show deriv (h n) (e n (i n)) = _ from h5]
      simp
  · intro hNt
    obtain ⟨t₀, ht₀, -⟩ := exists_lim (𝒰 := 𝒰) (u := fun n => T0 n / N n) (B := 1) (Eventually.of_forall fun n => by
      rw [norm_div, hNn]; exact div_le_one_of_le₀ (hN0 n) (zero_le_one.trans (hN1 n)))
    obtain ⟨t₁, ht₁, -⟩ := exists_lim (𝒰 := 𝒰) (u := fun n => T1 n / N n) (B := 1) (Eventually.of_forall fun n => by
      rw [norm_div, hNn]; exact div_le_one_of_le₀ (hN2 n) (zero_le_one.trans (hN1 n)))
    refine ⟨t₀, t₁, ?_, fun x hx => ?_⟩
    · by_contra hcon
      push Not at hcon
      rw [hcon.1] at ht₀; rw [hcon.2] at ht₁
      have h1 := Metric.tendsto_nhds.1 ht₀ 1 one_pos
      have h2 := Metric.tendsto_nhds.1 ht₁ 1 one_pos
      obtain ⟨n, h1, h2, h3⟩ := (h1.and (h2.and (hNt.eventually_gt_atTop 1))).exists
      have hN' : 0 < N n := by linarith
      rw [dist_zero_right, norm_div, hNn, div_lt_one hN'] at h1 h2
      have : N n < N n := by
        conv_lhs => rw [show N n = max 1 (max ‖T0 n‖ ‖T1 n‖) from rfl]
        exact max_lt h3 (max_lt h1 h2)
      exact lt_irrefl _ this
    · obtain ⟨δ, hδ, hδ1, hδs⟩ := hsep x hx
      have h1 : Tendsto (fun n => (P n x - (T0 n + T1 n * x)) / N n) 𝒰 (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n => ((M + C + 1) * (1 + ‖x‖) ^ 4 / δ ^ 2) / N n) ?_ (hNt.const_div_atTop _)
        filter_upwards [hdist x (3 * δ) δ (by positivity) hδ (by linarith) hδs] with n hn
        rw [norm_div, hNn]
        have := hb0 n x δ hδ hδ1 fun i => by linarith [hn i]
        have := hN1 n
        gcongr
      have h2 : Tendsto (fun n => T0 n / N n + T1 n / N n * x) 𝒰 (𝓝 (t₀ + t₁ * x)) := ht₀.add (ht₁.mul_const x)
      have h3 := h1.add h2
      rw [zero_add] at h3
      refine tendsto_nhds_unique (hpt x hx) (h3.congr fun n => ?_)
      ring

end plim

section locid

/-- locally uniform convergence to a continuous function is continuous convergence -/
lemma tlu_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (h : TendstoLocallyUniformlyOn F f l V) (hf : ContinuousOn f V) {x : ℂ} (hx : x ∈ V) :
    Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h x hx
  rw [hV.nhdsWithin_eq hx] at h1
  have h2 : Tendsto (fun z : ι × ℂ => f z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (hf.continuousAt (hV.mem_nhds hx)).tendsto.comp tendsto_snd
  rw [tendsto_uniformity_iff_dist_tendsto_zero] at h1
  rw [tendsto_iff_dist_tendsto_zero] at h2 ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (by simpa using h1.add h2)
  rw [dist_comm (f z.2)]
  exact dist_triangle _ _ _

lemma tendsto_comp2 {ι : Type*} {l : Filter ι} {F K : ι → ℂ → ℂ} {x k y : ℂ}
    (h1 : Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 k) (𝓝 y)) (h2 : Tendsto (fun z : ι × ℂ => K z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 k)) :
    Tendsto (fun z : ι × ℂ => F z.1 (K z.1 z.2)) (l ×ˢ 𝓝 x) (𝓝 y) := by
  have h3 : Tendsto (fun z : ι × ℂ => (z.1, K z.1 z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 k) := tendsto_fst.prodMk h2
  exact h1.comp h3

/-- nonnegative functions with masses tending to `0` have limit `0` -/
lemma zero_of_integral {ι : Type*} {l : Filter ι} [l.NeBot] {V : Set ℂ} (hV : IsOpen V) {F G : ι → ℂ → ℝ} {y : ℝ} {x : ℂ}
    {t : ι → ℝ} (hx : x ∈ V) (hF : Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y)) (hF0 : ∀ᶠ n in l, ∀ x ∈ V, 0 ≤ F n x)
    (hG : ∀ᶠ n in l, MeasureTheory.IntegrableOn (G n) V ∧ ∫ x in V, G n x ≤ t n ∧ ∀ x ∈ V, F n x ≤ G n x)
    (ht : Tendsto t l (𝓝 0)) : y ≤ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (hF.eventually (lt_mem_nhds (show y / 2 < y by linarith)))
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem hb (hV.mem_nhds hx))
  have hvol : 0 < MeasureTheory.volume.real (ball x s) := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hs).ne' MeasureTheory.measure_ball_lt_top.ne
  have hsV : ball x s ⊆ V := fun y hy => (hs' hy).2
  have h3 : ∀ᶠ n in l, y / 2 * MeasureTheory.volume.real (ball x s) ≤ t n := by
    filter_upwards [ha, hF0, hG] with n h4 h5 ⟨h6, h7, h8⟩
    refine le_trans ?_ h7
    have hsub : ∫ y in ball x s, G n y ≤ ∫ y in V, G n y := by
      refine MeasureTheory.setIntegral_mono_set h6 ?_ (Eventually.of_forall hsV)
      exact (MeasureTheory.ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall fun y hy => (h5 y hy).trans (h8 y hy))
    refine le_trans ?_ hsub
    have : ∫ _ in ball x s, y / 2 = y / 2 * MeasureTheory.volume.real (ball x s) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [← this]
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const MeasureTheory.measure_ball_lt_top.ne)
      (h6.mono_set hsV) measurableSet_ball fun z hz => ?_
    have a2 : y / 2 < F n z := hab h4 (hs' hz).1
    linarith [h8 z (hsV hz)]
  have h9 := ge_of_tendsto ht h3
  have : 0 < y / 2 * MeasureTheory.volume.real (ball x s) := by positivity
  linarith

/-- **The local argument of A.3.** `q` has order at least `-2` at `0` and does not vanish identically,
`K(x) = x + O(x²)`; if `K^* q / q` is real near `0`, then `K` is the identity. (With `K = x + γ x^{k+1} + ⋯` and `m` the
order of `q`, `K^* q / q = 1 + (m + 2k + 2) γ x^k + ⋯`, and `m + 2k + 2 > 0`.) -/
theorem local_id {q h K : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x)
    (hne : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0) (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hK1 : deriv K 0 = 1)
    (hr : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (q (K x) * deriv K x ^ 2 / q x).im = 0) : ∀ᶠ x in 𝓝 (0 : ℂ), K x = x := by
  obtain ⟨k, g, hg, hg0, hhg⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  -- `K x = x κ x`
  obtain ⟨κ, hκ, hKκ⟩ : ∃ κ : ℂ → ℂ, AnalyticAt ℂ κ 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), K x = x * κ x := by
    have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt K 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, hK.analyticOrderAt_eq_zero, not_not]; exact hK0
    obtain ⟨κ, hκ, he⟩ := (natCast_le_analyticOrderAt hK).1 h1
    exact ⟨κ, hκ, he.mono fun x hx => by simpa using hx⟩
  have hdK : ∀ᶠ x in 𝓝 (0 : ℂ), deriv K x = κ x + x * deriv κ x := by
    filter_upwards [hKκ.eventually_nhds, hκ.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 : deriv (fun x => x * κ x) x = _ := ((hasDerivAt_id' x).mul hx'.differentiableAt.hasDerivAt).deriv
    rw [h1, one_mul]
  have hκ1 : κ 0 = 1 := by have := hdK.self_of_nhds; rw [hK1] at this; simpa using this.symm
  have hKc : Tendsto K (𝓝 0) (𝓝 0) := by simpa [hK0] using hK.continuousAt.tendsto
  have hκne : ∀ᶠ x in 𝓝 (0 : ℂ), κ x ≠ 0 := hκ.continuousAt.eventually_ne (by rw [hκ1]; exact one_ne_zero)
  have hKp : Tendsto K (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hKc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hKκ.filter_mono nhdsWithin_le_nhds, hκne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3
    show K x ≠ 0
    rw [h1]; exact mul_ne_zero h3 h2
  -- the quotient
  set ρ : ℂ → ℂ := fun x => κ x ^ k * g (K x) * deriv K x ^ 2 / (κ x ^ 2 * g x) with hρ
  have hgK : AnalyticAt ℂ (fun x => g (K x)) 0 := AnalyticAt.comp (g := g) (by rwa [hK0]) hK
  have hden : κ 0 ^ 2 * g 0 ≠ 0 := by rw [hκ1]; simpa using hg0
  have hρa : AnalyticAt ℂ ρ 0 := (((hκ.pow k).mul hgK).mul (hK.deriv.pow 2)).div ((hκ.pow 2).mul hg) hden
  have hρ0 : ρ 0 = 1 := by simp only [hρ]; rw [hκ1, hK0, hK1]; simp [hg0]
  have hgne : ∀ᶠ x in 𝓝 (0 : ℂ), g x ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hqg : ∀ᶠ x in 𝓝[≠] (0 : ℂ), q x = x ^ k * g x / x ^ 2 := by
    filter_upwards [hq, hhg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3
    have h3 : x ≠ 0 := h3
    rw [eq_div_iff (pow_ne_zero 2 h3), mul_comm, ← h1, h2]; simp
  have hρq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ρ x = q (K x) * deriv K x ^ 2 / q x := by
    filter_upwards [hqg, hKp.eventually hqg, hKκ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hκne.filter_mono nhdsWithin_le_nhds, hgne.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3 h4 h5 h6
    have h4 : x ≠ 0 := h4
    rw [h1, h2]
    simp only [hρ]
    have : K x ^ k = x ^ k * κ x ^ k := by rw [h3, mul_pow]
    rw [this]
    have h7 : K x ^ 2 = x ^ 2 * κ x ^ 2 := by rw [h3, mul_pow]
    rw [h7]; field_simp
  have him : ∀ᶠ x in 𝓝 (0 : ℂ), (ρ x).im = 0 := by
    have : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (ρ x).im = 0 := by filter_upwards [hρq, hr] with x h1 h2; rw [h1, h2]
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with x hx
    by_cases h : x = 0
    · rw [h, hρ0]; simp
    · exact hx h
  have hρ1 := GeneralMultibrot.Levin.analyticAt_eventually_eq_of_im_zero hρa him
  rw [hρ0] at hρ1
  -- suppose `K ≠ id`
  by_contra hcon
  have hcon' : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), κ x - 1 = 0 := fun h => hcon <| by
    filter_upwards [h, hKκ] with x h1 h2; rw [h2, sub_eq_zero.1 h1, mul_one]
  obtain ⟨j, γ, hγ, hγ0, he⟩ := (hκ.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hcon'
  have hj : j ≠ 0 := by
    rintro rfl
    have := he.self_of_nhds
    simp [hκ1] at this
    exact hγ0 this.symm
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hκe : ∀ᶠ x in 𝓝 (0 : ℂ), κ x = 1 + x ^ (i + 1) * γ x := by
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply, smul_eq_mul, sub_zero] at hx
    linear_combination hx
  have hdκ : ∀ᶠ x in 𝓝 (0 : ℂ), x * deriv κ x = x ^ (i + 1) * ((i + 1 : ℕ) * γ x + x * deriv γ x) := by
    filter_upwards [hκe.eventually_nhds, hγ.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 := ((hasDerivAt_pow (i + 1) x).mul hx'.differentiableAt.hasDerivAt).const_add 1
    have h2 : deriv (fun x => 1 + x ^ (i + 1) * γ x) x = _ := h1.deriv
    rw [h2]; push_cast; ring
  -- `g (K x) - g x = x^{i+2} (⋯)`
  obtain ⟨d, hd, hgd⟩ : ∃ d : ℂ → ℂ, Tendsto d (𝓝[≠] 0) (𝓝 0) ∧ ∀ᶠ x in 𝓝[≠] (0 : ℂ), g (K x) - g x = x ^ (i + 1) * d x := by
    have hs : HasStrictDerivAt g (deriv g 0) 0 := hg.hasStrictDerivAt
    have hs2 : Tendsto (fun x => (K x, x)) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
      (hKc.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    have hO := (hs.isBigO_sub (f := g)).comp_tendsto hs2
    refine ⟨fun x => (g (K x) - g x) / x ^ (i + 1), ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hO.bound
      refine squeeze_zero_norm' (a := fun x => c * (‖x‖ * ‖γ x‖)) ?_ ?_
      · filter_upwards [hc, hKκ.filter_mono nhdsWithin_le_nhds, hκe.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with x h1 h2 h3 h4
        have h4 : x ≠ 0 := h4
        have h5 : 0 < ‖x ^ (i + 1)‖ := norm_pos_iff.2 (pow_ne_zero _ h4)
        rw [norm_div, div_le_iff₀ h5]
        refine h1.trans (le_of_eq ?_)
        show c * ‖K x - x‖ = _
        rw [h2, h3, show x * (1 + x ^ (i + 1) * γ x) - x = x * γ x * x ^ (i + 1) by ring, norm_mul, norm_mul]; ring
      · have h1 : Tendsto (fun x : ℂ => c * (‖x‖ * ‖γ x‖)) (𝓝 0) (𝓝 (c * (‖(0 : ℂ)‖ * ‖γ 0‖))) :=
          ((continuous_norm.tendsto 0).mul hγ.continuousAt.norm).const_mul c
        simp only [norm_zero, zero_mul, mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x h4
      have h4 : x ≠ 0 := h4
      field_simp
  have hcoef : ∀ᶠ x in 𝓝[≠] (0 : ℂ), γ x * (∑ l ∈ Finset.range k, κ x ^ l) * (g (K x) * deriv K x ^ 2) + d x * deriv K x ^ 2
      + g x * ((γ x + ((i + 1 : ℕ) * γ x + x * deriv γ x)) * (deriv K x + 1)) - g x * (γ x * (κ x + 1)) = 0 := by
    filter_upwards [hρ1.filter_mono nhdsWithin_le_nhds, hκe.filter_mono nhdsWithin_le_nhds, hdκ.filter_mono nhdsWithin_le_nhds,
      hdK.filter_mono nhdsWithin_le_nhds, hgd, self_mem_nhdsWithin, hκne.filter_mono nhdsWithin_le_nhds,
      hgne.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3 h4 h5 h6 h7 h8
    have h6 : x ≠ 0 := h6
    have e1 : κ x ^ k * g (K x) * deriv K x ^ 2 = κ x ^ 2 * g x := by
      have : ρ x = 1 := h1
      simp only [hρ] at this
      rwa [div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 h7) h8)] at this
    have e2 : κ x ^ k - 1 = x ^ (i + 1) * (γ x * ∑ l ∈ Finset.range k, κ x ^ l) := by
      have := geom_sum_mul (κ x) k
      rw [← this]; rw [show κ x - 1 = x ^ (i + 1) * γ x by rw [h2]; ring]; ring
    have e3 : deriv K x - 1 = x ^ (i + 1) * (γ x + ((i + 1 : ℕ) * γ x + x * deriv γ x)) := by
      rw [h4, h3]; rw [show κ x = 1 + x ^ (i + 1) * γ x from h2]; ring
    have e4 : κ x - 1 = x ^ (i + 1) * γ x := by rw [h2]; ring
    have hx : x ^ (i + 1) ≠ 0 := pow_ne_zero _ h6
    refine (mul_eq_zero.1 ?_).resolve_left hx
    linear_combination e1 - (g (K x) * deriv K x ^ 2) * e2 - deriv K x ^ 2 * h5 - g x * (deriv K x + 1) * e3
      + g x * (κ x + 1) * e4
  have hlim : Tendsto (fun x => γ x * (∑ l ∈ Finset.range k, κ x ^ l) * (g (K x) * deriv K x ^ 2) + d x * deriv K x ^ 2
      + g x * ((γ x + ((i + 1 : ℕ) * γ x + x * deriv γ x)) * (deriv K x + 1)) - g x * (γ x * (κ x + 1))) (𝓝[≠] 0)
      (𝓝 (γ 0 * (∑ l ∈ Finset.range k, κ 0 ^ l) * (g (K 0) * deriv K 0 ^ 2) + 0 * deriv K 0 ^ 2
      + g 0 * ((γ 0 + ((i + 1 : ℕ) * γ 0 + 0 * deriv γ 0)) * (deriv K 0 + 1)) - g 0 * (γ 0 * (κ 0 + 1)))) := by
    have tγ := hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tκ := hκ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tg := hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tgK := hgK.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tK := hK.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tdγ := hγ.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tx : Tendsto (fun x : ℂ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((((tγ.mul (tendsto_finsetSum _ fun l _ => tκ.pow l)).mul (tgK.mul (tK.pow 2))).add (hd.mul (tK.pow 2))).add
      (tg.mul ((tγ.add ((tγ.const_mul _).add (tx.mul tdγ))).mul (tK.add_const 1)))).sub (tg.mul (tγ.mul (tκ.add_const 1)))
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hcoef.mono fun x hx => hx.symm)) hlim
  rw [hκ1, hK0, hK1] at h0
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
  have h1 : g 0 * γ 0 * ((k + 2 * (i + 1) : ℕ) : ℂ) = 0 := by push_cast at h0 ⊢; linear_combination -h0
  have h2 : ((k + 2 * (i + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact mul_ne_zero (mul_ne_zero hg0 hγ0) h2 h1

/-- An ultrafilter version of "either bounded or tends to infinity". -/
lemma bdd_or_atTop {ι : Type*} (𝒰 : Ultrafilter ι) (N : ι → ℝ) : (∃ M, ∀ᶠ n in 𝒰, N n ≤ M) ∨ Tendsto N 𝒰 atTop := by
  by_cases h : ∃ M, ∀ᶠ n in 𝒰, N n ≤ M
  · exact Or.inl h
  · push Not at h
    refine Or.inr (tendsto_atTop.2 fun M => ?_)
    exact (h M).mono fun n hn => hn.le

/-- the limit near a pole has order at least `-2` and does not vanish identically -/
lemma PLim.germ {ι : Type*} {𝒰 : Ultrafilter ι} {κ : ι → Type} [∀ n, Fintype (κ n)] {e : ∀ n, κ n → ℂ} {w : ι → ℂ}
    {a : ∀ n, κ n → ℂ} {S : Set ℂ} {σ : ℝ} {N : ι → ℝ} {q : ℂ → ℂ} (L : PLim 𝒰 e w a S σ N q) (hσ : 0 < σ)
    (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0) (h0S : (0 : ℂ) ∈ S) (hSs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖)
    (hlow : ∃ k > 0, ∀ᶠ n in 𝒰, k ≤ ‖w n‖ ∨ k ≤ ‖a n (i₀ n)‖) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) ∧ ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0 := by
  obtain ⟨h, h1, h2, h3, h4⟩ := L.pole 0 h0S i₀ (by simp only [h0]; exact tendsto_const_nhds)
  have hr : 0 < σ / 4 := by positivity
  have hb : ball (0 : ℂ) (σ / 4) ∈ 𝓝 0 := ball_mem_nhds _ hr
  have ha : AnalyticAt ℂ h 0 := h1.analyticAt hb
  have hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with x hx hx'
    simpa using h2 x hx hx'
  refine ⟨h, ha, hq, fun hz => ?_⟩
  have hNn : ∀ n, ‖(N n : ℂ)‖ = N n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (L.one_le n))]
  rcases bdd_or_atTop 𝒰 N with ⟨M, hM⟩ | hN
  · obtain ⟨k, hk, hlow⟩ := hlow
    have key : ∀ u : ι → ℂ, (∀ᶠ n in 𝒰, k ≤ ‖u n‖) → ∀ y, Tendsto (fun n => u n / N n) 𝒰 (𝓝 y) → y ≠ 0 := by
      intro u hu y hy h0
      rw [h0] at hy
      obtain ⟨n0, hn0⟩ := hM.exists
      have hM1 : 0 < M := by linarith [L.one_le n0]
      obtain ⟨n, h5, h6, h7⟩ := ((Metric.tendsto_nhds.1 hy (k / M) (by positivity)).and (hu.and hM)).exists
      have hN := L.one_le n
      rw [dist_zero_right, norm_div, hNn, div_lt_div_iff₀ (by linarith) hM1] at h5
      nlinarith
    rcases Ultrafilter.eventually_or.1 hlow with h5 | h5
    · exact key _ h5 _ h3 hz.self_of_nhds
    · refine key _ h5 _ h4 ?_
      have : h =ᶠ[𝓝 0] fun _ => 0 := hz
      rw [this.deriv_eq]; simp
  · obtain ⟨t₀, t₁, ht, hq'⟩ := L.affine hN
    have hev : ∀ᶠ x in 𝓝[≠] (0 : ℂ), t₀ + t₁ * x = 0 := by
      filter_upwards [hq, hz.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hσ),
        self_mem_nhdsWithin] with x h5 h6 h7 h8
      have h8 : x ≠ 0 := h8
      rw [← hq' x fun hx => ?_]
      · rw [h6] at h5; exact (mul_eq_zero.1 h5.symm).resolve_left (pow_ne_zero 2 h8)
      · have := hSs x hx 0 h0S h8
        rw [mem_ball, dist_eq_norm] at h7; linarith
    have hc : ContinuousAt (fun x : ℂ => t₀ + t₁ * x) 0 := by fun_prop
    have ht0 : t₀ = 0 := by
      have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun x hx => hx.symm))
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      simpa using h5.symm
    obtain ⟨x, h5, h6⟩ := (hev.and self_mem_nhdsWithin).exists
    have h6 : x ≠ 0 := h6
    rw [ht0, zero_add] at h5
    rcases ht with ht | ht
    · exact ht ht0
    · exact ht ((mul_eq_zero.1 h5).resolve_right h6)

/-- the defect of the limit vanishes at a point -/
lemma defect_lim {ι : Type*} {l : Filter ι} [l.NeBot] {V : Set ℂ} (hV : IsOpen V) {A P : ι → ℂ → ℂ} {N : ι → ℝ}
    (hN : ∀ n, 1 ≤ N n) {α β x : ℂ} (hx : x ∈ V) {G : ι → ℂ → ℝ} {t : ι → ℝ}
    (tA : Tendsto (fun z : ι × ℂ => A z.1 z.2 / N z.1) (l ×ˢ 𝓝 x) (𝓝 α))
    (tP : Tendsto (fun z : ι × ℂ => P z.1 z.2 / N z.1) (l ×ˢ 𝓝 x) (𝓝 β))
    (hG : ∀ᶠ n in l, MeasureTheory.IntegrableOn (G n) V ∧ ∫ x in V, G n x ≤ t n ∧
      ∀ x ∈ V, ‖A n x - P n x‖ + ‖P n x‖ - ‖A n x‖ ≤ G n x) (ht : Tendsto t l (𝓝 0)) :
    ‖α - β‖ + ‖β‖ - ‖α‖ = 0 := by
  have tri : ∀ A P : ℂ, 0 ≤ ‖A - P‖ + ‖P‖ - ‖A‖ := fun A P => by
    have := norm_sub_norm_le A P; linarith
  have pos : ∀ n, 0 < N n := fun n => one_pos.trans_le (hN n)
  refine le_antisymm ?_ (tri α β)
  refine zero_of_integral hV (F := fun n y => ‖A n y / N n - P n y / N n‖ + ‖P n y / N n‖ - ‖A n y / N n‖)
    (G := G) (t := t) hx (((tA.sub tP).norm.add tP.norm).sub tA.norm) (Eventually.of_forall fun n y _ => tri _ _) ?_ ht
  filter_upwards [hG] with n ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun y hy => ?_⟩
  have e : ‖A n y / N n - P n y / N n‖ + ‖P n y / N n‖ - ‖A n y / N n‖ = (‖A n y - P n y‖ + ‖P n y‖ - ‖A n y‖) / N n := by
    rw [← sub_div, norm_div, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (pos n).le]; ring
  show ‖A n y / N n - P n y / N n‖ + ‖P n y / N n‖ - ‖A n y / N n‖ ≤ _
  rw [e]
  exact (div_le_self (tri _ _) (hN n)).trans (h3 y hy)

/-- **The return is close to the identity near `0`.** `K n` is the return map or its inverse branch in the coordinate `x`;
the masses `t n` of the defects tend to `0`. -/
theorem near_id {ι : Type*} {𝒰 : Ultrafilter ι} {κ : ι → Type} [∀ n, Fintype (κ n)] {e : ∀ n, κ n → ℂ} {w : ι → ℂ}
    {a : ∀ n, κ n → ℂ} {S : Set ℂ} {σ : ℝ} {N : ι → ℝ} {q : ℂ → ℂ} (L : PLim 𝒰 e w a S σ N q) (hσ : 0 < σ)
    (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0) (h0S : (0 : ℂ) ∈ S) (hS : IsClosed S)
    (hSs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖)
    (hlow : ∃ k > 0, ∀ᶠ n in 𝒰, k ≤ ‖w n‖ ∨ k ≤ ‖a n (i₀ n)‖) {r : ℝ} (hr : 0 < r) {K : ι → ℂ → ℂ} {R : ℝ}
    (hK : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (K n) (ball 0 r) ∧ ∀ x ∈ ball (0 : ℂ) r, ‖K n x‖ ≤ R)
    (hK0 : ∀ᶠ n in 𝒰, K n 0 = 0) (hK1 : Tendsto (fun n => deriv (K n) 0) 𝒰 (𝓝 1)) {G : ι → ℂ → ℝ} {t : ι → ℝ}
    (hG : (∀ᶠ n in 𝒰, MeasureTheory.IntegrableOn (G n) (ball 0 r \ {0}) ∧ ∫ x in ball 0 r \ {0}, G n x ≤ t n ∧
        ∀ x ∈ ball (0 : ℂ) r \ {0}, ‖pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2 - pfr (e n) (w n) (a n) x‖ +
          ‖pfr (e n) (w n) (a n) x‖ - ‖pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2‖ ≤ G n x) ∨
      ∀ᶠ n in 𝒰, MeasureTheory.IntegrableOn (G n) (ball 0 r \ {0}) ∧ ∫ x in ball 0 r \ {0}, G n x ≤ t n ∧
        ∀ x ∈ ball (0 : ℂ) r \ {0}, ‖pfr (e n) (w n) (a n) x - pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2‖ +
          ‖pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2‖ - ‖pfr (e n) (w n) (a n) x‖ ≤ G n x)
    (ht : Tendsto t 𝒰 (𝓝 0)) : IdAt (𝒰 : Filter ι) K 0 := by
  obtain ⟨h, hh, hq, hne⟩ := L.germ hσ i₀ h0 h0S hSs hlow
  obtain ⟨k, hk, hkc⟩ := montel (𝒰 := 𝒰) (isOpen_ball (x := (0 : ℂ)) (ε := r)) (F := K) (by
    intro x hx
    obtain ⟨s, hs, hs'⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    exact ⟨s, hs, R, hK.mono fun n hn => ⟨hn.1.mono hs', fun y hy => hn.2 y (hs' hy)⟩⟩)
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hdc : TendstoLocallyUniformlyOn (fun n => deriv (K n)) (deriv k) 𝒰 (ball 0 r) :=
    hkc.deriv (hK.mono fun n hn => hn.1) isOpen_ball
  have k0 : k 0 = 0 := tendsto_nhds_unique (hkc.tendsto_at h0r)
    (tendsto_const_nhds.congr' (hK0.mono fun n hn => hn.symm))
  have k1 : deriv k 0 = 1 := tendsto_nhds_unique (hdc.tendsto_at h0r) hK1
  have hka : AnalyticAt ℂ k 0 := hk.analyticAt (isOpen_ball.mem_nhds h0r)
  have hkne : ∀ᶠ x in 𝓝[≠] (0 : ℂ), k x ≠ 0 := by
    have := hka.differentiableAt.hasDerivAt.eventually_ne (c := 0) (by rw [k1]; exact one_ne_zero)
    exact this
  have hSn : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ S → y = 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hσ] with y hy hyS
    by_contra hy0
    have := hSs y hyS 0 h0S hy0
    rw [mem_ball, dist_eq_norm] at hy; linarith
  have hqc : ContinuousOn q Sᶜ := L.diff.continuousOn
  have hNn : ∀ n, ‖(N n : ℂ)‖ = N n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (L.one_le n))]
  -- the defect of the limit vanishes
  have hreal : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (q (k x) * deriv k x ^ 2 / q x).im = 0 := by
    have hktend : Tendsto k (𝓝[≠] 0) (𝓝 0) := by
      have := hka.continuousAt.tendsto; rw [k0] at this; exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hkne, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0r), self_mem_nhdsWithin,
      hSn.filter_mono nhdsWithin_le_nhds, hktend.eventually hSn] with x hx1 hx2 hx3 hx4 hx5
    have hx3 : x ≠ 0 := hx3
    have hxS : x ∉ S := fun h => hx3 (hx4 h)
    have hkS : k x ∉ S := fun h => hx1 (hx5 h)
    by_cases hqx : q x = 0
    · rw [hqx]; simp
    have tP : Tendsto (fun z : ι × ℂ => pfr (e z.1) (w z.1) (a z.1) z.2 / N z.1) (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q x)) :=
      tlu_tendsto hS.isOpen_compl L.conv hqc hxS
    have tk : Tendsto (fun z : ι × ℂ => K z.1 z.2) (↑𝒰 ×ˢ 𝓝 x) (𝓝 (k x)) :=
      tlu_tendsto isOpen_ball hkc hk.continuousOn hx2
    have td : Tendsto (fun z : ι × ℂ => deriv (K z.1) z.2) (↑𝒰 ×ˢ 𝓝 x) (𝓝 (deriv k x)) :=
      tlu_tendsto isOpen_ball hdc (hk.deriv isOpen_ball).continuousOn hx2
    have tP2 : Tendsto (fun z : ι × ℂ => pfr (e z.1) (w z.1) (a z.1) (K z.1 z.2) / N z.1) (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q (k x))) :=
      tendsto_comp2 (F := fun n y => pfr (e n) (w n) (a n) y / N n) (tlu_tendsto hS.isOpen_compl L.conv hqc hkS) tk
    have tA := tP2.mul (td.pow 2)
    set V : Set ℂ := ball 0 r \ {0}
    have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
    have hxV : x ∈ V := ⟨hx2, hx3⟩
    have tA' : Tendsto (fun z : ι × ℂ => (pfr (e z.1) (w z.1) (a z.1) (K z.1 z.2) * deriv (K z.1) z.2 ^ 2) / N z.1)
        (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q (k x) * deriv k x ^ 2)) := tA.congr fun z => by rw [div_mul_eq_mul_div]
    rcases hG with h5 | h5
    · have h7 := defect_lim hV (A := fun n y => pfr (e n) (w n) (a n) (K n y) * deriv (K n) y ^ 2)
        (P := fun n y => pfr (e n) (w n) (a n) y) L.one_le hxV tA' tP h5 ht
      rw [add_comm ‖_ - _‖] at h7
      by_cases hA : q (k x) * deriv k x ^ 2 = 0
      · rw [hA]; simp
      · have h8 := (ratio_of_defect hA h7).1
        rw [← inv_div, h8, ← Complex.ofReal_inv, Complex.ofReal_im]
    · have h7 := defect_lim hV (P := fun n y => pfr (e n) (w n) (a n) (K n y) * deriv (K n) y ^ 2)
        (A := fun n y => pfr (e n) (w n) (a n) y) L.one_le hxV tP tA' h5 ht
      rw [add_comm ‖_ - _‖] at h7
      rw [(ratio_of_defect hqx h7).1, Complex.ofReal_im]
  have hid := local_id hh hq hne hka k0 k1 hreal
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 hid
  set u := min (s / 2) (r / 2)
  have hu : 0 < u := by positivity
  refine ⟨u, hu, fun ε hε => ?_⟩
  have hcpt : TendstoUniformlyOn K k 𝒰 (closedBall 0 u) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hkc _
      (closedBall_subset_ball (by have := min_le_right (s / 2) (r / 2); show u < r; linarith)) (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcpt ε hε] with n hn y hy
  have h1 := hn y (ball_subset_closedBall hy)
  have h2 : k y = y := hs' (ball_subset_ball (by have := min_le_left (s / 2) (r / 2); show u ≤ s; linarith) hy)
  rw [h2, dist_comm, dist_eq_norm] at h1
  exact h1.le

end locid

section coord

/-- Along an ultrafilter every family of sets that contain `0` converges locally. -/
theorem ultra_locConv {ι : Type*} {𝒰 : Ultrafilter ι} (A : ι → Set ℂ) :
    ∃ S : Set ℂ, IsClosed S ∧ LocConv (𝒰 : Filter ι) A S := by
  set S : Set ℂ := {x | ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ y ∈ A n, ‖y - x‖ ≤ ε} with hSdef
  have hcl : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
    filter_upwards [hy (ε / 2) (by positivity)] with n ⟨z, hz, hzy⟩
    refine ⟨z, hz, ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub z y x
    rw [dist_comm, dist_eq_norm] at hxy; linarith
  refine ⟨S, hcl, fun R ε hε => Filter.Eventually.and ?_ ?_⟩
  · by_contra hcon
    have hcon' := Ultrafilter.eventually_not.2 hcon
    have h1 : ∀ᶠ n in 𝒰, ∃ x, x ∈ A n ∧ ‖x‖ ≤ R ∧ ∀ y ∈ S, ε < ‖x - y‖ := hcon'.mono fun n hn => by
      push Not at hn; exact hn
    classical
    set x : ι → ℂ := fun n => if h : ∃ x, x ∈ A n ∧ ‖x‖ ≤ R ∧ ∀ y ∈ S, ε < ‖x - y‖ then h.choose else 0
    have hx : ∀ᶠ n in 𝒰, x n ∈ A n ∧ ‖x n‖ ≤ R ∧ ∀ y ∈ S, ε < ‖x n - y‖ := h1.mono fun n hn => by
      simp only [x, dite_eq_left hn]; exact hn.choose_spec
    obtain ⟨a, ha, -⟩ := exists_lim (hx.mono fun n hn => hn.2.1)
    have haS : a ∈ S := fun ε' hε' => by
      filter_upwards [hx, Metric.tendsto_nhds.1 ha ε' hε'] with n h2 h3
      rw [dist_eq_norm] at h3
      exact ⟨x n, h2.1, h3.le⟩
    obtain ⟨n, h2, h3⟩ := (hx.and (Metric.tendsto_nhds.1 ha ε hε)).exists
    rw [dist_eq_norm] at h3
    exact absurd h3 (not_lt.2 (h2.2.2 a haS).le)
  · have hc : IsCompact (S ∩ closedBall 0 R) := (isCompact_closedBall _ _).inter_left hcl
    obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover (fun x => ball x (ε / 2)) fun x _ => ball_mem_nhds x (by positivity)
    have h1 : ∀ᶠ n in 𝒰, ∀ y ∈ t, ∃ x ∈ A n, ‖x - y‖ ≤ ε / 2 :=
      (Filter.eventually_all_finset t).2 fun y hy => (ht y hy).1 (ε / 2) (by positivity)
    filter_upwards [h1] with n hn y hy hyR
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov ⟨hy, by simpa using hyR⟩)
    obtain ⟨x, hx, hxz⟩ := hn z hz
    refine ⟨x, hx, ?_⟩
    rw [mem_ball, dist_comm, dist_eq_norm] at hyz
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    linarith

/-- limits of separated sets are separated -/
lemma LocConv.sep {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ} (h : LocConv l A S) {σ : ℝ}
    (hs : ∀ n, ∀ x ∈ A n, ∀ y ∈ A n, x ≠ y → σ ≤ ‖x - y‖) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖ := by
  intro x hx y hy hxy
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set η := min (ε / 2) (‖x - y‖ / 3)
  have hη : 0 < η := by positivity
  obtain ⟨n, hn⟩ := (h (max ‖x‖ ‖y‖) η hη).exists
  obtain ⟨x', hx', h1⟩ := hn.2 x hx (le_max_left _ _)
  obtain ⟨y', hy', h2⟩ := hn.2 y hy (le_max_right _ _)
  have h3 : ‖x' - y'‖ ≤ ‖x' - x‖ + ‖x - y‖ + ‖y' - y‖ := by
    calc _ = ‖(x' - x) + (x - y) - (y' - y)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h4 : ‖x - y‖ ≤ ‖x' - x‖ + ‖x' - y'‖ + ‖y' - y‖ := by
    calc _ = ‖-(x' - x) + (x' - y') + (y' - y)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)
  have h5 : η ≤ ε / 2 := min_le_left _ _
  have h6 : η ≤ ‖x - y‖ / 3 := min_le_right _ _
  have h7 := hs n x' hx' y' hy' fun e => by subst e; rw [sub_self, norm_zero] at h4; linarith
  linarith

lemma LocConv.zero_mem {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ} (h : LocConv l A S)
    (hS : IsClosed S) (h0 : ∀ n, (0 : ℂ) ∈ A n) : (0 : ℂ) ∈ S :=
  h.mem hS (x := fun _ => 0) (Eventually.of_forall h0) tendsto_const_nhds


end coord

end GeneralMultibrot.UnboundedNearNeutralExtraction
