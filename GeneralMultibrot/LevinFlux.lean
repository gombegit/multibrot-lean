module

public import GeneralMultibrot.Base
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! Exact finite rational double-pole mass and flux, independent of
the polynomial degree. Adapted from KaarelKurik/mandelbrot-mlc
MLC/QuadDiff.lean commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. The residues and first moment are explicit algebraic
conditions, established separately by the genuine degree-d Levin
differential construction. -/

open Set MeasureTheory Complex Filter Topology Function
open scoped ENNReal Real

namespace GeneralMultibrot.LevinFlux

set_option maxHeartbeats 1200000

/-- A rational function given by its partial fractions: double coefficients `β i`, simple ones `β i * a i`. -/
noncomputable def pf {ι : Type} [Fintype ι] (b a β : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, β i * (1 / (z - b i) ^ 2 + a i / (z - b i))

lemma pf_isBigO {ι : Type} [Fintype ι] {b a β : ι → ℂ} (h1 : ∑ i, β i * a i = 0)
    (h2 : ∑ i, β i * (1 + a i * b i) = 0) :
    pf b a β =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ) := by
  have key : ∀ i, (fun z : ℂ => β i * (1 / (z - b i) ^ 2 + a i / (z - b i))
      - β i * a i * (1 / z) - β i * (1 + a i * b i) * (1 / z ^ 2)) =O[Bornology.cobounded ℂ]
      fun z => ‖z‖ ^ (-3 : ℝ) := by
    intro i
    have hz : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 2 * ‖b i‖ + 1 ≤ ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop _
    refine Asymptotics.IsBigO.of_bound (‖β i‖ * (8 * ‖b i‖ + 4 * ‖b i‖ ^ 2 + 2 * ‖a i‖ * ‖b i‖ ^ 2)) ?_
    filter_upwards [hz] with z hz
    have hb := norm_nonneg (b i)
    have hz0 : 0 < ‖z‖ := by linarith
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hd : ‖z‖ / 2 ≤ ‖z - b i‖ := by
      have := norm_sub_norm_le z (b i); linarith
    have hd0 : 0 < ‖z - b i‖ := by linarith
    have n1 : z ≠ 0 := norm_pos_iff.1 hz0
    have n2 : z - b i ≠ 0 := norm_pos_iff.1 hd0
    have e : β i * (1 / (z - b i) ^ 2 + a i / (z - b i))
      - β i * a i * (1 / z) - β i * (1 + a i * b i) * (1 / z ^ 2) =
      β i * ((2 * b i / (z * (z - b i) ^ 2) - b i ^ 2 / (z ^ 2 * (z - b i) ^ 2))
        + a i * b i ^ 2 / (z ^ 2 * (z - b i))) := by
      field_simp
      ring
    rw [e, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
    gcongr
    have i1 : ‖2 * b i / (z * (z - b i) ^ 2)‖ ≤ 8 * ‖b i‖ * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (‖z‖ / 2) ^ 2 ≤ ‖z - b i‖ ^ 2 := by gcongr
      simp only [Complex.norm_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * ‖b i‖ * ‖z‖)]
    have i2 : ‖b i ^ 2 / (z ^ 2 * (z - b i) ^ 2)‖ ≤ 4 * ‖b i‖ ^ 2 * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (‖z‖ / 2) ^ 2 ≤ ‖z - b i‖ ^ 2 := by gcongr
      have h3 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 4 := pow_le_pow_right₀ hz1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * ‖b i‖ ^ 2 * ‖z‖ ^ 2),
        mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖b i‖ ^ 2)]
    have i3 : ‖a i * b i ^ 2 / (z ^ 2 * (z - b i))‖ ≤ 2 * ‖a i‖ * ‖b i‖ ^ 2 * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * ‖a i‖ * ‖b i‖ ^ 2 * ‖z‖ ^ 2)]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add i1 i2) i3
      _ = _ := by ring
  have := Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ => key i
  refine this.congr_left fun z => ?_
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2]
  simp [pf]

/-! ## Two radial integrals -/

lemma ball_volume_real : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
  simp [Measure.real, Complex.volume_ball]

lemma integrable_inv_norm (b : ℂ) (ρ : ℝ) :
    Integrable ((Metric.ball b ρ).indicator fun x => 1 / ‖x - b‖) := by
  have h : Integrable (fun x : ℂ => (Iio ρ).indicator (fun y : ℝ => 1 / y) ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume (f := (Iio ρ).indicator fun y : ℝ => 1 / y)]
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 ρ) := integrableOn_const (C := (1 : ℝ)) (by simp) (by simp)
    refine (((integrable_indicator_iff measurableSet_Ioo).2 this).integrableOn (s := Ioi 0)).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy : 0 < y := hy
    by_cases h : y < ρ
    · simp [h, hy, hy.ne']
    · simp [h]
  refine (h.comp_sub_right b).congr (.of_forall fun x => ?_)
  simp only [indicator, mem_Iio, Metric.mem_ball, dist_eq_norm]

lemma annulus (b : ℂ) {s ρ : ℝ} (hs : 0 < s) (hρ : s ≤ ρ) :
    IntegrableOn (fun x => 1 / ‖x - b‖ ^ 2) (Metric.ball b ρ \ Metric.ball b s) ∧
    ∫ x in Metric.ball b ρ \ Metric.ball b s, 1 / ‖x - b‖ ^ 2 = 2 * π * Real.log (ρ / s) := by
  set φ : ℝ → ℝ := (Ico s ρ).indicator fun y => 1 / y ^ 2
  have hm : MeasurableSet (Metric.ball b ρ \ Metric.ball b s) :=
    measurableSet_ball.diff measurableSet_ball
  have e : (Metric.ball b ρ \ Metric.ball b s).indicator (fun x => 1 / ‖x - b‖ ^ 2) =
      fun x => φ ‖x - b‖ := by
    funext x
    simp only [φ, indicator, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, mem_Ico, not_lt, and_comm]
  have e2 : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • φ y = (Ico s ρ).indicator (fun y => 1 / y) y := by
    intro y hy
    have hy : 0 < y := hy
    by_cases h : y ∈ Ico s ρ
    · simp only [φ, indicator_of_mem h, Complex.finrank_real_complex, smul_eq_mul, Nat.add_one_sub_one, pow_one]; field_simp
    · simp only [φ, indicator_of_notMem h, smul_zero]
  have hsub : Ico s ρ ⊆ Ioi 0 := fun y hy => hs.trans_le hy.1
  have hint : IntegrableOn (fun y : ℝ => 1 / y) (Ico s ρ) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ico_subset_Icc_self
    exact continuousOn_const.div continuousOn_id fun y hy => (hs.trans_le hy.1).ne'
  have hφ : Integrable fun x : ℂ => φ ‖x‖ := by
    rw [integrable_fun_norm_addHaar volume]
    refine IntegrableOn.congr_fun ?_ (fun y hy => (e2 y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ico).2 hint).integrableOn
  constructor
  · rw [← integrable_indicator_iff hm, e]; exact hφ.comp_sub_right b
  · rw [← integral_indicator hm, e, integral_sub_right_eq_self (fun x => φ ‖x‖) b,
      integral_fun_norm_addHaar volume, setIntegral_congr_fun measurableSet_Ioi e2,
      setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hρ, integral_one_div_of_pos hs (hs.trans_le hρ),
      ball_volume_real, Complex.finrank_real_complex]
    simp; ring

/-- Complements of finitely many shrinking balls exhaust the plane. -/
lemma aecover_balls {κ α : Type*} [Finite κ] {l : Filter α} (x : κ → ℂ) {r : κ → α → ℝ}
    (hr : ∀ k, Tendsto (r k) l (𝓝 0)) :
    AECover volume l fun t => (⋃ k, Metric.ball (x k) (r k t))ᶜ where
  ae_eventually_mem := by
    have : ∀ᵐ z : ℂ, z ∉ range x := (finite_range x).countable.ae_notMem volume
    filter_upwards [this] with z hz
    have : ∀ᶠ t in l, ∀ k, r k t < dist z (x k) := eventually_all.2 fun k =>
      (hr k).eventually_lt_const (dist_pos.2 fun h => hz ⟨k, h.symm⟩)
    filter_upwards [this] with t ht
    simp only [mem_compl_iff, mem_iUnion, not_exists, Metric.mem_ball, not_lt]
    exact fun k => (ht k).le
  measurableSet t := (MeasurableSet.iUnion fun _ => measurableSet_ball).compl

/-- The precise finite-pole hypotheses needed for the measure calculation. -/
structure FluxData (ι : Type) [Fintype ι] where
  b : ι → ℂ
  a : ι → ℂ
  β : ι → ℂ
  b_inj : Injective b
  res : ∑ i, β i * a i = 0
  moment : ∑ i, β i * (1 + a i * b i) = 0

namespace FluxData
variable {ι : Type} [Fintype ι] (D : FluxData ι)

noncomputable def Q : ℂ → ℂ := pf D.b D.a D.β

lemma measurable_Q : Measurable D.Q := by unfold Q pf; fun_prop

lemma isBigO_Q : D.Q =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ) :=
  pf_isBigO D.res D.moment

lemma ae_good : ∀ᵐ z : ℂ, z ∉ range D.b :=
  (finite_range D.b).countable.ae_notMem volume

/-- `|Q|` minus its singular part. -/
noncomputable def err (ρ : ℝ) (x : ℂ) : ℝ :=
  ‖D.Q x‖ - ∑ i, ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x

lemma integrable_err {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j)) :
    Integrable (D.err ρ) := by
  classical
  set T : ι → ℂ → ℂ := fun j x => D.β j * (1 / (x - D.b j) ^ 2 + D.a j / (x - D.b j))
  set M : ℝ := ∑ j, ‖D.β j‖ * (1 / ρ ^ 2 + ‖D.a j‖ / ρ)
  have hM : 0 ≤ M := by positivity
  have hT : ∀ j x, ρ ≤ ‖x - D.b j‖ → ‖T j x‖ ≤ ‖D.β j‖ * (1 / ρ ^ 2 + ‖D.a j‖ / ρ) := by
    intro j x hx
    rw [norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_pow, norm_one]
    gcongr
  obtain ⟨C, hC⟩ := D.isBigO_Q.bound
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : ℂ, R ≤ ‖x‖ → ‖D.Q x‖ ≤ C * ‖‖x‖ ^ (-3 : ℝ)‖ := by
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hC
    exact ⟨R + 1, fun x hx => hR (by simp; linarith)⟩
  set K' : ℝ := |C| * 8 + M * (1 + max R 1) ^ 3
  set K : ι → ℝ := fun i => ‖D.β i * D.a i‖ + M * ρ
  have hK : ∀ i, 0 ≤ K i := fun i => by positivity
  set G : ℂ → ℝ := fun x => ∑ i, K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x
    + K' * (1 + ‖x‖) ^ (-3 : ℝ)
  have hG : Integrable G := by
    refine (integrable_finsetSum _ fun i _ => (integrable_inv_norm _ _).const_mul _).add ?_
    exact (integrable_one_add_norm (by simp; norm_num)).const_mul _
  have hmeas : Measurable (D.err ρ) := by
    refine D.measurable_Q.norm.sub (Finset.measurable_sum _ fun i _ => ?_)
    exact (Measurable.indicator (by fun_prop) measurableSet_ball).const_mul _
  refine hG.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [D.ae_good] with x hx
  have hind : ∀ i, 0 ≤ (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x :=
    fun i => indicator_nonneg (fun _ _ => by positivity) _
  have hx1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  by_cases h : ∃ i, x ∈ Metric.ball (D.b i) ρ
  · obtain ⟨i, hi⟩ := h
    have hxi : ‖x - D.b i‖ < ρ := mem_ball_iff_norm.1 hi
    have hx0 : 0 < ‖x - D.b i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hx ⟨i, h.symm⟩)
    have hfar : ∀ j, j ≠ i → ρ ≤ ‖x - D.b j‖ := by
      intro j hj
      have a1 := h1 j i hj
      have a2 := dist_triangle (D.b j) x (D.b i)
      rw [dist_comm (D.b j) x, dist_eq_norm x, dist_eq_norm x] at a2
      linarith
    have hs : ∑ j, ‖D.β j‖ * (Metric.ball (D.b j) ρ).indicator (fun x => 1 / ‖x - D.b j‖ ^ 2) x
        = ‖D.β i / (x - D.b i) ^ 2‖ := by
      rw [Finset.sum_eq_single i, indicator_of_mem hi, norm_div, norm_pow, mul_one_div]
      · intro j _ hj
        rw [indicator_of_notMem, mul_zero]
        rw [mem_ball_iff_norm]; exact not_lt.2 (hfar j hj)
      · simp
    have hQ : D.Q x - D.β i / (x - D.b i) ^ 2 = D.β i * D.a i / (x - D.b i) +
        ∑ j ∈ Finset.univ.erase i, T j x := by
      have : D.Q x = T i x + ∑ j ∈ Finset.univ.erase i, T j x :=
        (Finset.add_sum_erase _ (fun j => T j x) (Finset.mem_univ i)).symm
      rw [this]; simp only [T]; ring
    have hrest : ‖∑ j ∈ Finset.univ.erase i, T j x‖ ≤ M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj =>
        hT j x (hfar j (Finset.ne_of_mem_erase hj))).trans ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => by positivity
    calc ‖D.err ρ x‖ = |‖D.Q x‖ - ‖D.β i / (x - D.b i) ^ 2‖| := by rw [err, hs, Real.norm_eq_abs]
      _ ≤ ‖D.Q x - D.β i / (x - D.b i) ^ 2‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖D.β i * D.a i‖ / ‖x - D.b i‖ + M := by
        rw [hQ]; exact (norm_add_le _ _).trans (by rw [norm_div]; gcongr)
      _ ≤ K i * (1 / ‖x - D.b i‖) := by
        have : M ≤ M * ρ / ‖x - D.b i‖ := by
          rw [le_div_iff₀ hx0]; gcongr
        simp only [K]; rw [mul_one_div, add_div]; gcongr
      _ = K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x := by
        rw [indicator_of_mem hi]
      _ ≤ ∑ i, K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x :=
        Finset.single_le_sum (f := fun i => K i * (Metric.ball (D.b i) ρ).indicator
          (fun x => 1 / ‖x - D.b i‖) x) (fun j _ => mul_nonneg (hK j) (hind j)) (Finset.mem_univ i)
      _ ≤ G x := le_add_of_nonneg_right (by positivity)
  · push Not at h
    have hs : ∑ j, ‖D.β j‖ * (Metric.ball (D.b j) ρ).indicator (fun x => 1 / ‖x - D.b j‖ ^ 2) x = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [indicator_of_notMem (h j), mul_zero]
    have hfar : ∀ j, ρ ≤ ‖x - D.b j‖ := fun j => not_lt.1 fun h' => h j (mem_ball_iff_norm.2 h')
    have : ‖D.err ρ x‖ ≤ K' * (1 + ‖x‖) ^ (-3 : ℝ) := by
      rw [err, hs, sub_zero, norm_norm, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      by_cases hxR : max R 1 ≤ ‖x‖
      · have a1 := hR x ((le_max_left _ _).trans hxR)
        have a0 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hxR
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x),
          Real.rpow_natCast, Real.norm_of_nonneg (by positivity)] at a1
        have a2 : ‖D.Q x‖ * ‖x‖ ^ 3 ≤ |C| := by
          have : C * (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 3 = C := by field_simp
          exact ((mul_le_mul_of_nonneg_right a1 (by positivity)).trans this.le).trans (le_abs_self C)
        have a3 : (1 + ‖x‖) ^ 3 ≤ 8 * ‖x‖ ^ 3 := by
          calc (1 + ‖x‖) ^ 3 ≤ (2 * ‖x‖) ^ 3 := by gcongr; linarith
            _ = _ := by ring
        calc ‖D.Q x‖ * (1 + ‖x‖) ^ 3 ≤ ‖D.Q x‖ * (8 * ‖x‖ ^ 3) := by gcongr
          _ ≤ |C| * 8 := by linarith
          _ ≤ K' := le_add_of_nonneg_right (by positivity)
      · push Not at hxR
        have a1 : ‖D.Q x‖ ≤ M := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hT j x (hfar j))
        calc ‖D.Q x‖ * (1 + ‖x‖) ^ 3 ≤ M * (1 + max R 1) ^ 3 := by gcongr
          _ ≤ K' := le_add_of_nonneg_left (by positivity)
    refine this.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hind i)))

/-- Mass of `|Q|` off a set that is a small round ball near every pole. -/
lemma mass {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j))
    {A : Set ℂ} {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i ≤ ρ)
    (h : ∀ i, Metric.ball (D.b i) ρ ∩ A = Metric.ball (D.b i) (s i)) :
    IntegrableOn (fun x => ‖D.Q x‖) Aᶜ ∧ ∫ x in Aᶜ, ‖D.Q x‖ =
      (∫ x in Aᶜ, D.err ρ x) + ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / s i)) := by
  have hint : IntegrableOn (D.err ρ) Aᶜ := (D.integrable_err hρ h1).integrableOn
  have hset : ∀ i, Aᶜ ∩ Metric.ball (D.b i) ρ = Metric.ball (D.b i) ρ \ Metric.ball (D.b i) (s i) := by
    intro i; rw [← h i]; ext x; simp; tauto
  have hv : ∀ i, IntegrableOn (fun x => ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator
      (fun x => 1 / ‖x - D.b i‖ ^ 2) x) Aᶜ := by
    intro i
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_ball, IntegrableOn,
      Measure.restrict_restrict measurableSet_ball, inter_comm, hset]
    exact (annulus _ (hs i) (hs' i)).1
  have e : (fun x => ‖D.Q x‖) = fun x => D.err ρ x + ∑ i, ‖D.β i‖ *
      (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x := by
    funext x; simp [err]
  rw [e]
  refine ⟨hint.add (integrable_finsetSum Finset.univ fun i _ => hv i), ?_⟩
  rw [integral_add hint (integrable_finsetSum Finset.univ fun i _ => hv i), integral_finsetSum Finset.univ fun i _ => hv i]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul, setIntegral_indicator measurableSet_ball, hset, (annulus _ (hs i) (hs' i)).2]

end FluxData
end GeneralMultibrot.LevinFlux
