/- Degree-neutral actual capacity and area with multiplicity, adapted
from Kaarel Kurik, MLC/YzItf, YzE, YzJ, YzK (pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0). No assumed
rigidity or local connectivity. -/
module
public import GeneralMultibrot.ActualMetricQCLines
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal NNReal
namespace GeneralMultibrot.ActualParameterRingCapacity
set_option maxHeartbeats 5000000

def Cap : Prop := ∀ {F : Set ℂ} {a b : ℂ} {R : ℝ}, IsPreconnected F → a ∈ F → b ∈ F → a.re < b.re → 0 < R → ∀ u : ℂ → ℝ, Continuous u → (∀ z ∈ F, 1 ≤ u z) → (∀ z, R ≤ ‖z‖ → u z = 0) →
  (∀ᵐ x : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => u (x + y * I)) (-R) R) → ∀ v : ℂ → ℝ, Measurable v → (∀ᵐ x : ℝ, ∀ᵐ y : ℝ, |deriv (fun y : ℝ => u (x + y * I)) y| ≤ v (x + y * I)) →
  ENNReal.ofReal ((b.re - a.re) / (2 * R)) ≤ ∫⁻ z, ENNReal.ofReal (v z ^ 2)

/-- area by vertical lines -/
lemma lint_lines {g : ℂ → ENNReal} (hg : Measurable g) : ∫⁻ z, g z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g (x + y * I) := by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hg
  have h2 : Measurable fun a : ℝ × ℝ => g (Complex.measurableEquivRealProd.symm a) := hg.comp Complex.measurableEquivRealProd.symm.measurable
  rw [← h1, Measure.volume_eq_prod, lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 1
  exact Complex.mk_eq_add_mul_I x y

/-- the estimate on one line -/
lemma cap_line {R y₁ : ℝ} (hy : y₁ ∈ Ioo (-R) R) {w : ℝ → ℝ} (h0 : w (-R) = 0) (h1 : 1 ≤ w y₁) (hw : AbsolutelyContinuousOnInterval w (-R) R) {v : ℝ → ℝ} (hv : Measurable v) (hd : ∀ᵐ y, |deriv w y| ≤ v y) :
    ENNReal.ofReal (1 / (2 * R)) ≤ ∫⁻ y, ENNReal.ofReal (v y ^ 2) := by
  have hR : 0 < R := by linarith [hy.1, hy.2]
  have h2 : ∫ y in (-R)..y₁, deriv w y = w y₁ - w (-R) :=
    (hw.mono (by rw [uIcc_of_le hy.1.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hy.2.le)).integral_deriv_eq_sub
  rw [h0, sub_zero, intervalIntegral.integral_of_le hy.1.le] at h2
  have h3 : (1 : ENNReal) ≤ ∫⁻ y in Ioc (-R) y₁, ‖deriv w y‖ₑ := by
    refine le_trans ?_ (eNorm_integral_le_lintegral_eNorm _)
    rw [h2, Real.eNorm_eq_ofReal (by linarith), ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  set J := ∫⁻ y, ENNReal.ofReal (v y ^ 2) with hJ
  have h4 : ∫⁻ y in Ioc (-R) y₁, ‖deriv w y‖ₑ ≤ ENNReal.ofReal R * J + ENNReal.ofReal (1 / 2) := by
    calc ∫⁻ y in Ioc (-R) y₁, ‖deriv w y‖ₑ ≤ ∫⁻ y in Ioc (-R) R, ‖deriv w y‖ₑ := lintegral_mono_set (Ioc_subset_Ioc_right hy.2.le)
      _ ≤ ∫⁻ y in Ioc (-R) R, (ENNReal.ofReal R * ENNReal.ofReal (v y ^ 2) + ENNReal.ofReal (1 / (4 * R))) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hd] with y hy
        rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add (by positivity) (by positivity), Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal (hy.trans ?_)
        have h5 : 0 ≤ R * (v y - 1 / (2 * R)) ^ 2 := by positivity
        have h6 : R * (v y - 1 / (2 * R)) ^ 2 = R * v y ^ 2 + 1 / (4 * R) - v y := by field_simp; ring
        linarith
      _ = ENNReal.ofReal R * (∫⁻ y in Ioc (-R) R, ENNReal.ofReal (v y ^ 2)) + ENNReal.ofReal (1 / (4 * R)) * volume (Ioc (-R) R) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop), setLIntegral_const]
      _ ≤ ENNReal.ofReal R * J + ENNReal.ofReal (1 / 2) := by
        gcongr
        · exact setLIntegral_le_lintegral _ _
        · rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by field_simp; norm_num)
  have h5 := h3.trans h4
  by_cases hT : J = ⊤
  · rw [hT]; exact le_top
  rw [← ENNReal.ofReal_toReal hT] at h5 ⊢
  rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **The capacity lemma.** -/
theorem cap : Cap := by
  intro F a b R hF ha hb hab hR u hu hu1 hu0 hac v hv hd
  have hm : Measurable fun z => ENNReal.ofReal (v z ^ 2) := by fun_prop
  rw [lint_lines hm]
  have key : ∀ᵐ x : ℝ, x ∈ Ioo a.re b.re → ENNReal.ofReal (1 / (2 * R)) ≤ ∫⁻ y : ℝ, ENNReal.ofReal (v (x + y * I) ^ 2) := by
    filter_upwards [hac, hd] with x h1 h2 hx
    obtain ⟨p, hp, hpx⟩ := hF.intermediate_value ha hb continuous_re.continuousOn ⟨hx.1.le, hx.2.le⟩
    have e : (x : ℂ) + p.im * I = p := by rw [← hpx]; exact re_add_im p
    have hpR : ‖p‖ < R := by by_contra! h; have := hu1 p hp; rw [hu0 p h] at this; linarith
    refine cap_line (y₁ := p.im) (abs_lt.1 ((abs_im_le_norm p).trans_lt hpR)) ?_ (by rw [e]; exact hu1 p hp) h1 (v := fun y => v (x + y * I)) (hv.comp (by fun_prop)) h2
    refine hu0 _ ?_
    calc R = |((x : ℂ) + ((-R : ℝ) : ℂ) * I).im| := by simp [abs_of_pos hR]
      _ ≤ _ := abs_im_le_norm _
  calc ENNReal.ofReal ((b.re - a.re) / (2 * R)) = ∫⁻ _ in Ioo a.re b.re, ENNReal.ofReal (1 / (2 * R)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ∫⁻ x in Ioo a.re b.re, ∫⁻ y : ℝ, ENNReal.ofReal (v (x + y * I) ^ 2) := lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 key)
    _ ≤ _ := setLIntegral_le_lintegral _ _


/-- **change of variables with multiplicity** -/
theorem area_le {A : Set ℂ} (hA : MeasurableSet A) {F : ℂ → ℂ} {F' : ℂ → ℂ →L[ℝ] ℂ} (hd : ∀ z ∈ A, HasFDerivAt F (F' z) z) (hl : ∀ z ∈ A, ∃ U ∈ 𝓝 z, InjOn F U) {N : ℕ}
    (hN : ∀ y, {z ∈ A | F z = y}.encard ≤ N) {g : ℂ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z in A, ENNReal.ofReal |(F' z).det| * g (F z) ≤ N * ∫⁻ z, g z := by
  classical
  have hl' : ∀ z ∈ A, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn F U := fun z hz => by
    obtain ⟨U, hU, hi⟩ := hl z hz
    obtain ⟨V, hV, ho, hz⟩ := _root_.mem_nhds_iff.1 hU
    exact ⟨V, ho, hz, hi.mono hV⟩
  choose! U hUo hUz hUi using hl'
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A) (f := U) fun z hz => mem_nhdsWithin_of_mem_nhds ((hUo z hz).mem_nhds (hUz z hz))
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have htne : t.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h] at ht
    obtain ⟨z, hz⟩ := hAne; simpa using ht hz
  obtain ⟨e, he⟩ := htc.exists_eq_range htne
  have heA : ∀ i, e i ∈ A := fun i => htA (he ▸ mem_range_self i)
  set B : ℕ → Set ℂ := fun i => A ∩ disjointed (fun i => U (e i)) i with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i => hA.inter (MeasurableSet.disjointed (fun i => (hUo _ (heA i)).measurableSet) i)
  have hBi : ∀ i, InjOn F (B i) := fun i => (hUi _ (heA i)).mono (inter_subset_right.trans (disjointed_subset _ i))
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij => (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have hBA : A = ⋃ i, B i := by
    rw [hB, ← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun z hz => ?_).symm
    obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 (ht hz)
    rw [he] at hx; obtain ⟨i, rfl⟩ := hx
    exact mem_iUnion.2 ⟨i, hz'⟩
  have hBs : ∀ i, B i ⊆ A := fun i => inter_subset_left
  have hdi : ∀ i, ∀ z ∈ B i, HasFDerivWithinAt F (F' z) (B i) z := fun i z hz => (hd z (hBs i hz)).hasFDerivWithinAt
  have hIm : ∀ i, MeasurableSet (F '' B i) := fun i => measurable_image_of_fderivWithin (hBm i) (hdi i) (hBi i)
  calc ∫⁻ z in A, ENNReal.ofReal |(F' z).det| * g (F z) = ∑' i, ∫⁻ z in B i, ENNReal.ofReal |(F' z).det| * g (F z) := by
        conv_lhs => rw [hBA]
        exact lintegral_iUnion hBm hBd _
    _ = ∑' i, ∫⁻ y, (F '' B i).indicator g y := tsum_congr fun i => by
        rw [lintegral_indicator (hIm i), lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hBm i) (hdi i) (hBi i)]
    _ = ∫⁻ y, ∑' i, (F '' B i).indicator g y := (lintegral_tsum fun i => (hg.indicator (hIm i)).aemeasurable).symm
    _ ≤ ∫⁻ y, N * g y := lintegral_mono fun y => by
        refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
        have h1 : ∑ i ∈ Finset.range m, (F '' B i).indicator g y = ((Finset.range m).filter fun i => y ∈ F '' B i).card * g y := by
          rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : y ∈ F '' B i
          · rw [indicator_of_mem h, ite_eq_left h, one_mul]
          · rw [indicator_of_notMem h, ite_eq_right h, zero_mul]
        rw [h1]
        refine mul_le_mul_left ?_ (g y)
        have h2 : ∀ i, y ∈ F '' B i → ∃ z ∈ B i, F z = y := fun i h => h
        choose! p hp1 hp2 using h2
        have h3 : (((Finset.range m).filter fun i => y ∈ F '' B i) : Set ℕ).encard ≤ N := by
          have h4 : InjOn p ((Finset.range m).filter fun i => y ∈ F '' B i : Finset ℕ) := fun i hi j hj hij => by
            by_contra hne
            have hi' := hp1 i (Finset.mem_filter.1 hi).2; have hj' := hp1 j (Finset.mem_filter.1 hj).2
            exact disjoint_left.1 (hBd hne) hi' (hij ▸ hj')
          rw [← h4.encard_image]
          refine (encard_le_encard ?_).trans (hN y)
          rintro _ ⟨i, hi, rfl⟩
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨hBs i (hp1 i hi'), hp2 i hi'⟩
        rw [encard_coe_eq_coe_finsetCard] at h3
        exact_mod_cast h3
    _ = N * ∫⁻ z, g z := lintegral_const_mul _ hg

lemma ac_sum {ι : Type*} (T : Finset ι) {w : ι → ℝ → ℝ} {a b : ℝ} (h : ∀ i ∈ T, AbsolutelyContinuousOnInterval (w i) a b) : AbsolutelyContinuousOnInterval (fun y => ∑ i ∈ T, w i y) a b := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i T hi ih =>
    have h1 := (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h1.congr fun y _ => ?_
    simp [Finset.sum_insert hi]

/-- **the capacity of a nested sequence of rings** -/
theorem cap_sum {F : Set ℂ} {a b : ℂ} {R : ℝ} (hF : IsPreconnected F) (ha : a ∈ F) (hb : b ∈ F) (hab : a.re < b.re) (hR : 0 < R) {S : Set ℕ} {N : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C) {u v : ℕ → ℂ → ℝ}
    (hu : ∀ k ∈ S, Continuous (u k)) (hu1 : ∀ k ∈ S, ∀ z ∈ F, 1 ≤ u k z) (hu0 : ∀ k ∈ S, ∀ z, R ≤ ‖z‖ → u k z = 0)
    (hac : ∀ k ∈ S, ∀ᵐ x : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => u k (x + y * I)) (-R) R) (hv : ∀ k ∈ S, Measurable (v k))
    (hd : ∀ k ∈ S, ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, |deriv (fun y : ℝ => u k (x + y * I)) y| ≤ v k (x + y * I)) (hdis : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ z, v k z = 0 ∨ v k' z = 0)
    (hen : ∀ k ∈ S, ∫⁻ z, ENNReal.ofReal (v k z ^ 2) ≤ ENNReal.ofReal (C * N k)) : Summable fun k : S => (1 : ℝ) / N k := by
  classical
  refine summable_of_sum_le (c := 2 * R * C / (b.re - a.re)) (fun k => by positivity) fun T => ?_
  have hba : 0 < b.re - a.re := sub_pos.2 hab
  set σ := ∑ k ∈ T, (1 : ℝ) / N k with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun k _ => by positivity
  rcases hσ0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  set A : S → ℝ := fun k => (1 : ℝ) / N k / σ with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => by positivity
  have hA1 : ∑ k ∈ T, A k = 1 := by rw [← Finset.sum_div]; exact div_self h0.ne'
  have hae : ∀ {p : S → ℝ → Prop}, (∀ k, ∀ᵐ x, p k x) → ∀ᵐ x, ∀ k ∈ T, p k x := fun h => (Finset.eventually_all T).2 fun k _ => h k
  have h1 := cap (F := F) (R := R) hF ha hb hab hR (fun z => ∑ k ∈ T, A k * u k z) (continuous_finsetSum _ fun k _ => continuous_const.mul (hu k k.2))
    (fun z hz => by
      rw [← hA1]; exact Finset.sum_le_sum fun k _ => le_mul_of_one_le_right (hA0 k) (hu1 k k.2 z hz))
    (fun z hz => Finset.sum_eq_zero fun k _ => by rw [hu0 k k.2 z hz, mul_zero])
    (by
      filter_upwards [hae fun k : S => hac k k.2] with x hx
      exact ac_sum T fun k hk => (hx k hk).const_mul (A k))
    (fun z => ∑ k ∈ T, A k * v k z) (Finset.measurable_sum _ fun k _ => (hv k k.2).const_mul _)
    (by
      filter_upwards [hae fun k : S => hac k k.2, hae fun k : S => hd k k.2] with x hx hx'
      have h2 : ∀ᵐ y : ℝ, ∀ k ∈ T, DifferentiableAt ℝ (fun y : ℝ => u k (x + y * I)) y := by
        refine (Finset.eventually_all T).2 fun k hk => ?_
        have h3 : ∀ᵐ y : ℝ, y ≠ R ∧ y ≠ -R := by
          have := ((finite_singleton (-R)).insert R).measure_zero volume
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with y hy
          exact ⟨fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩
        filter_upwards [(hx k hk).ae_differentiableAt, h3] with y hy hy'
        by_cases hyR : |y| < R
        · refine hy ?_
          rw [uIcc_of_le (by linarith)]; exact ⟨(abs_lt.1 hyR).1.le, (abs_lt.1 hyR).2.le⟩
        · have h4 : R < |y| := lt_of_le_of_ne (not_lt.1 hyR) fun h => by
            rcases abs_cases y with ⟨h5, -⟩ | ⟨h5, -⟩
            · exact hy'.1 (by linarith)
            · exact hy'.2 (by linarith)
          have h5 : (fun y : ℝ => u k (x + y * I)) =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h4] with s hs
            refine hu0 k k.2 _ (le_trans (le_of_lt hs) ?_)
            have := abs_im_le_norm ((x : ℂ) + s * I); simpa using this
          exact (differentiableAt_const 0).congr_of_eventuallyEq h5
      have h3 : ∀ᵐ y : ℝ, ∀ k ∈ T, |deriv (fun y : ℝ => u k (x + y * I)) y| ≤ v k (x + y * I) := (Finset.eventually_all T).2 fun k hk => hx' k hk
      filter_upwards [h2, h3] with y hy hy'
      have h4 : HasDerivAt (fun y : ℝ => ∑ k ∈ T, A k * u k (x + y * I)) (∑ k ∈ T, A k * deriv (fun y : ℝ => u k (x + y * I)) y) y := by
        have := HasDerivAt.sum (u := T) fun k hk => ((hy k hk).hasDerivAt).const_mul (A k)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Finset.sum_apply])
      rw [h4.deriv]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul, abs_of_nonneg (hA0 k)]; exact mul_le_mul_of_nonneg_left (hy' k hk) (hA0 k))
  -- the energy
  have h2 : ∀ z, ENNReal.ofReal ((∑ k ∈ T, A k * v k z) ^ 2) = ∑ k ∈ T, ENNReal.ofReal (A k ^ 2) * ENNReal.ofReal (v k z ^ 2) := fun z => by
    have h3 : (∑ k ∈ T, A k * v k z) ^ 2 = ∑ k ∈ T, A k ^ 2 * v k z ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => ?_]
      · ring
      · rcases hdis k k.2 j j.2 (fun h => hj (Subtype.ext h.symm)) z with h | h <;> simp [h]
    rw [h3, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (by positivity)
  have h4 : ∫⁻ z, ENNReal.ofReal ((∑ k ∈ T, A k * v k z) ^ 2) ≤ ENNReal.ofReal (C / σ) := by
    simp only [h2]
    rw [lintegral_finsetSum' T fun (k : S) _ => (((hv k.1 k.2).pow_const 2).ennreal_ofReal.const_mul (ENNReal.ofReal (A k ^ 2))).aemeasurable]
    calc ∑ k ∈ T, ∫⁻ z, ENNReal.ofReal (A k ^ 2) * ENNReal.ofReal (v k z ^ 2) ≤ ∑ k ∈ T, ENNReal.ofReal (C / σ * A k) := Finset.sum_le_sum fun k _ => by
          rw [lintegral_const_mul _ ((hv k.1 k.2).pow_const 2).ennreal_ofReal]
          refine (mul_le_mul_right (hen k k.2) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp only [hA]
          rcases Nat.eq_zero_or_pos (N k) with h | h
          · simp [h]
          · have : (0 : ℝ) < N k := by exact_mod_cast h
            field_simp
      _ = ENNReal.ofReal (C / σ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (hA0 k), ← Finset.mul_sum, hA1, mul_one]
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h4)
  rw [div_le_div_iff₀ (by positivity) h0] at h5
  rw [le_div_iff₀ hba]; linarith


lemma cutoff {K U : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ (h : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L h ∧ (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧ (∀ y ∈ K, h y = 1) ∧ ∀ y, y ∉ U → h y = 0 := by
  obtain ⟨δ, hδ, h1⟩ := hK.exists_thickening_subset_open hU h
  refine ⟨fun y => max (1 - δ⁻¹ * infDist y K) 0, ⟨δ⁻¹, (inv_pos.2 hδ).le⟩, ?_, fun y => ⟨le_max_right _ _, max_le ?_ zero_le_one⟩, fun y hy => ?_, fun y hy => max_eq_right ?_⟩
  · refine LipschitzWith.max_const (LipschitzWith.of_dist_le_mul fun x y => ?_) 0
    have h2 := (lipschitz_infDist_pt K).dist_le_mul x y
    rw [Real.dist_eq] at h2 ⊢
    rw [show 1 - δ⁻¹ * infDist x K - (1 - δ⁻¹ * infDist y K) = -(δ⁻¹ * (infDist x K - infDist y K)) by ring, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hδ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hδ).le
    simpa using h2
  · have := mul_nonneg (inv_pos.2 hδ).le (infDist_nonneg (x := y) (s := K)); linarith
  · simp only [infDist_zero_of_mem hy, mul_zero, sub_zero]; exact max_eq_left zero_le_one
  · have h2 : δ ≤ infDist y K := not_lt.1 fun h3 => hy (h1 ((mem_thickening_iff_infDist_lt hne).2 h3))
    have := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hδ).le
    rw [inv_mul_cancel₀ hδ.ne'] at this; linarith


end GeneralMultibrot.ActualParameterRingCapacity
