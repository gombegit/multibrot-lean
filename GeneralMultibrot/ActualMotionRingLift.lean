/- Adapted from Kaarel Kurik, MLC/RingDB.lean elementary length-area and RingDD.lean §§3–4, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Direct immersed annular strip comparison for actual degree-independent motion using its sharp analytic bound; no prior ring-QC premise. -/
module
public import GeneralMultibrot.ActualMetricQCLines
public import GeneralMultibrot.ActualMotionAnalyticLift
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMotionBersDifferential
open GeneralMultibrot.ActualMetricQCCore
set_option maxHeartbeats 3500000
/-- Vertical strip used for true immersed ring coordinates. -/
def vstrip (m : ℝ) : Set ℂ := re ⁻¹' Ioo 0 m
lemma isOpen_vstrip {m : ℝ} : IsOpen (vstrip m) := isOpen_Ioo.preimage continuous_re
/-- **the length-area inequality** -/
theorem cs_area {Φ : ℂ → ℂ} {Q : Set ℂ} (hQ : MeasurableSet Q) (hi : InjOn Φ Q) {κ A q lam : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hq : 0 < q) (hl : 0 < lam)
    (hd : ∀ᵐ z : ℂ, z ∈ Q → DifferentiableAt ℝ Φ z ∧ ‖fderiv ℝ Φ z 1‖ ^ 2 ≤ κ * |(fderiv ℝ Φ z).det|) (hvQ : volume Q ≤ ENNReal.ofReal q) (hvA : volume (Φ '' Q) ≤ ENNReal.ofReal A)
    (hlow : ENNReal.ofReal lam ≤ ∫⁻ z in Q, ENNReal.ofReal ‖fderiv ℝ Φ z 1‖) : lam ^ 2 ≤ κ * A * q := by
  set t := lam / q with ht'
  have ht : 0 < t := by positivity
  have h1 : ∫⁻ z in Q, ENNReal.ofReal |(fderiv ℝ Φ z).det| ≤ ENNReal.ofReal A := by
    set s := Q ∩ {z | DifferentiableAt ℝ Φ z}
    have hs : MeasurableSet s := hQ.inter (measurableSet_of_differentiableAt ℝ Φ)
    have e1 : s =ᵐ[volume] Q := by
      filter_upwards [hd] with z hz
      exact ⟨fun h => h.1, fun h => ⟨h, (hz h).1⟩⟩
    rw [← setLIntegral_congr e1, lintegral_abs_det_fderiv_eq_addHaar_image volume hs (fun z hz => hz.2.hasFDerivAt.hasFDerivWithinAt) (hi.mono inter_subset_left)]
    exact (measure_mono (image_mono inter_subset_left)).trans hvA
  have h2 : ∀ᵐ z : ℂ, z ∈ Q → ENNReal.ofReal ‖fderiv ℝ Φ z 1‖ ≤ ENNReal.ofReal (1 / (2 * t) * κ) * ENNReal.ofReal |(fderiv ℝ Φ z).det| + ENNReal.ofReal (t / 2) := by
    filter_upwards [hd] with z hz hzQ
    obtain ⟨-, h3⟩ := hz hzQ
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set g := ‖fderiv ℝ Φ z 1‖
    have h4 : 1 / (2 * t) * g ^ 2 + t / 2 - g = (g - t) ^ 2 / (2 * t) := by field_simp; ring
    have h5 : 0 ≤ (g - t) ^ 2 / (2 * t) := by positivity
    have h6 : 1 / (2 * t) * g ^ 2 ≤ 1 / (2 * t) * (κ * |(fderiv ℝ Φ z).det|) := by gcongr
    linarith
  have h3 : ENNReal.ofReal lam ≤ ENNReal.ofReal (1 / (2 * t) * κ * A + t / 2 * q) := by
    refine (hlow.trans (setLIntegral_mono_ae' hQ h2)).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * t) * κ)]; gcongr
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ t / 2)]; gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h5 : 1 / (2 * t) * κ * A + t / 2 * q = (κ * A * q / lam + lam) / 2 := by rw [ht']; field_simp
  rw [h5] at h4
  have h6 : lam ≤ κ * A * q / lam := by linarith
  rw [le_div_iff₀ hl] at h6
  linarith

/-- the open rectangle -/
def Box (a b c d : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d}

lemma Box_open (a b c d : ℝ) : IsOpen (Box a b c d) := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

lemma ln_mem_Box {a b c d x y : ℝ} : ln y x ∈ Box a b c d ↔ x ∈ Ioo a b ∧ y ∈ Ioo c d := by simp [Box]

lemma Box_volume {a b : ℝ} (c d : ℝ) (hab : a ≤ b) : volume (Box a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [← ln_mp.measure_preimage (Box_open a b c d).measurableSet.nullMeasurableSet]
  have : (fun p : ℝ × ℝ => ln p.1 p.2) ⁻¹' Box a b c d = Ioo c d ×ˢ Ioo a b := by ext p; rw [mem_preimage, ln_mem_Box, mem_prod, and_comm]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ENNReal.ofReal_mul (by linarith), mul_comm]

lemma box_low {g : ℂ → ℝ≥0∞} (hg : Measurable g) {a b c d ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ᵐ y : ℝ, y ∈ Ioo c d → ENNReal.ofReal ℓ ≤ ∫⁻ x in Ioo a b, g (ln y x)) :
    ENNReal.ofReal (ℓ * (d - c)) ≤ ∫⁻ z in Box a b c d, g z := by
  have hB := (Box_open a b c d).measurableSet
  have hm := hg.indicator hB
  rw [← lintegral_indicator hB, ← ln_mp.lintegral_comp hm, Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × ℝ => (Box a b c d).indicator g (ln p.1 p.2)) (hm.comp ln_mp.measurable).aemeasurable]
  calc ENNReal.ofReal (ℓ * (d - c)) = ∫⁻ _ in Ioo c d, ENNReal.ofReal ℓ := by rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hℓ]
    _ ≤ ∫⁻ y in Ioo c d, ∫⁻ x, (Box a b c d).indicator g (ln y x) := by
        refine setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards [h] with y hy hyI
        refine (hy hyI).trans (le_of_eq ?_)
        rw [← lintegral_indicator measurableSet_Ioo]
        congr 1; funext x
        by_cases hx : x ∈ Ioo a b
        · rw [indicator_of_mem hx, indicator_of_mem (ln_mem_Box.2 ⟨hx, hyI⟩)]
        · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (ln_mem_Box.1 h).1]
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma hasDerivAt_ln (y x : ℝ) : HasDerivAt (ln y) 1 x := by
  have e : ln y = fun x => ofRealCLM x + (y : ℂ) * I := rfl
  rw [e]; simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)

/-! ## 3. Lengths of the images of segments, areas modulo a period -/

/-- a real function that is dominated by an absolutely continuous one -/
lemma ac_of_le {g : ℝ → ℂ} {u : ℝ → ℝ} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b) (h : ∀ x y, |u x - u y| ≤ ‖g x - g y‖) : AbsolutelyContinuousOnInterval u a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h2⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlt => (Finset.sum_le_sum fun i hi => ?_).trans_lt (h2 E hE hlt)⟩
  rw [Real.dist_eq, dist_eq_norm]; exact h _ _

/-- on almost every horizontal segment the change of the imaginary part is at most the length of the image -/
lemma line_im {N : Set ℂ} {Φ : ℂ → ℂ} {H : ℝ} (hG : MQc N Φ H) {a b c d : ℝ} (hab : a ≤ b) (hN : ∀ y ∈ Ioo c d, ∀ x ∈ Icc a b, ln y x ∈ N) :
    ∀ᵐ y : ℝ, y ∈ Ioo c d → ENNReal.ofReal |(Φ (ln y b)).im - (Φ (ln y a)).im| ≤ ∫⁻ x in Ioo a b, ENNReal.ofReal ‖fderiv ℝ Φ (ln y x) 1‖ := by
  have hA : ∀ᵐ y : ℝ, ∀ q : ℚ × ℚ × ℚ, (0 : ℝ) < q.2.2 → closedBall (ln q.2.1 q.1) (3 * (q.2.2 : ℝ)) ⊆ N → |y - q.2.1| ≤ q.2.2 →
      AbsolutelyContinuousOnInterval (fun x => Φ (ln y x)) ((q.1 : ℝ) - q.2.2) ((q.1 : ℝ) + q.2.2) := ae_all_iff.2 fun q => by
    by_cases hq : (0 : ℝ) < q.2.2 ∧ closedBall (ln q.2.1 q.1) (3 * (q.2.2 : ℝ)) ⊆ N
    · filter_upwards [hG.ac_line hq.1 hq.2] with y hy _ _ h
      simpa using hy (by simpa using h)
    · exact Eventually.of_forall fun y k1 k2 => absurd ⟨k1, k2⟩ hq
  have hB : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), ln p.1 p.2 ∈ N → DifferentiableAt ℝ Φ (ln p.1 p.2) := ln_mp.quasiMeasurePreserving.ae hG.ae_diff
  filter_upwards [hA, Measure.ae_ae_of_ae_prod hB] with y k1 k2 hy
  have hle : ∀ p q : ℂ, |p.im - q.im| ≤ ‖p - q‖ := fun p q => by rw [← sub_im]; exact abs_im_le_norm _
  refine (change_le (u := fun x => (Φ (ln y x)).im) hab fun x hx => ?_).trans ?_
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG.isOpen _ (hN y hy x hx)
    obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 5 by positivity)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < x + s by linarith)
    obtain ⟨q', p1, p2⟩ := exists_rat_btwn (show y < y + s by linarith)
    have hsub : closedBall (ln q' q) (3 * (s : ℝ)) ⊆ N := by
      refine (fun z hz => hball ?_)
      have h3 := ln_mem (z₀ := ln y x) (s := s) (x := q) (y := q') (by rw [ln_re, abs_le]; constructor <;> linarith) (by rw [ln_im, abs_le]; constructor <;> linarith)
      rw [mem_closedBall] at hz h3
      rw [mem_ball]
      linarith [dist_triangle z (ln q' q) (ln y x)]
    exact ⟨q - s, q + s, by linarith, by linarith, ac_of_le (k1 (q, q', s) s1 hsub (by rw [abs_le]; constructor <;> linarith)) fun _ _ => hle _ _⟩
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_mono_ae' measurableSet_Ioc ?_
    filter_upwards [k2] with x hx hxI
    have h2 := (hx (hN y hy x (Ioc_subset_Icc_self hxI))).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_ln y x)
    have h3 : HasDerivAt (fun x => (Φ (ln y x)).im) (fderiv ℝ Φ (ln y x) 1).im x := imCLM.hasFDerivAt.comp_hasDerivAt x h2
    rw [h3.deriv, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (abs_im_le_norm _)

/-- the area of a part of a strip that is disjoint from its translates -/
lemma vol_strip {B : Set ℂ} (hB : MeasurableSet B) {m : ℝ} (hBm : B ⊆ vstrip m) (h : ∀ z ∈ B, ∀ w ∈ B, ∀ j : ℤ, w = z + j * (2 * π * I) → j = 0) :
    volume B ≤ ENNReal.ofReal (2 * π * m) := by
  have hp := Real.pi_pos
  have h2 : (0 : ℝ) < 2 * π := by positivity
  let Y : ℤ → Set ℂ := fun j => im ⁻¹' Ico (2 * π * j) (2 * π * (j + 1))
  have hY : ∀ j, MeasurableSet (Y j) := fun j => measurable_im measurableSet_Ico
  have him : ∀ (z : ℂ) (j : ℤ), (z + j * (2 * π * I)).im = z.im + 2 * π * j ∧ (z + j * (2 * π * I)).re = z.re := fun z j => by
    constructor
    · simp; ring
    · simp
  have hU : B = ⋃ j, B ∩ Y j := by
    rw [← inter_iUnion]; refine (inter_eq_left.2 fun z _ => mem_iUnion.2 ⟨⌊z.im / (2 * π)⌋, ?_⟩).symm
    have h3 := Int.floor_le (z.im / (2 * π)); have h4 := Int.lt_floor_add_one (z.im / (2 * π))
    rw [le_div_iff₀ h2] at h3; rw [div_lt_iff₀ h2] at h4
    exact ⟨by linarith, by linarith⟩
  have hdis : Pairwise (Disjoint on fun j : ℤ => (fun z : ℂ => z + j * (2 * π * I)) ⁻¹' (B ∩ Y j)) := fun i j hij => disjoint_left.2 fun z hz hz' => by
    have := h _ hz.1 _ hz'.1 (j - i) (by push_cast; ring)
    exact hij (by omega)
  calc volume B ≤ ∑' j, volume (B ∩ Y j) := by conv_lhs => rw [hU]
                                               exact measure_iUnion_le _
    _ = ∑' j : ℤ, volume ((fun z : ℂ => z + j * (2 * π * I)) ⁻¹' (B ∩ Y j)) := by congr 1; funext j; rw [measure_preimage_add_right]
    _ = volume (⋃ j : ℤ, (fun z : ℂ => z + j * (2 * π * I)) ⁻¹' (B ∩ Y j)) := (measure_iUnion hdis fun j => (measurable_add_const _) (hB.inter (hY j))).symm
    _ ≤ volume ({z : ℂ | z.re ∈ Ioo 0 m ∧ z.im ∈ Ico 0 (2 * π)}) := by
        refine measure_mono (iUnion_subset fun j z hz => ⟨?_, ?_⟩)
        · have h3 : (z + j * (2 * π * I)).re ∈ Ioo 0 m := hBm hz.1
          rwa [(him z j).2] at h3
        · have h3 : (z + j * (2 * π * I)).im ∈ Ico (2 * π * j) (2 * π * (j + 1)) := hz.2
          rw [(him z j).1] at h3
          exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    _ = ENNReal.ofReal (2 * π * m) := by
        have e : {z : ℂ | z.re ∈ Ioo 0 m ∧ z.im ∈ Ico 0 (2 * π)} = Ioo 0 m ×ℂ Ico 0 (2 * π) := rfl
        rw [e, ← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv]
        have e2 : measurableEquivRealProd.symm ⁻¹' (Ioo 0 m ×ℂ Ico 0 (2 * π)) = Ioo 0 m ×ˢ Ico 0 (2 * π) := by ext p; rfl
        rw [e2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ico, sub_zero, sub_zero, mul_comm, ← ENNReal.ofReal_mul h2.le]

/-! ## 4. The ring inequality -/

/-- a translation by a multiple of the period -/
lemma per_mul {G : ℂ → ℂ} {N : Set ℂ} {p c : ℂ} (hN : ∀ z ∈ N, z + p ∈ N) (hN' : ∀ z ∈ N, z - p ∈ N) (h : ∀ z ∈ N, G (z + p) = G z + c) {z : ℂ} (hz : z ∈ N) (j : ℤ) : z + j * p ∈ N ∧ G (z + j * p) = G z + j * c := by
  induction j using Int.induction_on with
  | zero => simpa using hz
  | succ n ih =>
    have e : z + ((n : ℤ) + 1 : ℤ) * p = z + (n : ℤ) * p + p := by push_cast; ring
    rw [e]; exact ⟨hN _ ih.1, by rw [h _ ih.1, ih.2]; push_cast; ring⟩
  | pred n ih =>
    have e : z + (-(n : ℤ) - 1 : ℤ) * p = z + (-(n : ℤ) : ℤ) * p - p := by push_cast; ring
    have h1 := hN' _ ih.1
    rw [e]
    refine ⟨h1, ?_⟩
    have h2 := h _ h1
    rw [sub_add_cancel, ih.2] at h2
    push_cast at h2 ⊢; linear_combination -h2

/-- **the conclusion of `Annul.RingQc`, from the analytic definition** -/
theorem ring_lift {κ S : ℝ} {h : ℂ ≃ₜ ℂ} (hκ : 0 ≤ κ) (hS : 0 ≤ S) (hq : WQ h S) (hA : An κ h) {m m' : ℝ} {q q' G : ℂ → ℂ} (hm : 0 < m) (hm' : 0 < m')
    (q1 : DifferentiableOn ℂ q (vstrip m)) (q2 : ∀ s ∈ vstrip m, deriv q s ≠ 0)
    (q1' : DifferentiableOn ℂ q' (vstrip m')) (q2' : ∀ s ∈ vstrip m', deriv q' s ≠ 0)
    (g1 : ContinuousOn G (vstrip m)) (g2 : InjOn G (vstrip m)) (g3 : MapsTo G (vstrip m) (vstrip m')) (g4 : ∀ s ∈ vstrip m, q' (G s) = h (q s))
    (g5 : (∀ s ∈ vstrip m, G (s + 2 * π * I) = G s + 2 * π * I) ∨ ∀ s ∈ vstrip m, G (s + 2 * π * I) = G s - 2 * π * I) : m ≤ κ * m' := by
  have hp := Real.pi_pos
  have h2p : (0 : ℝ) < 2 * π := by positivity
  set N : Set ℂ := {z | z.im ∈ Ioo (-m) 0} with hN
  have hNo : IsOpen N := isOpen_Ioo.preimage continuous_im
  have hre : ∀ z : ℂ, (I * z).re = -z.im := fun z => by simp
  have hmem : MapsTo (fun z => I * z) N (vstrip m) := fun z hz => by
    change (I * z).re ∈ Ioo 0 m
    rw [hre]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  set Γ : ℂ → ℂ := fun z => G (I * z)
  have l : Lift h N (vstrip m') (fun z => q (I * z)) q' Γ := by
    refine ⟨hNo, isOpen_vstrip, q1.comp (by fun_prop) hmem, fun z hz => ?_, q1', q2', g1.comp (by fun_prop) hmem, fun z hz => g3 (hmem hz), fun z hz => g4 _ (hmem hz)⟩
    have k1 := (q1.differentiableAt (isOpen_vstrip.mem_nhds (hmem hz))).hasDerivAt
    have k2 : HasDerivAt (fun z : ℂ => I * z) I z := by simpa using (hasDerivAt_id z).const_mul I
    rw [show (fun z => q (I * z)) = q ∘ fun z => I * z from rfl, (k1.comp z k2).deriv]; exact mul_ne_zero (q2 _ (hmem hz)) I_ne_zero
  have hi : InjOn Γ N := fun z hz w hw e => mul_left_cancel₀ I_ne_zero (g2 (hmem hz) (hmem hw) e)
  have hM := l.mqc hi hS hq
  obtain ⟨σ, hσ, hper⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ N, Γ (z + 2 * π) = Γ z + σ * (2 * π * I) := by
    have e : ∀ z : ℂ, I * (z + 2 * π) = I * z + 2 * π * I := fun z => by ring
    rcases g5 with g5 | g5
    · exact ⟨1, Or.inl rfl, fun z hz => by simp only [Γ]; rw [e, g5 _ (hmem hz)]; push_cast; ring⟩
    · exact ⟨-1, Or.inr rfl, fun z hz => by simp only [Γ]; rw [e, g5 _ (hmem hz)]; push_cast; ring⟩
  have hNp : ∀ z ∈ N, z + 2 * π ∈ N := fun z hz => by
    have : (z + 2 * π).im = z.im := by simp
    change (z + 2 * π).im ∈ Ioo (-m) 0; rw [this]; exact hz
  have hNp' : ∀ z ∈ N, z - 2 * π ∈ N := fun z hz => by
    have : (z - 2 * π).im = z.im := by simp
    change (z - 2 * π).im ∈ Ioo (-m) 0; rw [this]; exact hz
  have hQN : Box 0 (2 * π) (-m) 0 ⊆ N := fun z hz => hz.2
  have hσσ : (σ : ℂ) * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hkey : (2 * π * m) ^ 2 ≤ κ * (2 * π * m') * (2 * π * m) := by
    refine cs_area (Φ := Γ) (Box_open 0 (2 * π) (-m) 0).measurableSet (hi.mono hQN) hκ (by positivity) (by positivity) (by positivity) ?_ (by rw [Box_volume _ _ h2p.le]; simp) ?_ ?_
    · filter_upwards [l.an hA] with z hz hzQ using hz (hQN hzQ)
    · refine vol_strip ?_ ?_ ?_
      · exact (IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (Box_open 0 (2 * π) (-m) 0) (l.cont.mono hQN) (hi.mono hQN) rfl).measurableSet
      · rintro _ ⟨z, hz, rfl⟩; exact l.maps (hQN hz)
      · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ j hj
        obtain ⟨k1, k2⟩ := per_mul (G := Γ) (p := 2 * π) hNp hNp' hper (hQN hz) (j * σ)
        have k3 : w = z + (j * σ : ℤ) * (2 * π) := hi (hQN hw) k1 (by rw [k2, hj]; push_cast; linear_combination (-(j : ℂ) * (2 * π * I)) * hσσ)
        have k4 : w.re = z.re + (j * σ : ℤ) * (2 * π) := by
          rw [k3, show ((j * σ : ℤ) : ℂ) * (2 * π) = (((j * σ : ℤ) * (2 * π) : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]
        have k5 : (-1 : ℝ) < (j * σ : ℤ) := by
          by_contra! hcon
          nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
        have k6 : ((j * σ : ℤ) : ℝ) < 1 := by
          by_contra! hcon
          nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
        have k7 : j * σ = 0 := by
          have a1 : -1 < j * σ := by exact_mod_cast k5
          have a2 : j * σ < 1 := by exact_mod_cast k6
          omega
        rcases hσ with h | h <;> rw [h] at k7 <;> omega
    · have hb := box_low (g := fun z => ENNReal.ofReal ‖fderiv ℝ Γ z 1‖) (a := 0) (b := 2 * π) (c := -m) (d := 0) (ℓ := 2 * π) (measurable_fderiv_apply_const ℝ Γ 1).norm.ennreal_ofReal h2p.le ?_
      · rwa [zero_sub, neg_neg] at hb
      · filter_upwards [line_im hM (a := 0) (b := 2 * π) (c := -m) (d := 0) h2p.le fun y hy x _ => by change (ln y x).im ∈ Ioo (-m) 0; rw [ln_im]; exact hy] with y hy hyI
        refine le_trans (le_of_eq ?_) (hy hyI)
        have k1 : ln y (2 * π) = ln y 0 + 2 * π := by simp [ln]; ring
        have k2 : ln y 0 ∈ N := by change (ln y 0).im ∈ Ioo (-m) 0; rw [ln_im]; exact hyI
        have k3 : (Γ (ln y 0) + σ * (2 * π * I)).im - (Γ (ln y 0)).im = σ * (2 * π) := by simp
        rw [k1, hper _ k2, k3, abs_mul, abs_of_pos h2p]
        rcases hσ with h | h <;> rw [h] <;> simp
  refine le_of_mul_le_mul_left ?_ (show 0 < (2 * π) ^ 2 * m by positivity)
  linarith


end GeneralMultibrot.ActualMotionBersDifferential
