/-
Private general-degree Multibrot formalization, bounded satellite Phase B.

Reference/adaptation: Kaarel Kurik, mandelbrot-mlc, pinned revision
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/AnnulA.lean
(mean_shift, adapted to unit period and arbitrary degree), MLC/WdA.lean
(schwarzAnn_deg), MLC/WdB.lean (width_level), Apache-2.0.
The analytic inequality below is proved directly by Cauchy–Goursat, not by
assuming a pre-existing covering law. The exact width law additionally assumes
uniform approach to the two distinct ends in normalized coordinates. No
construction of the actual dynamic-plane collar or Galois cover is claimed.
-/
module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Complex
open scoped BigOperators

namespace GeneralMultibrot.BoundedCoverWidth

/-- Vertical strip with deck translation by `I`. -/
def verticalStrip (h : ℝ) : Set ℂ := Complex.re ⁻¹' Ioo 0 h

noncomputable def meanReal (g : ℂ → ℂ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (g ((x : ℂ) + y * I)).re

/-- A holomorphic map of strips of arbitrary real translation index has
    affine averaged real part, as forced by a rectangular Cauchy integral. -/
theorem mean_real_shift {h degree : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (verticalStrip h))
    (hper : ∀ s ∈ verticalStrip h,
      g (s + I) = g s + (degree : ℂ) * I)
    {x x' : ℝ} (hx : x ∈ Ioo 0 h) (hx' : x' ∈ Ioo 0 h) :
    meanReal g x' - meanReal g x = degree * (x' - x) := by
  have hsub : uIcc x x' ⊆ Ioo 0 h := ordConnected_Ioo.uIcc_subset hx hx'
  have hrect : uIcc x x' ×ℂ uIcc (0 : ℝ) 1 ⊆ verticalStrip h := fun s hs => hsub hs.1
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn g ((x : ℂ) + (0 : ℝ) * I)
    ((x' : ℂ) + (1 : ℝ) * I) (by simpa using hg.mono hrect)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add] at hC
  have htop : (∫ u : ℝ in x..x', g (u + (1 : ℝ) * I)) =
      (∫ u : ℝ in x..x', g (u + (0 : ℝ) * I)) +
      ((x' - x : ℝ) : ℂ) * ((degree : ℂ) * I) := by
    have e : ∀ u ∈ uIcc x x', g (u + (1 : ℝ) * I) =
        g (u + (0 : ℝ) * I) + (degree : ℂ) * I := fun u hu => by
      have hp := hper ((u : ℂ) + (0 : ℝ) * I) (by simpa [verticalStrip] using hsub hu)
      simpa using hp
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add]
    · simp; ring
    · refine ContinuousOn.intervalIntegrable (hg.continuousOn.comp (by fun_prop) fun u hu => ?_)
      simpa [verticalStrip] using hsub hu
    · exact intervalIntegrable_const
  rw [htop] at hC
  have hi : ∀ a ∈ Ioo 0 h, IntervalIntegrable (fun y : ℝ => g (a + y * I))
      MeasureTheory.volume 0 1 := fun a ha =>
    ContinuousOn.intervalIntegrable (hg.continuousOn.comp (by fun_prop) fun u hu => by
      simpa [verticalStrip] using ha)
  have hr : ∀ a ∈ Ioo 0 h, meanReal g a =
      (∫ y in (0 : ℝ)..1, g (a + y * I)).re := fun a ha =>
    Complex.reCLM.intervalIntegral_comp_comm (hi a ha)
  rw [hr x hx, hr x' hx']
  have h2 := congrArg Complex.im hC
  simp at h2
  linarith

lemma mean_real_integrable {h : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (verticalStrip h)) {x : ℝ} (hx : x ∈ Ioo 0 h) :
    IntervalIntegrable (fun y : ℝ => (g ((x : ℂ) + y * I)).re) MeasureTheory.volume 0 1 :=
  ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn
    (hg.continuousOn.comp (by fun_prop) fun y hy => by simpa [verticalStrip] using hx))

lemma mean_real_bounds {h k : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (verticalStrip h))
    (hm : MapsTo g (verticalStrip h) (verticalStrip k))
    {x : ℝ} (hx : x ∈ Ioo 0 h) : 0 ≤ meanReal g x ∧ meanReal g x ≤ k := by
  have hi := mean_real_integrable hg hx
  have hb : ∀ y : ℝ, 0 < (g ((x : ℂ) + y * I)).re ∧ (g ((x : ℂ) + y * I)).re < k :=
    fun y => hm (by simpa [verticalStrip] using hx)
  constructor
  · have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      zero_le_one (intervalIntegrable_const (c := (0 : ℝ))) hi fun y _ => (hb y).1.le
    simpa [meanReal] using this
  · have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      zero_le_one hi (intervalIntegrable_const (c := k)) fun y _ => (hb y).2.le
    simpa [meanReal] using this

/-- Schwarz inequality for a normalized annular holomorphic map of any positive
    degree. The width downstairs times degree is at most the source width;
    no boundary continuity or local connectivity is used. -/
theorem strip_degree_bound {h k degree : ℝ} {g : ℂ → ℂ}
    (hh : 0 < h) (hd : 0 < degree)
    (hg : DifferentiableOn ℂ g (verticalStrip h))
    (hm : MapsTo g (verticalStrip h) (verticalStrip k))
    (hper : ∀ s ∈ verticalStrip h,
      g (s + I) = g s + (degree : ℂ) * I) :
    degree * h ≤ k := by
  by_contra! hn
  set δ := min (h / 4) ((degree * h - k) / (4 * degree))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.2 hn) (by positivity))
  have hδh : δ ≤ h / 4 := min_le_left _ _
  have hδk : δ ≤ (degree * h - k) / (4 * degree) := min_le_right _ _
  have hmul := (le_div_iff₀ (by positivity : 0 < 4 * degree)).1 hδk
  have hx : δ ∈ Ioo 0 h := ⟨hδ, by linarith⟩
  have hy : h - δ ∈ Ioo 0 h := ⟨by linarith, by linarith⟩
  have a := mean_real_bounds hg hm hx
  have b := mean_real_bounds hg hm hy
  have s := mean_real_shift hg hper hx hy
  nlinarith

/-- Explicit two-end condition in normalized annular coordinates, without any
    extension to physical boundary continua. This is the condition required
    in addition to positive winding for a genuine full annular covering. -/
def PreservesEnds (h k : ℝ) (g : ℂ → ℂ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ s ∈ verticalStrip h, s.re < δ → (g s).re ≤ ε) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ s ∈ verticalStrip h, h - δ < s.re → k - ε ≤ (g s).re)

/-- Exact height law for an end-preserving holomorphic annular covering in
    universal-strip coordinates, derived from the mean identity. -/
theorem strip_cover_height {h k degree : ℝ} {g : ℂ → ℂ}
    (hh : 0 < h) (hd : 0 < degree)
    (hg : DifferentiableOn ℂ g (verticalStrip h))
    (hm : MapsTo g (verticalStrip h) (verticalStrip k))
    (hper : ∀ s ∈ verticalStrip h,
      g (s + I) = g s + (degree : ℂ) * I)
    (hend : PreservesEnds h k g) : degree * h = k := by
  apply le_antisymm (strip_degree_bound hh hd hg hm hper)
  by_contra! hn
  set ε := (k - degree * h) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨a, ha, hl⟩ := hend.1 ε hε
  obtain ⟨b, hb, hu⟩ := hend.2 ε hε
  set x := min a (h / 4) / 2
  set y := h - min b (h / 4) / 2
  have hxpos : 0 < x := div_pos (lt_min ha (by positivity)) (by positivity)
  have hypos : 0 < min b (h / 4) / 2 := div_pos (lt_min hb (by positivity)) (by positivity)
  have hxl : x < a := by dsimp [x]; linarith [min_le_left a (h / 4)]
  have hyu : h - b < y := by dsimp [y]; linarith [min_le_left b (h / 4)]
  have hx : x ∈ Ioo 0 h := ⟨hxpos, by dsimp [x]; linarith [min_le_right a (h / 4)]⟩
  have hy : y ∈ Ioo 0 h := ⟨by dsimp [y]; linarith [min_le_right b (h / 4)], by dsimp [y]; linarith⟩
  have hlo : meanReal g x ≤ ε := by
    have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      zero_le_one (mean_real_integrable hg hx) (intervalIntegrable_const (c := ε))
      fun t _ => hl ((x : ℂ) + t * I) (by simpa [verticalStrip] using hx) (by simpa using hxl)
    simpa [meanReal] using this
  have hup : k - ε ≤ meanReal g y := by
    have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      zero_le_one (intervalIntegrable_const (c := k - ε)) (mean_real_integrable hg hy)
      fun t _ => hu ((y : ℂ) + t * I) (by simpa [verticalStrip] using hy) (by simpa using hyu)
    simpa [meanReal] using this
  have s := mean_real_shift hg hper hx hy
  have hh' : y - x < h := by linarith [hy.2, hx.1]
  have sm := mul_lt_mul_of_pos_left hh' hd
  dsimp [ε] at hlo hup
  linarith

/-- Width is the reciprocal strip height (unit deck period). A degree `e`
    annular covering therefore lifts the width by exactly `e`. -/
theorem strip_cover_width {h k : ℝ} {e : ℕ} {g : ℂ → ℂ}
    (hh : 0 < h) (he : 0 < e)
    (hg : DifferentiableOn ℂ g (verticalStrip h))
    (hm : MapsTo g (verticalStrip h) (verticalStrip k))
    (hper : ∀ s ∈ verticalStrip h,
      g (s + I) = g s + (e : ℂ) * I)
    (hend : PreservesEnds h k g) :
    1 / h = (e : ℝ) * (1 / k) := by
  have hr : (0 : ℝ) < e := by exact_mod_cast he
  have hper' : ∀ s ∈ verticalStrip h, g (s + I) = g s + (((e : ℝ) : ℂ)) * I := by
    simpa using hper
  rw [← strip_cover_height hh hr hg hm hper' hend]
  field_simp


/-! Peripheral monodromy: the finite fiber over a base point is partitioned
by the connected lifts of its peripheral circle. A cycle length is exactly the
number of sheets in its part. The partition below is general, includes all
lifted circles (not merely one per island), and never identifies the global
renormalization period with a local covering degree. -/
open Finset

/-- Number of sheets of a peripheral finite covering in one connected lift. -/
noncomputable def localDegree {S A : Type*} [Fintype S] (part : S → A) (a : A) : ℕ := by
  classical
  exact (univ.filter fun s => part s = a).card

/-- Exact sum of peripheral winding degrees equals the number of sheets. -/
theorem sum_localDegree {S A : Type*} [Fintype S] [Fintype A] (part : S → A) :
    ∑ a : A, localDegree part a = Fintype.card S := by
  classical
  unfold localDegree
  simpa only [card_univ] using
    (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset S))
      (t := (univ : Finset A)) (f := part) (fun _ _ => mem_univ _)).symm

/-- A connected lifted circle represented in a surjective sheet partition has
    positive covering degree. -/
theorem localDegree_pos {S A : Type*} [Fintype S] {part : S → A}
    (hpart : Function.Surjective part) (a : A) : 0 < localDegree part a := by
  classical
  obtain ⟨s, hs⟩ := hpart a
  unfold localDegree
  exact card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

/-- For one target peripheral cover, the sum of widths of all the lifted
    circles is exactly the number of sheets times the base width. The width
    law for each circle is *derived* from holomorphy, degree, and end data. -/
theorem sum_peripheral_cover_width {S A : Type*} [Fintype S] [Fintype A]
    {part : S → A} (hpart : Function.Surjective part)
    {k : ℝ} (h : A → ℝ) (g : A → ℂ → ℂ)
    (hpos : ∀ a, 0 < h a)
    (hholo : ∀ a, DifferentiableOn ℂ (g a) (verticalStrip (h a)))
    (hmap : ∀ a, MapsTo (g a) (verticalStrip (h a)) (verticalStrip k))
    (hperiod : ∀ a s, s ∈ verticalStrip (h a) →
      g a (s + I) = g a s + (localDegree part a : ℂ) * I)
    (hends : ∀ a, PreservesEnds (h a) k (g a)) :
    ∑ a : A, 1 / h a = (Fintype.card S : ℝ) * (1 / k) := by
  classical
  have heq : ∀ a, 1 / h a = (localDegree part a : ℝ) * (1 / k) := fun a =>
    strip_cover_width (hpos a) (localDegree_pos hpart a) (hholo a) (hmap a)
      (hperiod a) (hends a)
  calc
    ∑ a : A, 1 / h a = ∑ a : A, (localDegree part a : ℝ) * (1 / k) :=
      sum_congr rfl fun a _ => heq a
    _ = (∑ a : A, (localDegree part a : ℝ)) * (1 / k) := by rw [sum_mul]
    _ = (Fintype.card S : ℝ) * (1 / k) := by
      congr 1
      exact_mod_cast sum_localDegree part

/-- Multiple target peripheral covers, each with its own number of upstairs
    circles and the same set of covering sheets. No sheet is dropped when one
    upstairs archipelago has several inner boundary components. -/
theorem sum_all_peripheral_width {I S : Type*} [Fintype I] [Fintype S]
    (N : I → ℕ) (part : ∀ i, S → Fin (N i))
    (hpart : ∀ i, Function.Surjective (part i)) (k : I → ℝ)
    (h : ∀ i, Fin (N i) → ℝ) (g : ∀ i, Fin (N i) → ℂ → ℂ)
    (hpos : ∀ i a, 0 < h i a)
    (hholo : ∀ i a, DifferentiableOn ℂ (g i a) (verticalStrip (h i a)))
    (hmap : ∀ i a, MapsTo (g i a) (verticalStrip (h i a)) (verticalStrip (k i)))
    (hperiod : ∀ i a s, s ∈ verticalStrip (h i a) →
      g i a (s + Complex.I) = g i a s + (localDegree (part i) a : ℂ) * Complex.I)
    (hends : ∀ i a, PreservesEnds (h i a) (k i) (g i a)) :
    ∑ i : I, ∑ a : Fin (N i), 1 / h i a = (Fintype.card S : ℝ) * ∑ i : I, 1 / k i := by
  classical
  calc
    ∑ i : I, ∑ a : Fin (N i), 1 / h i a =
        ∑ i : I, (Fintype.card S : ℝ) * (1 / k i) := sum_congr rfl fun i _ =>
      sum_peripheral_cover_width (hpart i) (h i) (g i) (hpos i)
        (hholo i) (hmap i) (hperiod i) (hends i)
    _ = _ := by rw [mul_sum]

/-- Galois equal-multiplicity counting. Given the regular sheet partition over
    one compact archipelago component, the actual count of upstairs connected
    components times their common local-degree product is the global cover
    degree. Both degrees in the product are kept separate. -/
theorem galois_component_count {S A : Type*} [Fintype S] [Fintype A]
    (part : S → A) (e m : ℕ) (hregular : ∀ a, localDegree part a = e * m) :
    Fintype.card A * (e * m) = Fintype.card S := by
  classical
  rw [← sum_localDegree part]
  simp [hregular]

/-- Galois lift of the one selected local component per target archipelago
    island. The partition count is proved, not supplied as an inequality.
    The factor `e` is the maximal degree of selected local islands; `L` is
    the global Galois covering degree. The only geometric lift input is the
    familiar width inequality `m_i W_i ≤ W_ij` (KL Lemma 4.6) transported by
    Galois deck symmetry to every component over the same target. -/
theorem galois_selected_width_lower {S I : Type*} [Fintype S] [Fintype I]
    (N : I → ℕ) (part : ∀ i, S → Fin (N i))
    (e : ℕ) (ei mi : I → ℕ) (W : I → ℝ) (Wi : ∀ i, Fin (N i) → ℝ)
    (he : 0 < e) (hei : ∀ i, ei i ≤ e) (hW : ∀ i, 0 ≤ W i)
    (hregular : ∀ i a, localDegree (part i) a = ei i * mi i)
    (hlift : ∀ i a, (mi i : ℝ) * W i ≤ Wi i a) :
    ((Fintype.card S : ℝ) / e) * (∑ i : I, W i) ≤ ∑ i : I, ∑ a : Fin (N i), Wi i a := by
  classical
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hcount : (N i : ℝ) * ((ei i : ℝ) * (mi i : ℝ)) = (Fintype.card S : ℝ) := by
    exact_mod_cast (show N i * (ei i * mi i) = Fintype.card S from by
      simpa using galois_component_count (part i) (ei i) (mi i) (hregular i))
  have hsum := sum_le_sum (s := (univ : Finset (Fin (N i)))) (fun a _ => hlift i a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : (ei i : ℝ) ≤ e := by exact_mod_cast hei i
  have hfactor : (ei i : ℝ) * ((N i : ℝ) * ((mi i : ℝ) * W i)) ≤
      (e : ℝ) * ((N i : ℝ) * ((mi i : ℝ) * W i)) :=
    mul_le_mul_of_nonneg_right hle (by have := hW i; positivity)
  have hbound : (Fintype.card S : ℝ) * W i ≤
      (e : ℝ) * ((N i : ℝ) * ((mi i : ℝ) * W i)) := by
    calc
      (Fintype.card S : ℝ) * W i = (ei i : ℝ) * ((N i : ℝ) * ((mi i : ℝ) * W i)) := by
        rw [← hcount]; ring
      _ ≤ _ := hfactor
  calc
    (Fintype.card S : ℝ) / e * W i ≤ (N i : ℝ) * ((mi i : ℝ) * W i) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ he']; linarith only [hbound]
    _ ≤ _ := hsum

/-- Direct peripheral Galois quasi-additivity transfer (no projected-rectangle
    overlap step). The analytic QA inequality on the actual regular closure
    is a separate input; the two exact degree transfers and the one-sided
    selected-island transfer enter as labelled hypotheses. -/
theorem quasi_additivity_transfer {L e X Y Z XS YS ZS : ℝ}
    (hL : 0 < L) (he : 0 < e) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXS : XS = L * X) (hYS : L / e * Y ≤ YS) (hZS : ZS ≤ L * Z)
    (hQA : YS ^ 2 ≤ 2 * XS * ZS) : Y ^ 2 ≤ 2 * e ^ 2 * X * Z := by
  have hb : 0 ≤ L / e * Y := by positivity
  have hs := pow_le_pow_left₀ hb hYS 2
  have hs' : (L / e * Y) ^ 2 ≤ 2 * L * X * (L * Z) := by
    calc
      (L / e * Y) ^ 2 ≤ YS ^ 2 := hs
      _ ≤ 2 * XS * ZS := hQA
      _ = 2 * L * X * ZS := by rw [hXS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZS (by positivity)
  have hu : L ^ 2 / e ^ 2 * Y ^ 2 ≤ L ^ 2 * (2 * X * Z) := by
    convert hs' using 1 <;> ring
  have he2 : 0 < e ^ 2 := by positivity
  have hL2 : 0 < L ^ 2 := by positivity
  have hmul := (div_le_iff₀ he2).mp (show L ^ 2 * Y ^ 2 / e ^ 2 ≤
      L ^ 2 * (2 * X * Z) by rwa [div_mul_eq_mul_div] at hu)
  apply le_of_mul_le_mul_left ?_ hL2
  convert hmul using 1; ring


/-- Phase B direct peripheral QA interface. The selected island degree bound,
    the Galois component partition, and the peripheral sheet partition are
    independent inputs; one partition is not substituted for the other.
    The peripheral width transfer, including all actual circles upstairs, is
    proved above. The remaining width inputs are KL 4.6, 4.7 and QA on the
    regular closure itself. In particular this theorem does not construct the
    Galois closure or infer any critical/periodic island marking. -/
theorem peripheral_qi {I S : Type*} [Fintype I] [Fintype S]
    (hL : 0 < Fintype.card S)
    (N M : I → ℕ)
    (islandPart : ∀ i, S → Fin (N i))
    (peripheralPart : ∀ i, S → Fin (M i))
    (hpart : ∀ i, Function.Surjective (peripheralPart i))
    (e : ℕ) (ei mi : I → ℕ) (W : I → ℝ) (Wi : ∀ i, Fin (N i) → ℝ)
    (he : 0 < e) (hei : ∀ i, ei i ≤ e) (hW : ∀ i, 0 ≤ W i)
    (hregular : ∀ i a, localDegree (islandPart i) a = ei i * mi i)
    (hlift : ∀ i a, (mi i : ℝ) * W i ≤ Wi i a)
    (k : I → ℝ) (h : ∀ i, Fin (M i) → ℝ) (g : ∀ i, Fin (M i) → ℂ → ℂ)
    (hpos : ∀ i a, 0 < h i a)
    (hholo : ∀ i a, DifferentiableOn ℂ (g i a) (verticalStrip (h i a)))
    (hmap : ∀ i a, MapsTo (g i a) (verticalStrip (h i a)) (verticalStrip (k i)))
    (hperiod : ∀ i a s, s ∈ verticalStrip (h i a) →
      g i a (s + Complex.I) = g i a s + (localDegree (peripheralPart i) a : ℂ) * Complex.I)
    (hends : ∀ i a, PreservesEnds (h i a) (k i) (g i a))
    {X XS ZS : ℝ} (hX : 0 ≤ X) (hXS : XS = (Fintype.card S : ℝ) * X)
    (hZS : ZS ≤ ∑ i : I, ∑ a : Fin (M i), 1 / h i a)
    (hQA : (∑ i : I, ∑ a : Fin (N i), Wi i a) ^ 2 ≤ 2 * XS * ZS) :
    (∑ i : I, W i) ^ 2 ≤ 2 * (e : ℝ) ^ 2 * X * (∑ i : I, 1 / k i) := by
  have hL' : (0 : ℝ) < Fintype.card S := by exact_mod_cast hL
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hy : 0 ≤ ∑ i : I, W i := sum_nonneg fun i _ => hW i
  have hz := sum_all_peripheral_width M peripheralPart hpart k h g hpos hholo hmap hperiod hends
  rw [hz] at hZS
  exact quasi_additivity_transfer hL' he' hX hy hXS
    (galois_selected_width_lower N islandPart e ei mi W Wi he hei hW hregular hlift) hZS hQA

/-- Actual fixed-depth no-escape obstruction from the direct peripheral QA
    bound: if `p` selected islands each carry at least `ε K` of width, and
    `e` is the maximal local covering degree, then `p ε² ≤ 4 e²`.
    No dimension-dependent constant is allowed to absorb `p`. -/
theorem no_escape_cutoff {p : ℕ} {ε K e X Y Z : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hK : 0 < K) (hX : 0 ≤ X)
    (hY : (p : ℝ) * ε * K ≤ Y)
    (hXK : X ≤ K) (hZ : Z ≤ 2 * (p : ℝ) * K)
    (hQI : Y ^ 2 ≤ 2 * e ^ 2 * X * Z) :
    (p : ℝ) * ε ^ 2 ≤ 4 * e ^ 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hl : 0 ≤ (p : ℝ) * ε * K := by positivity
  have H : ((p : ℝ) * ε * K) ^ 2 ≤ 4 * e ^ 2 * p * K ^ 2 := by
    calc
      ((p : ℝ) * ε * K) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hl hY 2
      _ ≤ 2 * e ^ 2 * X * Z := hQI
      _ ≤ 2 * e ^ 2 * X * (2 * (p : ℝ) * K) := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = (2 * e ^ 2 * (2 * (p : ℝ) * K)) * X := by ring
      _ ≤ (2 * e ^ 2 * (2 * (p : ℝ) * K)) * K := mul_le_mul_of_nonneg_left hXK (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left ?_ (show 0 < (p : ℝ) * K ^ 2 by positivity)
  convert H using 1 <;> ring

/-- No-escape cutoff specialized to the local iterate degree `d^b`. This
    eliminates the global period from the local covering factor. -/
theorem no_escape_cutoff_local_degree {d b p : ℕ} {ε K X Y Z : ℝ}
    (_hd : 2 ≤ d) (hp : 0 < p) (hε : 0 < ε) (hK : 0 < K) (hX : 0 ≤ X)
    (hY : (p : ℝ) * ε * K ≤ Y)
    (hXK : X ≤ K) (hZ : Z ≤ 2 * (p : ℝ) * K)
    (hQI : Y ^ 2 ≤ 2 * ((d : ℝ) ^ b) ^ 2 * X * Z) :
    (p : ℝ) ≤ 4 * (d : ℝ) ^ (2 * b) / ε ^ 2 := by
  have h := no_escape_cutoff hp hε hK hX hY hXK hZ hQI
  rw [le_div_iff₀ (by positivity : 0 < ε ^ 2)]
  rw [mul_comm 2 b, pow_mul]
  exact h

end GeneralMultibrot.BoundedCoverWidth
