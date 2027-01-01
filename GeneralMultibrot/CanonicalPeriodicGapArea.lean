/-
Private general-degree Multibrot AL 5.3(a). Exact periodic real-gap
measure around ideal intervals of the genuinely selected canonical
rectangle classes. Degree-neutral source port from Kaarel Kurik,
MLC/LcD.lean lines 25–123 and MLC/SurfaceTrimA.lean infDist_div,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The original source proofs are retained modulo namespace/dependency
adaptation. Actual physical annular metric application follows.
-/
module
public import GeneralMultibrot.PrimitiveQuantitative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalPeriodicGapArea
set_option maxHeartbeats 1500000

lemma infDist_div {H : ℝ} (hH : 0 < H) (x : ℝ) (C : Set ℝ) : infDist (x / H) ((· / H) '' C) = infDist x C / H := by
  have := infDist_smul₀ H⁻¹ C x
  rw [Real.norm_of_nonneg (by positivity)] at this
  rw [div_eq_inv_mul (infDist x C), ← this, smul_eq_mul, ← div_eq_inv_mul]
  congr 1; ext y; simp only [mem_image, mem_smul_set, smul_eq_mul, div_eq_inv_mul]


/-- the measure of a periodic set in a period does not depend on the period -/
lemma vol_per {T : Set ℝ} (hm : MeasurableSet T) (hT : ∀ (n : ℤ) (x : ℝ), x ∈ T → x + n ∈ T) (b : ℝ) : volume (Ico 0 1 ∩ T) = volume (Ico b (b + 1) ∩ T) := by
  have hp : Periodic (T.indicator fun _ => (1 : ℝ)) 1 := fun y => by
    have : y + 1 ∈ T ↔ y ∈ T := ⟨fun h => by have := hT (-1) _ h; simpa using this, fun h => by simpa using hT 1 _ h⟩
    by_cases h : y ∈ T
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.1 h')]
  have key : ∀ c : ℝ, volume (Ico c (c + 1) ∩ T) = ENNReal.ofReal (∫ y in c..c + 1, T.indicator (fun _ => (1 : ℝ)) y) := fun c => by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      ENNReal.ofReal_toReal ((measure_mono inter_subset_left).trans_lt (by simp)).ne]
    rw [inter_comm, ← Measure.restrict_apply hm, Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.restrict_apply hm, inter_comm]
  have h1 := key 0
  rw [zero_add] at h1
  rw [h1, key b]
  have := hp.intervalIntegral_add_eq 0 b
  rw [zero_add] at this; rw [this]

section
variable {κ : Type*} [Fintype κ] {lo hi : κ → ℝ} (hlt : ∀ i, lo i < hi i) (hd : ∀ i j, ∀ n : ℤ, (i ≠ j ∨ n ≠ 0) → Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j + n) (hi j + n)))
include hlt hd

/-- the complement of the translates of the intervals -/
def Cm (lo hi : κ → ℝ) : Set ℝ := {x | ∀ i, ∀ n : ℤ, x - n ∉ Ioo (lo i) (hi i)}

omit [Fintype κ] hlt hd in
lemma Cm_per (n : ℤ) {x : ℝ} (hx : x ∈ Cm lo hi) : x + n ∈ Cm lo hi := fun i m => by
  have := hx i (m - n)
  rwa [show x + n - m = x - ((m - n : ℤ) : ℝ) by push_cast; ring]

omit [Fintype κ] in
lemma Cm_nonempty : (Cm lo hi).Nonempty := by
  rcases isEmpty_or_nonempty κ with h | ⟨⟨i⟩⟩
  · exact ⟨0, fun i => h.elim i⟩
  · refine ⟨lo i, fun j m hm => ?_⟩
    by_cases h : i = j ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := h; simp at hm
    · have h1 := hd i j m (by by_contra! h'; exact h h')
      obtain ⟨x, h2, h3⟩ := exists_between (lt_min (hlt i) (show lo i < hi j + m by linarith [hm.2]))
      rw [lt_min_iff] at h3
      exact disjoint_left.1 h1 ⟨h2, h3.1⟩ ⟨by linarith [hm.1], h3.2⟩

theorem gap_area {H : ℝ} (hh : 0 < H) : volume (Ico 0 1 ∩ {x | infDist x (Cm lo hi) ≤ H}) ≤ ENNReal.ofReal (1 - ∑ i, (hi i - lo i) + 2 * Fintype.card κ * H) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i, ∃ n : ℤ, b ≤ lo i + n ∧ hi i + n ≤ b + 1 := by
    rcases isEmpty_or_nonempty κ with h | ⟨⟨j⟩⟩
    · exact ⟨0, fun i => h.elim i⟩
    refine ⟨lo j, fun i => ⟨-⌊lo i - lo j⌋, ?_, ?_⟩⟩
    · have := Int.floor_le (lo i - lo j); push_cast; linarith
    · by_contra hcon
      push Not at hcon
      have h1 := Int.lt_floor_add_one (lo i - lo j)
      set n := ⌊lo i - lo j⌋ with hn
      push_cast at hcon
      have h4 := hd i j (n + 1) (by
        by_cases h2 : i = j
        · right; subst h2; simp [hn]
        · exact .inl h2)
      push_cast at h4
      have h3 := hlt j
      obtain ⟨x, h5, h6⟩ := exists_between (lt_min (show lo j + (n + 1) < hi i by linarith) (show lo j + (n + 1) < hi j + (n + 1) by linarith))
      rw [lt_min_iff] at h6
      exact disjoint_left.1 h4 ⟨by linarith, h6.1⟩ ⟨h5, h6.2⟩
  choose n hn1 hn2 using hb
  let e := (Fintype.equivFin κ).symm
  have key := GeneralMultibrot.PrimitiveQuantitative.end_area (a := 1 / H) (b := b / H) (r := Fintype.card κ) (fun j => (lo (e j) + n (e j)) / H) (fun j => (hi (e j) + n (e j)) / H)
    (fun j => by have := hlt (e j); gcongr) (fun j => by have := hn1 (e j); gcongr) (fun j => by rw [← add_div]; have := hn2 (e j); gcongr) (fun j k hjk => by
      have h4 := hd (e j) (e k) (n (e k) - n (e j)) (.inl fun h => hjk (e.injective h))
      refine disjoint_left.2 fun x hx hx' => ?_
      have h5 := disjoint_left.1 h4
      refine @h5 (x * H - (n (e j) : ℝ)) ?_ ?_
      · rw [mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh] at hx; constructor <;> linarith [hx.1, hx.2]
      · rw [mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh] at hx'; push_cast; constructor <;> linarith [hx'.1, hx'.2])
    ((· / H) '' Cm lo hi) ((Cm_nonempty hlt hd).image _) (fun j => by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hx'
      rw [mem_Ioo, div_lt_div_iff_of_pos_right hh, div_lt_div_iff_of_pos_right hh] at hx'
      exact hx (e j) (n (e j)) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩) (by positivity)
  have e1 : (fun x => H * x) ⁻¹' (Ico b (b + 1) ∩ {x | infDist x (Cm lo hi) ≤ H}) = Ico (b / H) (b / H + 1 / H) ∩ {x | infDist x ((· / H) '' Cm lo hi) ≤ 1} := by
    ext x
    have h1 := infDist_div hh (H * x) (Cm lo hi)
    rw [mul_div_cancel_left₀ x hh.ne'] at h1
    simp only [mem_preimage, mem_inter_iff, mem_Ico, mem_ofPred_eq, h1, div_le_one hh, ← add_div, div_le_iff₀ hh, lt_div_iff₀ hh, mul_comm x]
  have e2 := Real.volume_preimage_mul_left hh.ne' (Ico b (b + 1) ∩ {x | infDist x (Cm lo hi) ≤ H})
  rw [e1] at e2
  have e3 : volume (Ico b (b + 1) ∩ {x | infDist x (Cm lo hi) ≤ H}) = ENNReal.ofReal H * volume (Ico (b / H) (b / H + 1 / H) ∩ {x | infDist x ((· / H) '' Cm lo hi) ≤ 1}) := by
    rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul hh.le, abs_of_pos (by positivity), mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]
  rw [vol_per (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet (fun m x hx => ?_) b, e3]
  · refine (mul_le_mul_right key _).trans ?_
    rw [← ENNReal.ofReal_mul hh.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e4 : ∑ j, ((hi (e j) + n (e j)) / H - (lo (e j) + n (e j)) / H) = (∑ i, (hi i - lo i)) / H := by
      rw [← Equiv.sum_comp e, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e4]; field_simp
  · change infDist x _ ≤ H at hx
    change infDist (x + m) _ ≤ H
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨c, hc, h5⟩ := (infDist_lt_iff (Cm_nonempty hlt hd)).1 (hx.trans_lt (lt_add_of_pos_right H hε))
    refine (infDist_le_dist_of_mem (Cm_per m hc)).trans_lt ?_
    rwa [dist_add_right]
end

end GeneralMultibrot.CanonicalPeriodicGapArea
