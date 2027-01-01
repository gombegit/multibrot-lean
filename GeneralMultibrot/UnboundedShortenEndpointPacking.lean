/- Degree-neutral endpoint packing and far-end closeness, adapted
from Kurik MLC/Shorten.lean (Apache-2.0), pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedShortenNearGeodesic
public import GeneralMultibrot.UnboundedActualHalfplaneMaps
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
namespace GeneralMultibrot.UnboundedShortenEndpointPacking
variable [Deg:DynamicsDegree] [CuspDeg:CuspDegree]
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

lemma chord_le {z w : ℍ} {Λ : ℝ} (h : dist z w ≤ Λ) : ‖ycay o z - ycay o w‖ ≤ 2 * Real.exp (Λ - dist o z) := by
  have h1 := one_sub_norm_le z; have h2 := one_sub_norm_le w
  have hz := norm_ycay_lt o z; have hw := norm_ycay_lt o w
  have h3 : Real.exp (-dist o w) ≤ Real.exp (Λ - dist o z) := Real.exp_le_exp.2 (by linarith [dist_triangle_right o z w])
  have h4 : Real.sinh (dist z w / 2) ≤ Real.exp (Λ / 2) / 2 := by
    rw [Real.sinh_eq]
    have : Real.exp (dist z w / 2) ≤ Real.exp (Λ / 2) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-(dist z w / 2))]
  have h5 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
  rw [chord_eq]
  have g1 : 1 - ‖ycay o z‖ ^ 2 ≤ 4 * Real.exp (-dist o z) := by nlinarith [norm_nonneg (ycay o z)]
  have g2 : 1 - ‖ycay o w‖ ^ 2 ≤ 4 * Real.exp (Λ - dist o z) := by nlinarith [norm_nonneg (ycay o w)]
  have g3 : 0 ≤ 1 - ‖ycay o w‖ ^ 2 := by nlinarith [norm_nonneg (ycay o w)]
  calc _ ≤ 4 * Real.exp (-dist o z) * (4 * Real.exp (Λ - dist o z)) * (Real.exp (Λ / 2) / 2) ^ 2 := by gcongr
    _ = _ := by
      have e : Real.exp (-dist o z) * Real.exp (Λ / 2) ^ 2 = Real.exp (Λ - dist o z) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      calc _ = 4 * Real.exp (Λ - dist o z) * (Real.exp (-dist o z) * Real.exp (Λ / 2) ^ 2) := by ring
        _ = _ := by rw [e]; ring

/-! ## Counting ends -/

lemma packing_plane (A : ℝ) : ∃ M : ℕ, ∀ {ι : Type} (S : Finset ι) (P : ι → ℂ) (x : ℂ) (ρ : ℝ), 0 < ρ → (∀ i ∈ S, ‖P i - x‖ ≤ A * ρ) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ ‖P i - P j‖) → S.card ≤ M := by
  classical
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℂ) A).elim_nhds_subcover (fun z => ball z (1 / 2)) fun z _ => ball_mem_nhds z (by norm_num)
  refine ⟨t.card, fun S P x ρ hρ h1 h2 => ?_⟩
  have hn : ∀ v : ℂ, ‖v / (ρ : ℂ)‖ = ‖v‖ / ρ := fun v => by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have h3 : ∀ i ∈ S, ∃ z ∈ t, ‖(P i - x) / ρ - z‖ < 1 / 2 := fun i hi => by
    have : (P i - x) / ρ ∈ closedBall (0 : ℂ) A := by rw [mem_closedBall_zero_iff, hn, div_le_iff₀ hρ]; exact h1 i hi
    have := ht this
    simp only [mem_iUnion, mem_ball_iff_norm] at this
    obtain ⟨z, hz, h⟩ := this; exact ⟨z, hz, h⟩
  choose! φ hφ1 hφ2 using h3
  refine Finset.card_le_card_of_injOn φ hφ1 fun i hi j hj hij => ?_
  by_contra hne
  have h4 := h2 i hi j hj hne
  have h5 := hφ2 i hi; have h6 := hφ2 j hj
  rw [← hij, norm_sub_rev] at h6
  have h7 : ‖(P i - P j) / (ρ : ℂ)‖ < 1 := by
    have : (P i - P j) / (ρ : ℂ) = ((P i - x) / ρ - φ i) + (φ i - (P j - x) / ρ) := by ring
    rw [this]; refine (norm_add_le _ _).trans_lt (by linarith)
  rw [hn, div_lt_one hρ] at h7
  linarith

variable {C : ℝ}

/-- the ends of two basins with the same vertex are `1 / (C k)` apart (Lemma 6.8(a)) -/
lemma ends_apart {D : Data C} {C₈ : ℝ} (h : ∀ i r : ℤ, 0 < r → r < D.k → 1 / (C₈ * D.k) ≤ ‖D.η i - D.η (i + r * D.h)‖) {i j : ℤ}
    (h1 : (D.nm : ℤ) ∣ j - i) (h2 : ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : 1 / (C₈ * D.k) ≤ ‖D.η i - D.η j‖ := by
  obtain ⟨q, hq⟩ := h1
  obtain ⟨a, ha⟩ := D.inv
  have hk : (0 : ℤ) < D.k := by have := D.two_le; omega
  have h3 := Int.emod_nonneg (D.ν * q) hk.ne'
  have h4 := Int.emod_lt_of_pos (D.ν * q) hk
  have h5 := Int.emod_add_mul_ediv (D.ν * q) D.k
  obtain ⟨r, hr⟩ : ∃ r, r = (D.ν * q) % D.k := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (D.ν * q) / D.k := ⟨_, rfl⟩
  rw [← hr] at h3 h4 h5; rw [← he] at h5
  have h6 : ((D.k * D.nm : ℕ) : ℤ) ∣ i + r * D.h - j := ⟨a * q - e * D.ν', by
    push_cast; rw [show i + r * D.h - j = r * (D.ν' * D.nm) - (j - i) by rw [Data.h]; ring, hq, show r = D.ν * q - D.k * e by linear_combination h5]
    linear_combination (D.nm * q : ℤ) * ha⟩
  have h7 : 0 < r := by
    refine lt_of_le_of_ne h3 fun h => h2 ?_
    rw [← h, zero_mul, add_zero] at h6
    have := h6.neg_right; rwa [neg_sub] at this
  have := h i r h7 h4
  rwa [Data.per_congr D.η_per h6] at this

lemma count_ends (hC : 1 ≤ C) (A : ℝ) : ∃ M : ℕ, ∀ (D : Data C) (_ : CuspData D) (S : Finset ℤ) (x : ℂ), (∀ i ∈ S, ∀ j ∈ S, (D.nm : ℤ) ∣ j - i) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) → (∀ i ∈ S, ‖D.η i - x‖ ≤ A / D.k) → S.card ≤ M := by
  obtain ⟨C₈, hC₈, h68⟩ := Data.lemma_6_8 hC
  obtain ⟨M, hM⟩ := packing_plane (A * C₈)
  refine ⟨M, fun D P S x h1 h2 h3 => hM S D.η x (1 / (C₈ * D.k)) (by have := D.k_pos; positivity) (fun i hi => (h3 i hi).trans (le_of_eq ?_))
    fun i hi j hj hij => ends_apart (h68 D P).2.1 (h1 i hi j hj) (h2 i hi j hj hij)⟩
  have := D.k_pos; field_simp

lemma end_near {k A Λ : ℝ} (hk : 0 < k) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ) {η : ℂ} {u x : ℍ} (h : ‖ycay o u - η‖ ≤ A * (1 / k + (1 - ‖ycay o u‖)))
    (hu : Real.log k + Λ ≤ dist o u) (hx : dist u x ≤ Λ) : ‖η - ycay o x‖ ≤ (3 * A + 2) / k := by
  have h7 : Real.exp (-Real.log k) = 1 / k := by rw [Real.exp_neg, Real.exp_log hk, one_div]
  have h8 := one_sub_norm_le u
  have h9 : Real.exp (-dist o u) ≤ 1 / k := by rw [← h7]; exact Real.exp_le_exp.2 (by linarith)
  have h10 := chord_le hx
  have h11 : Real.exp (Λ - dist o u) ≤ 1 / k := by rw [← h7]; exact Real.exp_le_exp.2 (by linarith)
  have e : η - ycay o x = -(ycay o u - η) + (ycay o u - ycay o x) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have h12 : A * (1 / k + (1 - ‖ycay o u‖)) ≤ A * (3 * (1 / k)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [show (3 * A + 2) / (k : ℝ) = A * (3 * (1 / k)) + 2 * (1 / k) by ring]
  linarith


end GeneralMultibrot.UnboundedShortenEndpointPacking
