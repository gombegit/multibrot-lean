/- Degree-d adaptation of Kaarel Kurik, Apache-2.0; pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Collars Lemma17.5: uniform genuine circle separation from all marked orbit points. -/
module
public import GeneralMultibrot.UnboundedCollarInverse

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]

lemma circle_free {x : ℂ} (hx : ∀ m : ℤ, x ≠ m) : ∃ m ∈ ({0, 1, 2} : Finset ℤ), ∀ q : ℤ, ‖x - m‖ ≠ |(q : ℝ)| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q₀, h0⟩ := hcon 0 (by simp)
  obtain ⟨q₁, h1⟩ := hcon 1 (by simp)
  obtain ⟨q₂, h2⟩ := hcon 2 (by simp)
  have s0 : ‖x - (0 : ℤ)‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp; ring
  have s1 : ‖x - (1 : ℤ)‖ ^ 2 = (x.re - 1) ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp; ring
  have s2 : ‖x - (2 : ℤ)‖ ^ 2 = (x.re - 2) ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp; ring
  by_cases him : x.im = 0
  · have h3 : |x.re| = |(q₀ : ℝ)| := by
      rw [← h0, ← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), s0, him, sq_abs]; ring
    rcases abs_eq_abs.1 h3 with h | h
    · exact hx q₀ (Complex.ext (by simpa using h) (by simpa using him))
    · exact hx (-q₀) (Complex.ext (by simpa using h) (by simpa using him))
  · have hpos : 0 < x.im ^ 2 := by positivity
    -- consecutive radii are integers at distance less than `1`
    have key : ∀ (p q : ℤ) (A B t : ℝ), 0 ≤ A → 0 ≤ B → A = |(p : ℝ)| → B = |(q : ℝ)| → A ^ 2 = t ^ 2 + x.im ^ 2 →
        B ^ 2 = (t - 1) ^ 2 + x.im ^ 2 → A = B := by
      intro p q A B t hA hB hp hq hA2 hB2
      have h3 : A < B + 1 := by
        by_contra h; push Not at h
        have h4 : (B + 1) ^ 2 ≤ A ^ 2 := by gcongr
        have h5 : B ≤ t - 1 := by nlinarith
        nlinarith
      have h4 : B < A + 1 := by
        by_contra h; push Not at h
        have h4 : (A + 1) ^ 2 ≤ B ^ 2 := by gcongr
        have h5 : A ≤ -t := by nlinarith
        nlinarith
      rw [hp, hq, ← Int.cast_abs, ← Int.cast_abs] at h3 h4 ⊢
      have h3' : |p| < |q| + 1 := by exact_mod_cast h3
      have h4' : |q| < |p| + 1 := by exact_mod_cast h4
      have : |p| = |q| := by omega
      rw [this]
    have e1 := key q₀ q₁ _ _ x.re (norm_nonneg _) (norm_nonneg _) h0 h1 s0 s1
    have e2 := key q₁ q₂ _ _ (x.re - 1) (norm_nonneg _) (norm_nonneg _) h1 h2 s1 (by rw [s2]; ring)
    rw [e1, s1] at s0
    rw [e2, s2] at s1
    nlinarith

/-- on a compact set without integers the circle can be taken at a fixed distance from the integers -/
lemma circle_unif {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ x ∈ K, ∀ m : ℤ, x ≠ m) : ∃ η > 0, ∀ x ∈ K, ∃ m ∈ ({0, 1, 2} : Finset ℤ),
    ∀ q : ℤ, η ≤ |‖x - m‖ - abs (q : ℝ)| := by
  set T : Set ℝ := range (fun q : ℤ => |(q : ℝ)|)
  have hT : IsClosed T := by
    have : T = (Int.cast : ℤ → ℝ) '' {q | 0 ≤ q} := by
      ext y; constructor
      · rintro ⟨q, rfl⟩; exact ⟨|q|, abs_nonneg q, by simp⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, abs_of_nonneg (by exact_mod_cast hq)⟩
    rw [this]; exact Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have hTne : T.Nonempty := ⟨_, 0, rfl⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  set g : ℂ → ℝ := fun x => max (infDist ‖x - (0 : ℤ)‖ T) (max (infDist ‖x - (1 : ℤ)‖ T) (infDist ‖x - (2 : ℤ)‖ T))
  have hg : Continuous g := by
    have : ∀ m : ℤ, Continuous fun x : ℂ => infDist ‖x - m‖ T := fun m => (continuous_infDist_pt T).comp (by fun_prop)
    exact (this 0).max ((this 1).max (this 2))
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
  have hpos : 0 < g x₀ := by
    obtain ⟨m, hm, h⟩ := circle_free (hK0 x₀ hx₀)
    have h1 : 0 < infDist ‖x₀ - m‖ T := (hT.notMem_iff_infDist_pos hTne).1 fun ⟨q, hq⟩ => h q hq.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact h1.trans_le (le_max_left _ _)
    · exact h1.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    · exact h1.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨g x₀, hpos, fun x hx => ?_⟩
  have h1 : g x₀ ≤ g x := hmin hx
  have h2 : ∀ m : ℤ, g x₀ ≤ infDist ‖x - m‖ T → ∀ q : ℤ, g x₀ ≤ |‖x - m‖ - abs (q : ℝ)| := fun m hm q => by
    refine hm.trans ?_
    have := infDist_le_dist_of_mem (x := ‖x - m‖) (show |(q : ℝ)| ∈ T from ⟨q, rfl⟩)
    rwa [Real.dist_eq] at this
  rcases le_max_iff.1 h1 with h | h
  · exact ⟨0, by simp, h2 0 h⟩
  · rcases le_max_iff.1 h with h | h
    · exact ⟨1, by simp, h2 1 h⟩
    · exact ⟨2, by simp, h2 2 h⟩

namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-- **Lemma 17.5 (short loops)**, as a statement about circles: through every point of the collar there is a circle about a point of
`W`, of radius at most `R` in units of the edge, that has distance at least `η` from `W`, in the same units. (This is the loop
of bounded hyperbolic length of the paper; the hyperbolic length is not needed.) -/
lemma loops (hC : 0 < C) (hS : Schottky) (ha : 0 < a) : ∃ η > 0, ∃ R > 0, ∀ᶠ x in lim C Λ,
    ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ∃ i' : ℤ,
      ‖x.1.par x.2.2 x.2.1 ω - x.1.w i' x.2.1‖ ≤ R * ‖x.1.δ x.2.2 x.2.1‖ ∧
      ∀ j : ℤ, η * ‖x.1.δ x.2.2 x.2.1‖ ≤ |‖x.1.w j x.2.1 - x.1.w i' x.2.1‖ - ‖x.1.par x.2.2 x.2.1 ω - x.1.w i' x.2.1‖| := by
  have hpi := Real.pi_pos
  -- the uncorrected arcs
  set K₀ : Set ℂ := X₀ '' (Icc 0 (2 * π) ×ℂ Icc a b)
  have hK₀ : IsCompact K₀ := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn fun ω hω => ?_
    exact (hasDerivAt_X₀ (ha.trans_le (mem_reProdIm.1 hω).2.1)).continuousAt.continuousWithinAt
  have hK₀i : ∀ x ∈ K₀, ∀ m : ℤ, x ≠ m := by
    rintro _ ⟨ω, hω, rfl⟩ m h
    have h1 : 0 < ω.im := ha.trans_le (mem_reProdIm.1 hω).2.1
    have h2 := norm_E_X₀ h1
    have h3 : E (X₀ ω) = 0 := by
      rw [h, E, exp_neg, sub_eq_zero, eq_comm, inv_eq_one, exp_eq_one_iff]; exact ⟨m, by ring⟩
    rw [h3, norm_zero] at h2
    exact (Real.exp_pos _).ne h2
  obtain ⟨η₀, hη₀, H⟩ := circle_unif hK₀ hK₀i
  obtain ⟨B, hB, HB⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  set η := min 1 (η₀ / 5)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : 5 * η ≤ η₀ := by linarith [min_le_right 1 (η₀ / 5)]
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℝ, B + 9 < A ∧ ∀ m : ℕ, A ≠ m := by
    refine ⟨⌈B + 9⌉₊ + 1 / 2, by linarith [Nat.le_ceil (B + 9)], fun m hm => ?_⟩
    have h1 : (2 * ⌈B + 9⌉₊ + 1 : ℝ) = 2 * m := by linarith
    have h2 : 2 * ⌈B + 9⌉₊ + 1 = 2 * m := by exact_mod_cast h1
    omega
  have hpos : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(⌈A⌉₊ : ℤ)) ⌈A⌉₊, ‖x.1.pos x.2.2 m x.2.1 - (m : ℂ)‖ < η :=
    (Filter.eventually_all_finset _).2 fun m _ => by
      filter_upwards [Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) η hη] with x h1
      rwa [dist_eq_norm_sub] at h1
  refine ⟨η, hη, B + 4, by linarith, ?_⟩
  filter_upwards [hpos, mem_disk (C := C) (Λ := Λ) hC hS (A := A) (by linarith) hA2,
    par_close (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha hη 1, lim_s Λ] with x h1 h2 h3 hs ω hre him
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hs ⊢
  obtain ⟨m, hm, h4⟩ := H (X₀ ω) ⟨ω, mem_reProdIm.2 ⟨hre, him⟩, rfl⟩
  have hδ : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne hs i)
  have hAc : (9 : ℤ) ≤ ⌈A⌉₊ := by
    have : (9 : ℝ) ≤ ⌈A⌉₊ := by linarith [Nat.le_ceil A]
    exact_mod_cast this
  have hm' : m ∈ Finset.Icc (-(⌈A⌉₊ : ℤ)) ⌈A⌉₊ ∧ |(m : ℝ)| ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_Icc]
    rcases hm with rfl | rfl | rfl
    · exact ⟨by constructor <;> omega, by simp⟩
    · exact ⟨by constructor <;> omega, by norm_num⟩
    · exact ⟨by constructor <;> omega, by norm_num⟩
  have hreg : |ω.re| ≤ 2 * π * (1 : ℕ) := by rw [abs_of_nonneg hre.1]; simpa using hre.2
  have h5 := h3.1 ω hreg him
  have h6 := h1 m hm'.1
  have h7 := HB ω him.1 him.2 (by simpa using hreg)
  set p := Z.par i s ω
  set y := Z.chart i s p
  -- the radius
  have e1 : p - Z.w (i + m * Z.h) s = Z.δ i s * (y - Z.pos i m s) := by
    have := of_chart (Z := Z) hs i p
    rw [← pos_spec hs i m, ← this]; ring
  have r1 : |‖y - Z.pos i m s‖ - ‖X₀ ω - m‖| ≤ 2 * η := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : y - Z.pos i m s - (X₀ ω - m) = (y - X₀ ω) - (Z.pos i m s - m) := by ring
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have r2 : ‖X₀ ω - m‖ ≤ B + 2 := (norm_sub_le _ _).trans (by
    rw [show ‖(m : ℂ)‖ = |(m : ℝ)| by rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]]; linarith [hm'.2])
  have r3 := abs_le.1 r1
  refine ⟨i + m * Z.h, ?_, fun j => ?_⟩
  · rw [e1, norm_mul, mul_comm]; gcongr; linarith
  · rw [e1, norm_mul]
    by_cases hj : ‖Z.w j s - Z.w i s‖ < A * ‖Z.δ i s‖
    · obtain ⟨m', hm1, hm2⟩ := h2 j hj
      have hm3 : m' ∈ Finset.Icc (-(⌈A⌉₊ : ℤ)) ⌈A⌉₊ := by
        rw [Finset.mem_Icc, ← abs_le]
        have := hm1.le.trans (Nat.le_ceil A); exact_mod_cast this
      have h8 := h1 m' hm3
      have e2 : Z.w j s - Z.w (i + m * Z.h) s = Z.δ i s * (Z.pos i m' s - Z.pos i m s) := by
        rw [w_congr hm2, ← pos_spec hs i m, ← pos_spec hs i m']; ring
      rw [e2, norm_mul, ← mul_sub, abs_mul, abs_of_pos hδ, mul_comm]
      gcongr
      have r4 : |‖Z.pos i m' s - Z.pos i m s‖ - abs ((m' - m : ℤ) : ℝ)| ≤ 2 * η := by
        have e3 : |((m' - m : ℤ) : ℝ)| = ‖(m' : ℂ) - m‖ := by
          rw [← Real.norm_eq_abs, ← norm_real]; push_cast; rfl
        rw [e3]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        have e : Z.pos i m' s - Z.pos i m s - (m' - m) = (Z.pos i m' s - m') - (Z.pos i m s - m) := by ring
        rw [e]; exact (norm_sub_le _ _).trans (by linarith)
      have r5 := h4 (m' - m)
      have r6 := abs_le.1 r4
      rcases le_abs.1 r5 with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    · push Not at hj
      refine le_abs.2 (Or.inl ?_)
      have e4 : ‖Z.w (i + m * Z.h) s - Z.w i s‖ ≤ 3 * ‖Z.δ i s‖ := by
        have : Z.w (i + m * Z.h) s - Z.w i s = Z.pos i m s * Z.δ i s := by rw [pos, div_mul_cancel₀ _ (δ_ne hs i)]
        rw [this, norm_mul]; gcongr
        have := norm_add_le (Z.pos i m s - m) (m : ℂ)
        rw [sub_add_cancel, show ‖(m : ℂ)‖ = |(m : ℝ)| by rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]] at this
        linarith [hm'.2]
      have e5 := norm_sub_norm_le (Z.w j s - Z.w i s) (Z.w (i + m * Z.h) s - Z.w i s)
      rw [sub_sub_sub_cancel_right] at e5
      have e6 : ‖Z.δ i s‖ * ‖y - Z.pos i m s‖ ≤ ‖Z.δ i s‖ * (B + 4) := by gcongr; linarith
      nlinarith

end Cyc
end GeneralMultibrot.UnboundedNearRoot
