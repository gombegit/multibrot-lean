/- Degree-d metric costs and degree-neutral pullback recursion, adapted from Kaarel Kurik, MLC/TwoCoords.lean,
pinned source 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.SatelliteTwoCoordsBranch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords

lemma one_sub_pow_bound {t:ℝ} (ht0:0≤t) (ht1:t≤1) (d:ℕ) :
    1-t^d≤(d:ℝ)*(1-t) := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hpow : t^n≤1 := pow_le_one₀ ht0 ht1
    have h := mul_le_mul_of_nonneg_right hpow (sub_nonneg.2 ht1)
    rw [pow_succ,Nat.cast_succ]
    nlinarith

/-- A degree-d branched disk pullback increases distance from the center
by at most log(2d), uniformly in the point. -/
lemma dist_pow_le {d:ℕ} (hd:0<d) (w b:ℍ) (h:(b:ℂ)=cay (chi w^d)) :
    dist w UpperHalfPlane.I≤dist b UpperHalfPlane.I+Real.log (2*(d:ℝ)) := by
  have ht : ‖chi w‖<1 := by simpa using chi_mem (coe_mem w)
  have ht0 := norm_nonneg (chi w)
  have hpow : ‖chi w‖^d<1 := pow_lt_one₀ ht0 ht hd.ne'
  have hmem : chi w^d∈ball (0:ℂ) 1 := by rwa [mem_ball_zero_iff,norm_pow]
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  rw [dist_I w,dist_I b,h,chi_cay hmem,norm_pow,←Real.log_mul
    (div_pos (by positivity) (by linarith)).ne' (by positivity)]
  apply Real.log_le_log (div_pos (by positivity) (by linarith))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by linarith)]
  have hbound := one_sub_pow_bound ht0 ht.le d
  have h1 : (1+‖chi w‖)*(1-‖chi w‖^d)≤2*((d:ℝ)*(1-‖chi w‖)) := by
    calc
      _ ≤ 2*(1-‖chi w‖^d) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hpow.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by norm_num)
  have hp : 0≤‖chi w‖^d := by positivity
  have h2 : 2*((d:ℝ)*(1-‖chi w‖))≤((1+‖chi w‖^d)*(2*(d:ℝ)))*(1-‖chi w‖) := by
    have hh := mul_nonneg (mul_nonneg hp hdR.le) (sub_nonneg.2 ht.le)
    nlinarith
  exact h1.trans h2

/- Diameter bookkeeping with independent positive degree-dependent costs. -/
lemma recursion {a m CB L : ℕ} (hma : m < a) {c2 c7 : ℝ} (l2 : 0<c2) (l7 : 0<c7) {D R : ℕ → ℝ → Prop} {br : ℕ → Prop}
    (hD : ∀ j X Y, D j X → X ≤ Y → D j Y) (hR : ∀ j X Y, R j X → X ≤ Y → R j Y)
    (h0 : D 0 (2 * Real.log (4 * m + 1)))
    (hc : ∀ j < L, ¬ br (j + 1) → ∀ X, D j X → D (j + 1) X)
    (hb : ∀ j < L, br (j + 1) → (a ≤ j + 1 + m ∧ j + 1 ≤ a + m) ∧ ∀ X, D j X → R (j + 1) (X + c2))
    (hRD : ∀ j ≤ L, br j → ∀ X, R j X → D j (2 * X))
    (hin : ∀ j < L, 1 ≤ j → a + CB ≤ j + m → j + CB ≤ a + m → br (j + 1) →
      br j ∧ ∀ X, R j X → R (j + 1) (X + c7)) :
    ∀ j ≤ L, D j (2 ^ (2 * CB + 1) * (2 * Real.log (4 * m + 1) + 4 * m * c7 + 3 * c2)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have l4 : 0 ≤ Real.log (4 * m + 1) := Real.log_nonneg (by linarith)
  set M0 := 2 * Real.log (4 * m + 1) + 3 * c2 with hM0
  have hM0p : 0 < M0 := by positivity
  have hm7 : 0 ≤ 4 * m * c7 := by positivity
  -- a branching step: `Δ + 3 log 2` at most doubles
  have dbl : ∀ j < L, br (j + 1) → ∀ X, D j (X - 3 * c2) → D (j + 1) (2 * X - 3 * c2) :=
    fun j hj hbr X hX => hD _ _ _ (hRD _ hj hbr _ ((hb j hj hbr).2 _ hX)) (by linarith)
  have pm : ∀ {i k : ℕ}, i ≤ k → (2 : ℝ) ^ i ≤ 2 ^ k := fun h => pow_le_pow_right₀ (by norm_num) h
  rcases lt_or_ge m CB with hCB | hCB
  · -- no block
    have inv : ∀ j ≤ L, D j (2 ^ (min (j + m + 1 - a) (2 * m + 1)) * M0 - 3 * c2) := by
      intro j
      induction j with
      | zero => intro _; refine hD _ _ _ h0 ?_
                have : (0 + m + 1 - a) = 0 := by omega
                rw [this]; simp [hM0]
      | succ j ih =>
        intro hj
        have ih := ih (by omega)
        by_cases hbr : br (j + 1)
        · have h1 := (hb j hj hbr).1
          have e : min (j + 1 + m + 1 - a) (2 * m + 1) = min (j + m + 1 - a) (2 * m + 1) + 1 := by omega
          rw [e, pow_succ]
          exact hD _ _ _ (dbl j hj hbr _ ih) (by linarith)
        · refine hD _ _ _ (hc j hj hbr _ ih) ?_
          have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) (2 * m + 1) ≤
            min (j + 1 + m + 1 - a) (2 * m + 1) by omega)) hM0p.le
          linarith
    intro j hj
    refine hD _ _ _ (inv j hj) ?_
    have h1 := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) (2 * m + 1) ≤ 2 * CB + 1 by omega)) hM0p.le
    have h2 : 0 ≤ (2 : ℝ) ^ (2 * CB + 1) * (4 * m * c7) := by positivity
    have : (2 : ℝ) ^ (2 * CB + 1) * (2 * Real.log (4 * m + 1) + 4 * m * c7 + 3 * c2)
      = 2 ^ (2 * CB + 1) * M0 + 2 ^ (2 * CB + 1) * (4 * m * c7) := by rw [hM0]; ring
    linarith
  · set R0 := 2 ^ CB * M0 - 3 * c2 with hR0
    set B := 2 * (R0 + c2 + 2 * m * c7) with hB
    have hone : (1 : ℝ) ≤ 2 ^ CB := one_le_pow₀ (by norm_num)
    have hR0p : 0 ≤ R0 := by
      have : 1 * M0 ≤ 2 ^ CB * M0 := mul_le_mul_of_nonneg_right hone hM0p.le
      linarith
    have hB0 : R0 ≤ B := by rw [hB]; nlinarith
    set lo := a + CB - m with hlo
    set hi := a + m - CB with hhi
    have inv : ∀ j ≤ L, (j < lo → D j (2 ^ (min (j + m + 1 - a) CB) * M0 - 3 * c2)) ∧
        (lo ≤ j → j ≤ hi → D j B ∧ (br j → R j (R0 + c2 + (j - lo : ℕ) * c7))) ∧
        (hi < j → D j (2 ^ (min (j - hi) CB) * (B + 3 * c2) - 3 * c2)) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => hD _ _ _ h0 ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        have : (0 + m + 1 - a) = 0 := by omega
        rw [this]; simp [hM0]
      | succ j ih =>
        intro hj
        obtain ⟨i1, i2, i3⟩ := ih (by omega)
        have hs : ∀ {i : ℕ}, i ≤ 2 * m → R0 + c2 + (i : ℝ) * c7 ≤ B / 2 := fun {i} h => by
          have : (i : ℝ) ≤ 2 * m := by exact_mod_cast h
          rw [hB]; nlinarith
        refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
        · have ih := i1 (by omega)
          by_cases hbr : br (j + 1)
          · have h1 := (hb j hj hbr).1
            have e : min (j + 1 + m + 1 - a) CB = min (j + m + 1 - a) CB + 1 := by omega
            rw [e, pow_succ]
            exact hD _ _ _ (dbl j hj hbr _ ih) (by linarith)
          · refine hD _ _ _ (hc j hj hbr _ ih) ?_
            have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) CB ≤
              min (j + 1 + m + 1 - a) CB by omega)) hM0p.le
            linarith
        · rcases Nat.lt_or_ge j lo with hjl | hjl
          · -- the first index of the block
            have ih : D j R0 := by
              refine hD _ _ _ (i1 hjl) ?_
              have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) CB ≤ CB by omega)) hM0p.le
              linarith
            by_cases hbr : br (j + 1)
            · have h1 := (hb j hj hbr).2 _ ih
              have h2 : R (j + 1) (R0 + c2 + (j + 1 - lo : ℕ) * c7) :=
                hR _ _ _ h1 (by have : (0 : ℝ) ≤ (j + 1 - lo : ℕ) * c7 := by positivity
                                linarith)
              exact ⟨hD _ _ _ (hRD _ hj hbr _ h2) (by linarith [hs (i := j + 1 - lo) (by omega)]), fun _ => h2⟩
            · exact ⟨hD _ _ _ (hc j hj hbr _ ih) hB0, fun h => absurd h hbr⟩
          · obtain ⟨ih, ihR⟩ := i2 hjl (by omega)
            by_cases hbr : br (j + 1)
            · obtain ⟨h1, h2⟩ := hin j hj (by omega) (by omega) (by omega) hbr
              have h3 := h2 _ (ihR h1)
              have h4 : R (j + 1) (R0 + c2 + (j + 1 - lo : ℕ) * c7) := by
                refine hR _ _ _ h3 (le_of_eq ?_)
                have : j + 1 - lo = (j - lo) + 1 := by omega
                rw [this]; push_cast; ring
              exact ⟨hD _ _ _ (hRD _ hj hbr _ h4) (by linarith [hs (i := j + 1 - lo) (by omega)]), fun _ => h4⟩
            · exact ⟨hc j hj hbr _ ih, fun h => absurd h hbr⟩
        · have ih : D j (2 ^ (min (j - hi) CB) * (B + 3 * c2) - 3 * c2) := by
            rcases Nat.lt_or_ge hi j with hjh | hjh
            · exact i3 hjh
            · refine hD _ _ _ (i2 (by omega) hjh).1 ?_
              have : (1 : ℝ) ≤ 2 ^ (min (j - hi) CB) := one_le_pow₀ (by norm_num)
              nlinarith
          have hBp : 0 ≤ B + 3 * c2 := by linarith
          by_cases hbr : br (j + 1)
          · have h1 := (hb j hj hbr).1
            have e : min (j + 1 - hi) CB = min (j - hi) CB + 1 := by omega
            rw [e, pow_succ]
            exact hD _ _ _ (dbl j hj hbr _ ih) (by linarith)
          · refine hD _ _ _ (hc j hj hbr _ ih) ?_
            have := mul_le_mul_of_nonneg_right (pm (show min (j - hi) CB ≤ min (j + 1 - hi) CB by omega)) hBp
            linarith
    intro j hj
    obtain ⟨i1, i2, i3⟩ := inv j hj
    have e : (2 : ℝ) ^ (2 * CB + 1) * (2 * Real.log (4 * m + 1) + 4 * m * c7 + 3 * c2)
      = 2 ^ CB * (2 * 2 ^ CB) * M0 + 2 ^ CB * (2 * 2 ^ CB) * (4 * m * c7) := by
      rw [hM0, pow_succ, two_mul, pow_add]; ring
    rw [e]
    set P : ℝ := 2 ^ CB with hP
    have hBv : B + 3 * c2 = 2 * P * M0 - c2 + 4 * m * c7 := by rw [hB, hR0]; ring
    have p1 : P * M0 ≤ P * (2 * P) * M0 := by nlinarith [mul_nonneg (by linarith : 0 ≤ P) hM0p.le]
    have p2 : 4 * m * c7 ≤ P * (4 * m * c7) := by nlinarith
    have p3 : P * (4 * m * c7) ≤ P * (2 * P) * (4 * m * c7) := by
      have : 0 ≤ P * (4 * m * c7) := by positivity
      nlinarith
    have hBp : 0 ≤ B + 3 * c2 := by linarith
    have p4 : P * (B + 3 * c2) ≤ P * (2 * P) * M0 + P * (4 * m * c7) := by
      rw [hBv]; nlinarith
    have p5 : B + 3 * c2 ≤ P * (B + 3 * c2) := by nlinarith
    rcases Nat.lt_or_ge j lo with h | h
    · refine hD _ _ _ (i1 h) ?_
      have := mul_le_mul_of_nonneg_right (pm (show min (j + m + 1 - a) CB ≤ CB by omega)) hM0p.le
      linarith
    · rcases Nat.lt_or_ge hi j with h' | h'
      · refine hD _ _ _ (i3 h') ?_
        have := mul_le_mul_of_nonneg_right (pm (show min (j - hi) CB ≤ CB by omega)) hBp
        linarith
      · exact hD _ _ _ (i2 h h').1 (by linarith)

lemma comp_mem_eq {X : Set ℂ} {x : ℂ} {T : Set ℂ} (hT : IsPreconnected T) (hTX : T ⊆ X) {y : ℂ} (hy : y ∈ T)
    (hyx : y ∈ connectedComponentIn X x) : T ⊆ connectedComponentIn X x := by
  rw [connectedComponentIn_eq hyx]; exact hT.subset_connectedComponentIn hy hTX

lemma of_mem_comp {F : ℂ → ℂ} {X : Set ℂ} {x z : ℂ} (h : z ∈ connectedComponentIn (F ⁻¹' X) x) : F z ∈ X :=
  connectedComponentIn_subset (F ⁻¹' X) x h

/-- Components of iterated preimages, one step at a time. -/
lemma comp_succ {F : ℂ → ℂ} (hF : Continuous F) (j : ℕ) {Ω : Set ℂ} {x : ℂ} (hx : F^[j + 1] x ∈ Ω) :
    connectedComponentIn (F^[j + 1] ⁻¹' Ω) x
      = connectedComponentIn (F ⁻¹' connectedComponentIn (F^[j] ⁻¹' Ω) (F x)) x := by
  have hx' : F^[j] (F x) ∈ Ω := by rwa [← Function.iterate_succ_apply]
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx) ?_
    rw [← image_subset_iff]
    refine (isPreconnected_connectedComponentIn.image F hF.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have := connectedComponentIn_subset (F^[j + 1] ⁻¹' Ω) x hy
    rwa [mem_preimage, Function.iterate_succ_apply] at this
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (mem_connectedComponentIn hx')) fun y hy => ?_
    have h1 := connectedComponentIn_subset (F ⁻¹' connectedComponentIn (F^[j] ⁻¹' Ω) (F x)) x hy
    have h2 := connectedComponentIn_subset (F^[j] ⁻¹' Ω) (F x) h1
    rwa [mem_preimage, ← Function.iterate_succ_apply] at h2

end GeneralMultibrot.SatelliteTwoCoords
