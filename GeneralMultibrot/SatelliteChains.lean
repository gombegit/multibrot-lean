/- Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Chains.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). Incremental port. -/
module
public import GeneralMultibrot.SatelliteChainsJulia
@[expose] public section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real
namespace GeneralMultibrot.SatelliteChains
open GeneralMultibrot.SatelliteChainArea

/-! ### Proposition 21.3 -/

lemma Alt.mono {x y : ℝ → ℂ} {R R' s t : ℝ} (h : Alt x y R s t) (hR : R ≤ R') : Alt x y R' s t := by
  rcases h with h | h
  · exact Or.inl (h.trans hR)
  · exact Or.inr fun u hu => ⟨by linarith [(h u hu).1], by linarith [(h u hu).2]⟩

lemma sSup_abs_mono {g : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hg : ContinuousOn g (Icc a b)) : sSup (g '' Icc c d) ≤ sSup (g '' Icc a b) :=
  csSup_le_csSup (isCompact_Icc.image_of_continuousOn hg).bddAbove ((nonempty_Icc.2 hcd).image _)
    (image_mono (Icc_subset_Icc hac hdb))

/-- From Lemma 21.2 on `[a,b]` to all closed subintervals, "where the number `R` of the lemma is not larger". -/
lemma InvLemma.sub {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ A : ℝ} {j₀ : ℕ}
    (h : InvLemma f n Ψ φ Ω cΩ A j₀) (hA : 0 ≤ A) {j : ℕ} (hj : j₀ ≤ j) {a b : ℝ} {x : ℝ → ℂ}
    (hx : ContinuousOn x (Icc a b)) (hgood : ∀ u ∈ Icc a b, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j))
    (hyc : ContinuousOn (fun u => Phi f^[n] Ψ φ j (x u)) (Icc a b))
    (hy : ∀ u ∈ Icc a b, ‖Phi f^[n] Ψ φ j (x u)‖ ≤ cΩ * j / 20) {R : ℝ}
    (hR : A * (1 + sSup ((fun u => |(Phi f^[n] Ψ φ j (x u)).im|) '' Icc a b) +
      √(1 + osc (fun u => (Phi f^[n] Ψ φ j (x u)).re) a b)) ≤ R)
    (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Alt x (fun u => Phi f^[n] Ψ φ j (x u)) R s t := by
  have hsub := Icc_subset_Icc hs ht
  refine (h j hj s t x hst (hx.mono hsub) (fun u hu => hgood u (hsub hu)) fun u hu => hy u (hsub hu)).1.mono
    (le_trans ?_ hR)
  have h1 := sSup_abs_mono hs hst ht ((continuous_abs.comp continuous_im).comp_continuousOn hyc)
  have h2 := osc_mono (hs.trans (hst.trans ht)) (continuous_re.comp_continuousOn hyc) hs hst ht
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h1) (Real.sqrt_le_sqrt (add_le_add le_rfl h2))) hA

/-- **Proposition 21.3**, with the constants `A`, `j₀` of Lemma 21.2 (`hinv`, provided by `Julia.lemma_21_2`). The
interval is `[a,b]`, `y i = Φ_j(x i)`. The hypothesis `aΩ ≤ j`, `0 < cΩ j` is part of `j ≥ j₀` in the paper. -/
theorem prop_21_3 {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y A : ℝ} {j₀ : ℕ}
    (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    {j m : ℕ} (hj : j₀ ≤ j) (hj1 : aΩ ≤ j) (hj2 : 0 < cΩ * j) (hm : 1 ≤ m) {B R a b : ℝ} (hB : 1 ≤ B)
    (hab : a ≤ b) {τ : ℝ → ℂ} {β x : ℕ → ℝ → ℂ} (hτ : ContinuousOn τ (Icc a b))
    (hβ : ∀ i ≤ m, ContinuousOn (β i) (Icc a b)) (hx : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (x i) (Icc a b))
    (hgood : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, (f^[n])^[j] (Ψ (x i t)) ∈ Ω j (cΩ * j))
    (hβ0 : ∀ t ∈ Icc a b, β 0 t = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖x i t - τ t + β (i - 1) t‖ ≤ B)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖Phi f^[n] Ψ φ j (x i t) - β i t‖ ≤ B)
    (h3 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖β i t‖ + B ≤ cΩ * j / 20) (hRB : 2 * B ≤ R)
    (hR : ∀ i, 1 ≤ i → i ≤ m → A * (1 + sSup ((fun u => |(Phi f^[n] Ψ φ j (x i u)).im|) '' Icc a b) +
      √(1 + osc (fun u => (Phi f^[n] Ψ φ j (x i u)).re) a b)) ≤ R) :
    osc (fun t => (τ t).re) a b ≤ osc (fun t => (τ t - β m t).re) a b / (m + 1) + 6 * (m + 1) * R ∧
    ∀ i, 1 ≤ i → i ≤ m → osc (fun t => (β (i - 1) t).re) a b
      ≤ osc (fun t => (τ t).re) a b + osc (fun t => (β i t).re) a b + 4 * B + 2 * R := by
  have hyc := fun i hi hi' => T.Phi_cont hj2 hj1 (hx i hi hi') (hgood i hi hi')
  refine chain_core (y := fun i t => Phi f^[n] Ψ φ j (x i t)) hm hB hRB hab hτ hβ hx hyc hβ0 h1 h2 ?_
  intro i hi hi' s t hs hst ht
  refine hinv.sub hA hj (hx i hi hi') (hgood i hi hi') (hyc i hi hi') (fun u hu => ?_) (hR i hi hi') s t hs hst ht
  have := norm_add_le (Phi f^[n] Ψ φ j (x i u) - β i u) (β i u)
  rw [sub_add_cancel] at this
  linarith [h2 i hi hi' u hu, h3 i hi hi' u hu]

/-! ### Proposition 21.5: the estimates on one block -/

set_option maxHeartbeats 1000000 in
/-- The estimates on an initial interval `[s,t]` of a block, from Proposition 21.3: the bounds on the imaginary parts,
the choice of `R`, and the variation of `τ` and of the `β i`. The numerical hypotheses are `hR`, `hN1`-`hN3`. -/
lemma block_estimate {m : ℕ} (hm : 1 ≤ m) {B C₀ C₇ Y l Λ H r R ρ s t : ℝ} (hB : 1 ≤ B)
    (hC₀ : 0 ≤ C₀) (hY : 1 ≤ Y) (hl : 0 ≤ l) (hst : s ≤ t) (hmΛ : (m : ℝ) + 1 ≤ Λ)
    (hH : H = l + Λ * (3 * C₀ + Y + 3 * B + 1)) (hRB : 2 * B ≤ R)
    (hN1 : 6 * Λ ^ 2 * R + Λ * C₀ ≤ ρ) (hN2 : 6 * Λ ^ 2 * R + Λ * (4 * B + 2 * R) ≤ ρ) (hN3 : 2 * H ≤ ρ)
    {τ : ℝ → ℂ} {β x y : ℕ → ℝ → ℂ} (hτ : ContinuousOn τ (Icc s t))
    (hβ : ∀ i ≤ m, ContinuousOn (β i) (Icc s t))
    (hy : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (y i) (Icc s t))
    (h1 : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc s t, ‖x i u - τ u + β (i - 1) u‖ ≤ B)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc s t, ‖y i u - β i u‖ ≤ B)
    (hτi : ∀ u ∈ Icc s t, 0 ≤ (τ u).im ∧ (τ u).im ≤ C₀)
    (hβm : ∀ u ∈ Icc s t, ‖β m u - τ u‖ ≤ C₇ * ρ ∧ |(β m u - τ u).im| ≤ l)
    (hβr : ∀ i ≤ m, ∀ u ∈ Icc s t, ‖β i u‖ ≤ r)
    (hdich : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc s t, |(x i u).im| ≤ Y ∨ |(x i u + y i u).im| ≤ 1)
    (h213 : (∀ i, 1 ≤ i → i ≤ m → (∀ u ∈ Icc s t, |(y i u).im| ≤ H + B) ∧ osc (fun u => (y i u).re) s t ≤ 2 * (r + B)) →
      osc (fun t => (τ t).re) s t ≤ osc (fun t => (τ t - β m t).re) s t / (m + 1) + 6 * (m + 1) * R ∧
      ∀ i, 1 ≤ i → i ≤ m → osc (fun t => (β (i - 1) t).re) s t
        ≤ osc (fun t => (τ t).re) s t + osc (fun t => (β i t).re) s t + 4 * B + 2 * R) :
    ∀ u ∈ Icc s t, ‖τ u - τ s‖ ≤ (2 * C₇ + 1) * ρ / (m + 1) ∧
      ∀ i ≤ m, ‖β i u - β i s‖ ≤ (4 * C₇ + 2) * ρ := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : 0 < R := by linarith
  -- imaginary parts, by descending induction
  have him : ∀ k ≤ m, ∀ u ∈ Icc s t,
      |(β (m - k) u).im| ≤ C₀ + l + k * (C₀ + 2 * B + 1) + (C₀ + Y + B) := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      have h3 := abs_le.1 (hβm u hu).2
      have h4 := hτi u hu
      simp only [sub_im] at h3
      simp only [Nat.sub_zero, Nat.cast_zero]
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    | succ k ih =>
      intro hk u hu
      have ih := abs_le.1 (ih (by omega) u hu)
      have hi1 : 1 ≤ m - k := by omega
      have e : m - k - 1 = m - (k + 1) := by omega
      have h3 := abs_le.1 ((abs_im_le_norm _).trans (h1 (m - k) hi1 (by omega) u hu))
      have h4 := abs_le.1 ((abs_im_le_norm _).trans (h2 (m - k) hi1 (by omega) u hu))
      rw [e] at h3
      have h5 := hτi u hu
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have h6 : 0 ≤ k * (C₀ + 2 * B + 1) := by positivity
      simp only [add_im, sub_im] at h3 h4
      push_cast
      rcases hdich (m - k) hi1 (by omega) u hu with h | h
      · have h := abs_le.1 h
        rw [abs_le]; constructor <;> nlinarith [h.1, h.2, h3.1, h3.2, h5.1, h5.2]
      · have h := abs_le.1 h
        simp only [add_im] at h
        rw [abs_le]
        constructor <;> nlinarith [h.1, h.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, ih.1, ih.2]
  have himH : ∀ i ≤ m, ∀ u ∈ Icc s t, |(β i u).im| ≤ H := fun i hi u hu => by
    have h3 := him (m - i) (by omega) u hu
    rw [show m - (m - i) = i by omega] at h3
    refine h3.trans ?_
    have h4 : ((m - i : ℕ) : ℝ) ≤ Λ - 1 := by
      have : ((m - i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m i
      linarith
    have h5 : ((m - i : ℕ) : ℝ) * (C₀ + 2 * B + 1) ≤ (Λ - 1) * (C₀ + 2 * B + 1) := by gcongr
    rw [hH]
    nlinarith
  have hyR : ∀ i, 1 ≤ i → i ≤ m →
      (∀ u ∈ Icc s t, |(y i u).im| ≤ H + B) ∧ osc (fun u => (y i u).re) s t ≤ 2 * (r + B) := by
    intro i hi hi'
    constructor
    · intro u hu
      have h3 := abs_le.1 (himH i hi' u hu)
      have h4 := abs_le.1 ((abs_im_le_norm _).trans (h2 i hi hi' u hu))
      simp only [sub_im] at h4
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · have h3 : ∀ u ∈ Icc s t, |(y i u).re| ≤ r + B := fun u hu => by
        have h4 := norm_add_le (y i u - β i u) (β i u)
        rw [sub_add_cancel] at h4
        linarith [abs_re_le_norm (y i u), h2 i hi hi' u hu, hβr i hi' u hu]
      have hyc : ContinuousOn (fun u => (y i u).re) (Icc s t) := continuous_re.comp_continuousOn (hy i hi hi')
      refine (osc_le_iff hst hyc).2 fun u hu v hv => ?_
      linarith [(abs_le.1 (h3 u hu)).2, (abs_le.1 (h3 v hv)).1]
  obtain ⟨h3, h4⟩ := h213 hyR
  have hτr : ContinuousOn (fun u => (τ u).re) (Icc s t) := continuous_re.comp_continuousOn hτ
  have hβr' : ∀ i ≤ m, ContinuousOn (fun u => (β i u).re) (Icc s t) := fun i hi =>
    continuous_re.comp_continuousOn (hβ i hi)
  have hsub : ∀ u ∈ Icc s t, |(τ u).re - (β m u).re| ≤ C₇ * ρ := fun u hu => by
    have := (abs_re_le_norm _).trans (hβm u hu).1
    rw [sub_re] at this
    rwa [abs_sub_comm]
  have h5 : osc (fun t => (τ t - β m t).re) s t ≤ 2 * C₇ * ρ := by
    have hc : ContinuousOn (fun t => (τ t - β m t).re) (Icc s t) :=
      continuous_re.comp_continuousOn (hτ.sub (hβ m le_rfl))
    refine (osc_le_iff hst hc).2 fun u hu v hv => ?_
    simp only [sub_re]
    linarith [(abs_le.1 (hsub u hu)).2, (abs_le.1 (hsub v hv)).1]
  have hm1 : (0:ℝ) < m + 1 := by linarith
  set O := osc (fun t => (τ t).re) s t with hO
  have hO0 : 0 ≤ O := osc_nonneg hst hτr
  have h6 : (m + 1) * O ≤ 2 * C₇ * ρ + 6 * (m + 1) ^ 2 * R := by
    have : (m + 1) * O ≤ (m + 1) * (2 * C₇ * ρ / (m + 1) + 6 * (m + 1) * R) := by
      gcongr
      exact h3.trans (by gcongr)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hΛ2 : 6 * ((m:ℝ) + 1) ^ 2 * R ≤ 6 * Λ ^ 2 * R := by gcongr
  have hosc : ∀ k ≤ m, osc (fun u => (β (m - k) u).re) s t ≤ k * (O + 4 * B + 2 * R) + (O + 2 * C₇ * ρ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
      refine (osc_le_iff hst (hβr' m le_rfl)).2 fun u hu v hv => ?_
      have := sub_le_osc hst hτr hu hv
      simp only [← hO] at this
      linarith [(abs_le.1 (hsub u hu)).1, (abs_le.1 (hsub v hv)).2]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have h7 := h4 (m - k) (by omega) (by omega)
      rw [show m - k - 1 = m - (k + 1) by omega] at h7
      push_cast
      linarith
  have hosc' : ∀ i ≤ m, osc (fun u => (β i u).re) s t ≤ (4 * C₇ + 1) * ρ := fun i hi => by
    have h7 := hosc (m - i) (by omega)
    rw [show m - (m - i) = i by omega] at h7
    have h8 : ((m - i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m i
    have h9 : ((m - i : ℕ) : ℝ) * (O + 4 * B + 2 * R) ≤ m * (O + 4 * B + 2 * R) := by gcongr
    have h10 : (m : ℝ) * (4 * B + 2 * R) ≤ Λ * (4 * B + 2 * R) := by gcongr; linarith
    nlinarith
  have hsm : s ∈ Icc s t := left_mem_Icc.2 hst
  intro u hu
  constructor
  · have h7 : |(τ u - τ s).re| ≤ O := by
      rw [sub_re, abs_le]
      exact ⟨by linarith [sub_le_osc hst hτr hsm hu], sub_le_osc hst hτr hu hsm⟩
    have h8 : |(τ u - τ s).im| ≤ C₀ := by
      have h9 := hτi u hu; have h10 := hτi s hsm
      rw [sub_im, abs_le]; constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
    refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add h7 h8).trans ?_)
    rw [le_div_iff₀ hm1]
    have : (m + 1) * C₀ ≤ Λ * C₀ := by gcongr
    nlinarith
  · intro i hi
    have h7 : |(β i u - β i s).re| ≤ (4 * C₇ + 1) * ρ := by
      rw [sub_re, abs_le]
      have h8 := sub_le_osc hst (hβr' i hi) hsm hu
      have h9 := sub_le_osc hst (hβr' i hi) hu hsm
      have h10 := hosc' i hi
      constructor <;> linarith
    have h8 : |(β i u - β i s).im| ≤ 2 * H := by
      have h9 := abs_le.1 (himH i hi u hu); have h10 := abs_le.1 (himH i hi s hsm)
      rw [sub_im, abs_le]; constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
    refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add h7 h8).trans ?_)
    linarith

/-! ### The radii `ρ_m` and the continuity test -/

/-- `ρ_1 = ρ`, `ρ_{m+1} = ρ_m (1 + C₉/(m+1))`; the value at `0` is not used. -/
noncomputable def rho (C₉ ρ : ℝ) : ℕ → ℝ
  | 0 => ρ
  | 1 => ρ
  | (m + 2) => rho C₉ ρ (m + 1) * (1 + C₉ / ((m : ℝ) + 2))

lemma rho_one (C₉ ρ : ℝ) : rho C₉ ρ 1 = ρ := by rw [rho]

lemma rho_succ (C₉ ρ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    rho C₉ ρ (m + 1) = rho C₉ ρ m * (1 + C₉ / ((m : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [rho]; push_cast; ring_nf

/-- `ρ₁ ≤ ρ_m ≤ ρ₁ m^{C₉}` -/
lemma rho_bounds {C₉ ρ : ℝ} (hC : 1 ≤ C₉) (hρ : 0 < ρ) {m : ℕ} (hm : 1 ≤ m) :
    ρ ≤ rho C₉ ρ m ∧ rho C₉ ρ m ≤ ρ * (m : ℝ) ^ C₉ := by
  induction m, hm using Nat.le_induction with
  | base => simp [rho_one]
  | succ m hm ih =>
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    rw [rho_succ _ _ hm]
    have h1 : 0 ≤ C₉ / ((m : ℝ) + 1) := by positivity
    constructor
    · nlinarith [ih.1]
    · have h2 : 1 + C₉ / ((m : ℝ) + 1) ≤ (1 + 1 / (m : ℝ)) ^ C₉ := by
        have h3 := one_add_mul_self_le_rpow_one_add (s := 1 / (m : ℝ)) (by
          have : 0 ≤ 1 / (m : ℝ) := by positivity
          linarith) hC
        refine le_trans ?_ h3
        have : C₉ / ((m : ℝ) + 1) ≤ C₉ / m := by gcongr; linarith
        rw [mul_one_div]; linarith
      calc rho C₉ ρ m * (1 + C₉ / ((m : ℝ) + 1)) ≤ ρ * (m : ℝ) ^ C₉ * (1 + 1 / (m : ℝ)) ^ C₉ := by
            gcongr; exact ih.2
        _ = ρ * (((m + 1 : ℕ) : ℝ)) ^ C₉ := by
            rw [mul_assoc, ← Real.mul_rpow hm0.le (by positivity)]
            congr 2; push_cast; field_simp

/-- The continuity test: a closed set `Z` of depths in `[a,b]` that contains `a`, and that is a neighborhood of `t`
whenever it contains `[a,t]`, is the whole interval. -/
lemma bootstrap {a b : ℝ} {Z : Set ℝ} (hZ : IsClosed (Z ∩ Icc a b)) (ha : a ∈ Z)
    (h : ∀ t ∈ Icc a b, Icc a t ⊆ Z → Z ∈ 𝓝[Icc a b] t) : Icc a b ⊆ Z := by
  by_contra hcon
  obtain ⟨w, hw, hwZ⟩ := not_subset.1 hcon
  set W := Icc a b \ Z with hW
  have hne : W.Nonempty := ⟨w, hw, hwZ⟩
  have hbd : BddBelow W := ⟨a, fun u hu => hu.1.1⟩
  set c := sInf W with hc
  have hac : a ≤ c := le_csInf hne fun u hu => hu.1.1
  have hcb : c ≤ b := (csInf_le hbd ⟨hw, hwZ⟩).trans hw.2
  have hlt : ∀ u, a ≤ u → u < c → u ∈ Z := fun u h1 h2 => by
    by_contra hu
    exact absurd (csInf_le hbd ⟨⟨h1, h2.le.trans hcb⟩, hu⟩) (not_le.2 h2)
  have hcZ : c ∈ Z := by
    rcases hac.eq_or_lt with h1 | h1
    · rwa [← h1]
    · have h2 : c ∈ closure (Ico a c) := by
        rw [closure_Ico h1.ne]; exact ⟨hac, le_rfl⟩
      have h5 : Ico a c ⊆ Z ∩ Icc a b := fun u hu => ⟨hlt u hu.1 hu.2, hu.1, hu.2.le.trans hcb⟩
      exact (closure_minimal h5 hZ h2).1
  have h3 := h c ⟨hac, hcb⟩ fun u hu => by
    rcases hu.2.eq_or_lt with h4 | h4
    · rwa [h4]
    · exact hlt u hu.1 h4
  have h4 : c ∈ closure W := csInf_mem_closure hne hbd
  obtain ⟨O, hO, hcO, hOZ⟩ := mem_nhdsWithin.1 h3
  obtain ⟨u, huO, hu⟩ := mem_closure_iff.1 h4 O hO hcO
  exact hu.2 (hOZ ⟨huO, hu.1⟩)

/-! ### Proposition 21.5: constants and exponents -/

/-- The constants of Proposition 21.5, in the order of the paper: all are fixed before `p`. `θ` is the exponent of
(1.2); `C₀, RT` are those of Lemma 2.3, `C₁, C₂₄` those of (2.2), (2.5); `η` of Lemma 20.4 (`η ≤ c'ω/10`), `C₇` of
20.6, `C₁₂` of 20.2, `c₂, C₁₆` of 16.9(a), `C₁₇` of 17.14, `C₈ ≥ max(1, C±)` of 17.11. The function `ε → 0` is the
`o(1)` of (20.7), uniform over the nests and records. They may depend on `θ`, but not on the component, `p`, `q`,
or the number `m` of a block. -/
structure Consts where
  (θ η C₀ C₇ C₁₂ C₈ C₁ c₂ C₁₆ C₁₇ C₂₄ RT : ℝ)
  ε : ℝ → ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1
  η_pos : 0 < η
  η_le : η ≤ 1
  C₀_nonneg : 0 ≤ C₀
  C₇_nonneg : 0 ≤ C₇
  C₁₂_one : 1 ≤ C₁₂
  C₈_one : 1 ≤ C₈
  C₁_pos : 0 < C₁
  c₂_pos : 0 < c₂
  C₁₆_nonneg : 0 ≤ C₁₆
  C₁₇_nonneg : 0 ≤ C₁₇
  ε_lim : Tendsto ε atTop (𝓝 0)

/-- `U = 1 + log²(2p)`, Section 14.1 -/
noncomputable def UU (p : ℕ) : ℝ := 1 + (Real.log (2 * p)) ^ 2
/-- `l = ⌊q^{1/10}⌋`, Section 19.3 -/
noncomputable def ll (q : ℕ) : ℕ := ⌊(q : ℝ) ^ (1 / 10 : ℝ)⌋₊
/-- `J = ⌊q^{2/5}⌋`, Section 20.1 -/
noncomputable def JJ (q : ℕ) : ℕ := ⌊(q : ℝ) ^ (2 / 5 : ℝ)⌋₊
/-- `C₉ = 2(2C₇ + 2)/η` -/
noncomputable def Consts.C₉ (K : Consts) : ℝ := 2 * (2 * K.C₇ + 2) / K.η

lemma Consts.one_le_C₉ (K : Consts) : 1 ≤ K.C₉ := by
  rw [Consts.C₉, le_div_iff₀ K.η_pos]
  linarith [K.C₇_nonneg, K.η_le]

/-- Every comparison "for large `p`" in the proof of Proposition 21.5. `Λ` bounds `m_* + 1`, `R` is the number of
Proposition 21.3, `H` bounds the imaginary parts of the `β_i`. -/
structure Num (K : Consts) (cΩ aΩ Y A : ℝ) (j₀ : ℕ) (p q : ℕ) (Λ R : ℝ) : Prop where
  ms : K.C₈ * UU p + 4 ≤ Λ
  pow : Λ ^ K.C₉ * (q : ℝ) ^ (1 / 5 : ℝ) < (q : ℝ) ^ (1 / 4 : ℝ)
  c10 : (5 * K.C₇ + 3) * Λ * (q : ℝ) ^ (1 / 4 : ℝ) < (q : ℝ) ^ (1 / 3 : ℝ)
  J1 : (q : ℝ) ^ (1 / 3 : ℝ) + K.C₁₂ ≤ cΩ * JJ q / 20
  J2 : j₀ ≤ JJ q ∧ aΩ ≤ JJ q ∧ (0 : ℝ) < JJ q
  R1 : A * (1 + (ll q + Λ * (3 * K.C₀ + Y + 3 * K.C₁₂ + 1) + K.C₁₂) +
    √(1 + 2 * ((q : ℝ) ^ (1 / 3 : ℝ) + K.C₁₂))) ≤ R
  R2 : 2 * K.C₁₂ ≤ R
  N1 : 6 * Λ ^ 2 * R + Λ * K.C₀ ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  N2 : 6 * Λ ^ 2 * R + Λ * (4 * K.C₁₂ + 2 * R) ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  N3 : 2 * (ll q + Λ * (3 * K.C₀ + Y + 3 * K.C₁₂ + 1)) ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  start : K.C₁₇ * UU p < K.c₂ * ll q
  first : K.C₁₆ / ll q + K.ε q * ll q ≤ K.c₂ * ll q / 2
  first' : K.c₂ * ll q ≤ K.η * (q : ℝ) ^ (1 / 5 : ℝ)
  l0 : (0 : ℝ) < ll q
  RT1 : K.RT + (q : ℝ) ^ (1 / 3 : ℝ) < q
  e1 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ)
  e2 : (q : ℝ) ^ (3 / 20 : ℝ) ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  e3 : (q : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ)
  e4 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ q
  q0 : (1 : ℝ) < q
  tail : π + 1 / 4 < Real.log (1 + 1 / K.C₁) * (UU p / 2 - 1)
  tail' : 2 < UU p
  c24 : K.C₂₄ < (q : ℝ) ^ (1 / 4 : ℝ)

/-- powers beat constants -/
lemma ev_pow (K : ℝ) {a b : ℝ} (hab : a < b) : ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop K
  filter_upwards [h, eventually_gt_atTop 0] with x hx h0
  calc K * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← Real.rpow_add h0]; congr 1; ring

lemma ev_const (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, K ≤ x ^ b := by
  simpa using ev_pow K hb

/-- `C U + 4 ≤ q^e` although `U` is defined by `p ≤ (q+1)^{2/θ}` -/
lemma ev_log {C θ e : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, C * (1 + (Real.log 2 + 2 / θ * Real.log (x + 1)) ^ 2) + 4 ≤ x ^ e := by
  set κ := Real.log 2 + 2 / θ * (Real.log 2 + 4 / e) with hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ev_pow (C * (1 + κ ^ 2) + 4) (show e / 2 < e by linarith), eventually_ge_atTop 1] with x hx h1
  have hx0 : 0 < x := by linarith
  set y := x ^ (e / 4) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow h1 (by positivity)
  have hy2 : y ^ 2 = x ^ (e / 2) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hlog : Real.log (x + 1) ≤ Real.log 2 + 4 / e * y := by
    have h2 : Real.log (x + 1) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2
    have h3 := Real.log_le_rpow_div hx0.le (show 0 < e / 4 by positivity)
    have h4 : x ^ (e / 4) / (e / 4) = 4 / e * y := by rw [hy]; field_simp
    linarith
  have h5 : Real.log 2 + 2 / θ * Real.log (x + 1) ≤ κ * y := by
    have h6 : 2 / θ * Real.log (x + 1) ≤ 2 / θ * (Real.log 2 * y + 4 / e * y) := by
      gcongr; nlinarith
    rw [hκ]; nlinarith
  have h7 : 0 ≤ Real.log 2 + 2 / θ * Real.log (x + 1) := by
    have := Real.log_nonneg (show 1 ≤ x + 1 by linarith)
    positivity
  have h8 : (Real.log 2 + 2 / θ * Real.log (x + 1)) ^ 2 ≤ κ ^ 2 * y ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h7 h5 2
  have h9 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
  refine le_trans ?_ hx
  rw [← hy2]
  have : C * (1 + (Real.log 2 + 2 / θ * Real.log (x + 1)) ^ 2) ≤ C * ((1 + κ ^ 2) * y ^ 2) := by
    gcongr; nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **All exponent comparisons of Proposition 21.5 hold for large `p`.** -/
lemma exists_num (K : Consts) {cΩ aΩ Y A : ℝ} (j₀ : ℕ) (hc : 0 < cΩ) (hY : 0 ≤ Y) (hA : 0 ≤ A) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ q : ℕ, q = ⌊(p : ℝ) ^ (K.θ / 2)⌋₊ →
      ∃ Λ R : ℝ, Num K cΩ aΩ Y A j₀ p q Λ R := by
  have hC9 := K.one_le_C₉
  have hθ := K.θ_pos
  have hB := K.C₁₂_one
  have hC0 := K.C₀_nonneg
  have hη := K.η_pos
  have hc2 := K.c₂_pos
  set e : ℝ := 1 / (100 * K.C₉) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 100 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have heC : e * K.C₉ = 1 / 100 := by rw [he]; field_simp
  set Ch := 3 * K.C₀ + Y + 3 * K.C₁₂ + 1 with hCh
  have hCh0 : 0 ≤ Ch := by positivity
  set CR := A * (2 + Ch + K.C₁₂ + √(3 + 2 * K.C₁₂)) + 2 * K.C₁₂ with hCR
  have hCR0 : 0 ≤ CR := by positivity
  have hlogC : 0 < Real.log (1 + 1 / K.C₁) := Real.log_pos (by have := K.C₁_pos; simp [this])
  -- the comparisons in the real variable `x = q`
  have hev : ∀ᶠ x : ℝ in atTop, ∀ p : ℕ, ∀ q : ℕ, (q : ℝ) = x → (p : ℝ) ^ (K.θ / 2) < x + 1 → x ≤ p →
      ∃ Λ R : ℝ, Num K cΩ aΩ Y A j₀ p q Λ R := by
    have hUt : Tendsto (fun x : ℝ => (Real.log x) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
    filter_upwards [ev_log (zero_le_one.trans K.C₈_one) hθ he0, eventually_gt_atTop 1,
      ev_pow (5 * K.C₇ + 4) (show (1 / 100 + 1 / 4 : ℝ) < 1 / 3 by norm_num),
      ev_pow (40 * (1 + K.C₁₂) / cΩ) (show (1 / 3 : ℝ) < 2 / 5 by norm_num),
      ev_const (2 * (max (j₀ : ℝ) aΩ + 1)) (show (0 : ℝ) < 2 / 5 by norm_num),
      ev_pow (6 * CR + K.C₀ + 4 * K.C₁₂ + 2 * CR) (show (1 / 50 + 1 / 6 : ℝ) < 1 / 5 by norm_num),
      ev_pow (2 * (1 + Ch)) (show (1 / 10 : ℝ) < 1 / 5 by norm_num),
      ev_pow (2 * K.C₁₇ / K.c₂ + 1) (show (1 / 100 : ℝ) < 1 / 10 by norm_num),
      ev_const (max 2 (8 * K.C₁₆ / K.c₂)) (show (0 : ℝ) < 1 / 10 by norm_num),
      ev_pow (K.c₂ / K.η) (show (1 / 10 : ℝ) < 1 / 5 by norm_num),
      ev_pow (|K.RT| + 2) (show (1 / 3 : ℝ) < 1 by norm_num),
      ev_const (K.C₂₄ + 1) (show (0 : ℝ) < 1 / 4 by norm_num),
      K.ε_lim.eventually (eventually_le_nhds (show (0:ℝ) < K.c₂ / 4 by positivity)),
      hUt.eventually_ge_atTop (2 * ((π + 1 / 4) / Real.log (1 + 1 / K.C₁) + 1) + 2)] with
      x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 p q hq hpx hxp
    subst hq
    set x : ℝ := (q : ℝ)
    have hx0 : 0 < x := by linarith
    have hp0 : (0:ℝ) < p := by linarith
    have mono {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h2.le h
    have one {b : ℝ} (h : 0 ≤ b) : 1 ≤ x ^ b := Real.one_le_rpow h2.le h
    -- bounds for `U`
    have hUlow : Real.log x ^ 2 ≤ UU p := by
      have h15 : Real.log x ≤ Real.log (2 * p) := Real.log_le_log hx0 (by linarith)
      have h16 := pow_le_pow_left₀ (Real.log_nonneg h2.le) h15 2
      rw [UU]; linarith
    have hUup : UU p ≤ 1 + (Real.log 2 + 2 / K.θ * Real.log (x + 1)) ^ 2 := by
      have h15 : K.θ / 2 * Real.log p ≤ Real.log (x + 1) := by
        rw [← Real.log_rpow hp0]; exact Real.log_le_log (by positivity) hpx.le
      have h16 : Real.log (2 * p) ≤ Real.log 2 + 2 / K.θ * Real.log (x + 1) := by
        rw [Real.log_mul (by norm_num) hp0.ne']
        have : Real.log p = 2 / K.θ * (K.θ / 2 * Real.log p) := by field_simp
        rw [this]; gcongr
      have h17 : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by linarith)
      rw [UU]
      linarith [pow_le_pow_left₀ h17 h16 2]
    have hU0 : 0 ≤ UU p := by rw [UU]; positivity
    have hms : K.C₈ * UU p + 4 ≤ x ^ e := by
      refine le_trans ?_ h1
      have := mul_le_mul_of_nonneg_left hUup (zero_le_one.trans K.C₈_one)
      linarith
    have hUΛ : UU p ≤ x ^ e := by nlinarith [K.C₈_one]
    have hΛ1 : x ^ e ≤ x ^ (1 / 100 : ℝ) := mono he1
    have hΛ0 : 1 ≤ x ^ e := one he0.le
    -- floors
    have hl2 : x ^ (1 / 10 : ℝ) / 2 ≤ ll q := by
      have := Nat.lt_floor_add_one (x ^ (1 / 10 : ℝ))
      have h15 := (le_max_left _ _).trans h9
      rw [ll]; linarith
    have hl3 : (ll q : ℝ) ≤ x ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    have hJ2 : x ^ (2 / 5 : ℝ) / 2 ≤ JJ q := by
      have := Nat.lt_floor_add_one (x ^ (2 / 5 : ℝ))
      have h15 : (0:ℝ) ≤ max (j₀:ℝ) aΩ := le_max_of_le_left (Nat.cast_nonneg _)
      rw [JJ]; linarith
    have hJj : max (j₀ : ℝ) aΩ + 1 ≤ JJ q := by linarith
    have hl1 : (1 : ℝ) ≤ ll q := by linarith [(le_max_left _ _).trans h9]
    have hs6 : (x ^ (1 / 6 : ℝ)) ^ 2 = x ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; norm_num
    have hΛ2 : (x ^ e) ^ 2 ≤ x ^ (1 / 50 : ℝ) := by
      calc (x ^ e) ^ 2 ≤ (x ^ (1 / 100 : ℝ)) ^ 2 := by gcongr
        _ = x ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; norm_num
    have hadd : x ^ (1 / 50 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (1 / 50 + 1 / 6 : ℝ) := (Real.rpow_add hx0 _ _).symm
    have hH : ll q + x ^ e * Ch ≤ (1 + Ch) * x ^ (1 / 10 : ℝ) := by
      have : x ^ e * Ch ≤ x ^ (1 / 10 : ℝ) * Ch := by
        gcongr ?_ * _; exact hΛ1.trans (mono (by norm_num))
      linarith
    have hR6 : 6 * (x ^ e) ^ 2 * (CR * x ^ (1 / 6 : ℝ)) ≤ 6 * CR * x ^ (1 / 50 + 1 / 6 : ℝ) := by
      rw [← hadd]
      calc 6 * (x ^ e) ^ 2 * (CR * x ^ (1 / 6 : ℝ)) ≤ 6 * x ^ (1 / 50 : ℝ) * (CR * x ^ (1 / 6 : ℝ)) := by gcongr
        _ = _ := by ring
    have hΛ5 : x ^ e ≤ x ^ (1 / 50 + 1 / 6 : ℝ) := hΛ1.trans (mono (by norm_num))
    have hΛR : x ^ e * (CR * x ^ (1 / 6 : ℝ)) ≤ CR * x ^ (1 / 50 + 1 / 6 : ℝ) := by
      rw [← hadd]
      calc x ^ e * (CR * x ^ (1 / 6 : ℝ)) ≤ x ^ (1 / 50 : ℝ) * (CR * x ^ (1 / 6 : ℝ)) := by
            gcongr ?_ * _; exact hΛ1.trans (mono (by norm_num))
        _ = _ := by ring
    have hE0 : 0 < x ^ (1 / 50 + 1 / 6 : ℝ) := by positivity
    refine ⟨x ^ e, CR * x ^ (1 / 6 : ℝ), ?_⟩
    refine
      { ms := hms
        pow := ?_, c10 := ?_, J1 := ?_, J2 := ?_, R1 := ?_, R2 := ?_, N1 := ?_, N2 := ?_, N3 := ?_
        start := ?_, first := ?_, first' := ?_, l0 := by linarith, RT1 := ?_
        e1 := mono (by norm_num), e2 := mono (by norm_num), e3 := mono (by norm_num)
        e4 := by simpa using mono (show (1 / 4 : ℝ) ≤ 1 by norm_num)
        q0 := h2, tail := ?_, tail' := ?_, c24 := by linarith }
    · rw [← Real.rpow_mul hx0.le, heC, ← Real.rpow_add hx0]
      exact Real.rpow_lt_rpow_of_exponent_lt h2 (by norm_num)
    · have h15 : x ^ (1 / 100 + 1 / 4 : ℝ) = x ^ (1 / 100 : ℝ) * x ^ (1 / 4 : ℝ) := Real.rpow_add hx0 _ _
      have h16 : 0 < x ^ (1 / 100 : ℝ) * x ^ (1 / 4 : ℝ) := by positivity
      rw [h15] at h3
      have h17 : (5 * K.C₇ + 3) * x ^ e * x ^ (1 / 4 : ℝ) ≤
          (5 * K.C₇ + 3) * x ^ (1 / 100 : ℝ) * x ^ (1 / 4 : ℝ) := by
        have := K.C₇_nonneg
        gcongr
      linarith only [h3, h16, h17]
    · have h15 := one (show (0:ℝ) ≤ 1 / 3 by norm_num)
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h4
      have h16 := mul_le_mul_of_nonneg_left hJ2 hc.le
      have h17 := mul_le_mul_of_nonneg_left h15 (show 0 ≤ K.C₁₂ by linarith only [hB])
      linarith only [h4, h15, h16, h17]
    · refine ⟨?_, by linarith [le_max_right (j₀ : ℝ) aΩ], by linarith [le_max_left (j₀ : ℝ) aΩ, (Nat.cast_nonneg j₀ : (0:ℝ) ≤ j₀)]⟩
      have : (j₀ : ℝ) ≤ JJ q := by linarith [le_max_left (j₀ : ℝ) aΩ]
      exact_mod_cast this
    · have h15 : √(1 + 2 * (x ^ (1 / 3 : ℝ) + K.C₁₂)) ≤ √(3 + 2 * K.C₁₂) * x ^ (1 / 6 : ℝ) := by
        rw [← Real.sqrt_sq (show 0 ≤ x ^ (1 / 6 : ℝ) by positivity), ← Real.sqrt_mul (by linarith), hs6]
        refine Real.sqrt_le_sqrt ?_
        have h21 := one (show (0:ℝ) ≤ 1 / 3 by norm_num)
        have h22 := mul_le_mul_of_nonneg_left h21 (show 0 ≤ K.C₁₂ by linarith only [hB])
        linarith only [h21, h22]
      have h16 := one (show (0:ℝ) ≤ 1 / 6 by norm_num)
      have h17 : x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 6 : ℝ) := mono (by norm_num)
      have h18 : 1 + (ll q + x ^ e * Ch + K.C₁₂) + √(1 + 2 * (x ^ (1 / 3 : ℝ) + K.C₁₂)) ≤
          (2 + Ch + K.C₁₂ + √(3 + 2 * K.C₁₂)) * x ^ (1 / 6 : ℝ) := by
        have h21 := mul_le_mul_of_nonneg_left h17 (show 0 ≤ 1 + Ch by linarith only [hCh0])
        have h22 := mul_le_mul_of_nonneg_left h16 (show 0 ≤ K.C₁₂ by linarith only [hB])
        linarith only [h15, h16, hH, h21, h22]
      have h19 := mul_le_mul_of_nonneg_left h18 hA
      have h20 : 0 ≤ 2 * K.C₁₂ * x ^ (1 / 6 : ℝ) := by positivity
      rw [hCR, add_mul]
      linarith only [h19, h20]
    · have h16 := one (show (0:ℝ) ≤ 1 / 6 by norm_num)
      have : 0 ≤ A * (2 + Ch + K.C₁₂ + √(3 + 2 * K.C₁₂)) := by positivity
      have h21 := mul_nonneg this (zero_le_one.trans h16)
      have h22 := mul_le_mul_of_nonneg_left h16 (show 0 ≤ K.C₁₂ by linarith only [hB])
      rw [hCR]; linarith only [h21, h22]
    · have h15 := mul_le_mul_of_nonneg_left hΛ5 hC0
      have h16 := mul_nonneg (show 0 ≤ 4 * K.C₁₂ + 2 * CR by linarith only [hB, hCR0]) hE0.le
      linarith only [h15, h16, h6, hR6]
    · have h15 := mul_le_mul_of_nonneg_left hΛ5 (show 0 ≤ 4 * K.C₁₂ by linarith only [hB])
      have h16 := mul_nonneg hC0 hE0.le
      linarith only [h15, h16, h6, hR6, hΛR]
    · linarith only [hH, h7]
    · have h15 : K.C₁₇ * UU p ≤ K.C₁₇ * x ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (hUΛ.trans hΛ1) K.C₁₇_nonneg
      have h16 : 0 < x ^ (1 / 100 : ℝ) := by positivity
      have h17 : K.c₂ * ((2 * K.C₁₇ / K.c₂ + 1) * x ^ (1 / 100 : ℝ)) =
          2 * K.C₁₇ * x ^ (1 / 100 : ℝ) + K.c₂ * x ^ (1 / 100 : ℝ) := by field_simp
      have h18 := mul_le_mul_of_nonneg_left h8 hc2.le
      have h19 := mul_le_mul_of_nonneg_left hl2 hc2.le
      have h20 := mul_pos hc2 h16
      linarith
    · have h15 : K.C₁₆ / ll q ≤ K.C₁₆ := div_le_self K.C₁₆_nonneg hl1
      have h16 := (le_max_right _ _).trans h9
      rw [div_le_iff₀ hc2] at h16
      have h17 : K.ε x * ll q ≤ K.c₂ / 4 * ll q := by gcongr
      have h18 := mul_le_mul_of_nonneg_left hl2 hc2.le
      linarith only [h15, h16, h17, h18]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h10
      have h18 := mul_le_mul_of_nonneg_left hl3 hc2.le
      linarith only [h10, h18]
    · rw [Real.rpow_one] at h11
      have h15 : 0 < x ^ (1 / 3 : ℝ) := by positivity
      have h16 := one (show (0:ℝ) ≤ 1 / 3 by norm_num)
      have h17 := mul_le_mul_of_nonneg_left h16 (abs_nonneg K.RT)
      linarith only [h11, h15, h17, le_abs_self K.RT]
    · have h15 : (π + 1 / 4) / Real.log (1 + 1 / K.C₁) < UU p / 2 - 1 := by linarith
      rwa [div_lt_iff₀ hlogC, mul_comm] at h15
    · have : 0 ≤ (π + 1 / 4) / Real.log (1 + 1 / K.C₁) := by positivity
      linarith
  -- from `p` to `q`
  have ht : Tendsto (fun p : ℕ => ((⌊(p : ℝ) ^ (K.θ / 2)⌋₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop))
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 ((ht.eventually hev).and (eventually_ge_atTop 1))
  refine ⟨p₀, fun p hp q hq => ?_⟩
  obtain ⟨h, hp1⟩ := hp₀ p hp
  have hp1' : (1:ℝ) ≤ p := by exact_mod_cast hp1
  refine h p q (by rw [hq]) (Nat.lt_floor_add_one _) ?_
  refine (Nat.floor_le (by positivity)).trans ?_
  calc (p : ℝ) ^ (K.θ / 2) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1' (by linarith [K.θ_lt])
    _ = p := Real.rpow_one _

/-! ### Proposition 21.5: the ray of the sibling -/

/-- The parameter `c d` of depth `nd` on the ray has the coordinate `T = q + τ`, with `|T| > RT`. -/
def At (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) (τ : ℂ) : Prop :=
  RT < ‖(q : ℂ) + τ‖ ∧ c d = chart (q + τ)

/-- The depths `d ≥ q - 4` at which `T` is defined with `|T - q| ≤ r`. -/
def Near (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (r : ℝ) : Set ℝ :=
  {d | (q : ℝ) - 4 ≤ d ∧ ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ r}

/-- The ray of the sibling `S` at the angle `γ`, and the results used in the proof of Proposition 21.5, each at the
parameters and for the depths at which it is used there. `chart` is `T ↦ ψ_H(e^{2πi/T})`, `ψS` is `ψ_S`, `c d` is the
point of depth `nd` on the ray and `land` its landing point. `pos i d` is the position of `z_{(iq+J)n}` in the chart
at the turn `J`, at the parameter `c d`, and `AJ d` is the incoming coordinate `A_J` there, so
`β_i = AJ d (pos i d)`, defined when `|pos i d| < 1/50`; `b d` is `b_l(ζ_l(s))` for `d = q + s`. All fields are NEW
([Jas26b], numbers below) or elementary.
PROVED where used (`Sib21.ray_items`); the labels give the origin. -/
structure Ray (K : Consts) (p q : ℕ) (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (Ω : ℤ → ℝ → Set ℂ) (cΩ : ℝ)
    (chart ψS : ℂ → ℂ) (c : ℝ → ℂ) (land : ℂ) (pos : ℕ → ℝ → ℂ) (AJ : ℝ → ℂ → ℂ) (b : ℝ → ℂ) : Prop where
  /-- Section 14.1 -/
  q_def : q = ⌊(p : ℝ) ^ (K.θ / 2)⌋₊
  /-- Lemma 2.3(a) -/
  chart_inj : InjOn chart {T | K.RT < ‖T‖}
  /-- `ψ_H` is holomorphic (Theorem 2.1) -/
  chart_diff : DifferentiableOn ℂ chart {T | K.RT < ‖T‖}
  /-- a parameter ray is a continuous curve -/
  c_cont : ContinuousOn c (Ici ((q : ℝ) - 4))
  /-- Lemma 2.3(c), as the ray lies outside `M` -/
  im_tau : ∀ d, (q : ℝ) - 4 ≤ d → ∀ τ, At K.RT q chart c d τ → 0 ≤ τ.im ∧ τ.im ≤ K.C₀
  /-- Lemma 17.14 -/
  start : ∃ τ, At K.RT q chart c ((q : ℝ) - 4) τ ∧ ‖τ‖ ≤ K.C₁₇ * UU p
  /-- Proposition 16.9(a) with `j = l`, `β = 0`, and (20.1) with `m = 0`: `b_l(u_{q-l}) = τ + O(1/l)` -/
  passage : ∀ d, (q : ℝ) - 4 ≤ d → d ≤ 2 * q → ∀ τ, At K.RT q chart c d τ → ‖τ‖ ≤ K.c₂ * ll q →
    ‖b d - τ‖ ≤ K.C₁₆ / ll q
  /-- Lemma 20.5, (20.7) -/
  lem205 : ∀ ρ, (q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ (q : ℝ) ^ (1 / 4 : ℝ) → ∀ d, (q : ℝ) - 4 ≤ d → d ≤ 2 * q - ρ →
    ∀ τ, At K.RT q chart c d τ → ‖τ‖ ≤ K.η * ρ → ‖b d‖ ≤ K.ε q * ll q
  /-- Lemma 20.6, for the depths `d = (m+1)q + s`, `-ρ' ≤ s ≤ s₁` -/
  lem206 : ∀ m : ℕ, 1 ≤ m → ∀ ρ' ρ, (q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ → ρ ≤ (q : ℝ) ^ (1 / 4 : ℝ) →
    ∀ d₁, (m + 1) * q - ρ' ≤ d₁ → d₁ ≤ (m + 2) * q - ρ →
    (∀ d ∈ Icc ((m + 1) * q - ρ') d₁, ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.η * ρ) →
    ∀ d ∈ Icc ((m + 1) * q - ρ') d₁, ∀ τ, At K.RT q chart c d τ →
      ‖pos m d‖ < 1 / 50 ∧ ‖AJ d (pos m d) - τ‖ ≤ K.C₇ * ρ' ∧ |(AJ d (pos m d) - τ).im| ≤ ll q
  /-- Lemma 20.2, on an interval of the ray -/
  lem202 : ∀ m : ℕ, 1 ≤ m → ∀ s t, s ≤ t → Icc s t ⊆ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) →
    (∀ d ∈ Icc s t, ∀ i ≤ m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) →
    ∃ x : ℕ → ℝ → ℂ, ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (x i) (Icc s t) ∧ ∀ d ∈ Icc s t,
      (f^[n])^[JJ q] (Ψ (x i d)) ∈ Ω (JJ q) (cΩ * JJ q) ∧ ∀ τ, At K.RT q chart c d τ →
        ‖x i d - τ + AJ d (pos (i - 1) d)‖ ≤ K.C₁₂ ∧ ‖Phi f^[n] Ψ φ (JJ q) (x i d) - AJ d (pos i d)‖ ≤ K.C₁₂
  /-- `z_{(iq+J)n}`, `u_J` and `e_J ≠ 0` depend continuously on `c` -/
  pos_cont : ∀ i, ContinuousOn (pos i) (Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)))
  /-- `β_0 = 0`: `z_{Jn} = u_J` is the origin of the chart -/
  pos_zero : ∀ d, pos 0 d = 0
  /-- `A_J(u_J) = 0` -/
  AJ_zero : ∀ d, AJ d 0 = 0
  /-- `A_J = ∫ω` depends continuously on the parameter and the point (Section 16.5) -/
  AJ_cont : ContinuousOn (Function.uncurry AJ)
    (Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) ×ˢ ball 0 (1 / 50))
  /-- Lemma 16.7(b), the lower Lipschitz bound, at the origin of the chart -/
  AJ_lower : ∀ d ∈ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)), ∀ x ∈ ball (0 : ℂ) (1 / 50),
    π * JJ q * ‖x‖ ≤ ‖AJ d x‖
  /-- Proposition 17.11(b),(c) for `S`: the point of depth `nqd'`, `d' ≥ C₈U` -/
  tail : ∀ d, K.C₈ * UU p * q ≤ d → ∃ w : ℂ, ‖w‖ ≤ (π + 1 / 4) / ⌊d / q / 2⌋₊ ∧ c d = ψS (exp w)
  /-- Lemma 2.4, (2.5) -/
  lem24 : ∀ ν : ℂ, ‖ν‖ < 1 + 1 / K.C₁ → ∃ T, K.RT < ‖T‖ ∧ ψS ν = chart T ∧ ‖T - q‖ ≤ K.C₂₄
  /-- Lemma 2.4: the root of `S` is at `T = q` -/
  land_eq : land = chart q

section chart
variable {RT : ℝ} {q : ℕ} {chart : ℂ → ℂ} {c : ℝ → ℂ}

lemma isOpen_far : IsOpen {T : ℂ | RT < ‖T‖} := isOpen_lt continuous_const continuous_norm

lemma open_image {g : ℂ → ℂ} {U V : Set ℂ} (hd : DifferentiableOn ℂ g U) (hi : InjOn g U)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (g '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV v hv
  rcases ((hd.mono (hb.trans hVU)).analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball v ε).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h1 : v + (ε / 2 : ℝ) ∈ ball v ε := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have h2 := hi (hVU (hb h1)) (hVU hv) ((hw _ h1).trans (hw _ (mem_ball_self hε)).symm)
    have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa using h2
    have : ε / 2 = 0 := by exact_mod_cast h3
    linarith
  · exact mem_of_superset ((h _ Subset.rfl isOpen_ball).mem_nhds (mem_image_of_mem g (mem_ball_self hε)))
      (image_mono hb)

lemma At.uniq (hi : InjOn chart {T | RT < ‖T‖}) {d : ℝ} {τ τ' : ℂ} (h : At RT q chart c d τ)
    (h' : At RT q chart c d τ') : τ = τ' := add_left_cancel (hi h.1 h'.1 (h.2.symm.trans h'.2))

lemma Near.mono {r r' : ℝ} (h : r ≤ r') : Near RT q chart c r ⊆ Near RT q chart c r' :=
  fun _ ⟨h1, τ, h2, h3⟩ => ⟨h1, τ, h2, h3.trans h⟩

lemma far_of_le {r : ℝ} (hr : RT + r < q) {τ : ℂ} (hτ : ‖τ‖ ≤ r) : RT < ‖(q : ℂ) + τ‖ := by
  have h1 : ‖(q : ℂ)‖ ≤ ‖(q : ℂ) + τ‖ + ‖τ‖ := by
    have := norm_sub_le ((q : ℂ) + τ) τ; rwa [add_sub_cancel_right] at this
  rw [Complex.norm_natCast] at h1
  linarith

/-- the depths with `|T - q| ≤ r` in a closed interval form a closed set -/
lemma Near.isClosed (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖}) (hc : ContinuousOn c (Ici ((q : ℝ) - 4)))
    {r : ℝ} (hr : RT + r < q) {a b : ℝ} (ha : (q : ℝ) - 4 ≤ a) : IsClosed (Near RT q chart c r ∩ Icc a b) := by
  have hsub : closedBall (q : ℂ) r ⊆ {T | RT < ‖T‖} := fun T hT => by
    have := far_of_le (τ := T - q) hr (by rwa [mem_closedBall_iff_norm] at hT)
    simpa using this
  have h1 : IsClosed (chart '' closedBall (q : ℂ) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hd.continuousOn.mono hsub)).isClosed
  have h2 := (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))).preimage_isClosed_of_isClosed
    (isClosed_Icc (a := a) (b := b)) h1
  convert h2 using 1
  ext d
  constructor
  · rintro ⟨⟨-, τ, h3, h4⟩, h5⟩
    exact ⟨h5, q + τ, by simpa [mem_closedBall_iff_norm] using h4, h3.2.symm⟩
  · rintro ⟨h5, T, hT, h6⟩
    refine ⟨⟨ha.trans h5.1, T - q, ⟨?_, ?_⟩, by rwa [mem_closedBall_iff_norm] at hT⟩, h5⟩
    · simpa using hsub hT
    · simpa using h6.symm

/-- if `|T - q| < r` at `d`, then also at the depths near `d` -/
lemma Near.nhds (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) {d : ℝ} (hdq : (q : ℝ) - 4 ≤ d) {τ : ℂ}
    (h : At RT q chart c d τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d' in 𝓝[Ici ((q : ℝ) - 4)] d, ∃ τ', At RT q chart c d' τ' ∧ ‖τ' - τ‖ < ε := by
  have hO : IsOpen (chart '' (ball ((q : ℂ) + τ) ε ∩ {T | RT < ‖T‖})) :=
    open_image hd hi (isOpen_ball.inter isOpen_far) inter_subset_right
  have h1 : c d ∈ chart '' (ball ((q : ℂ) + τ) ε ∩ {T | RT < ‖T‖}) :=
    ⟨q + τ, ⟨mem_ball_self hε, h.1⟩, h.2.symm⟩
  filter_upwards [(hc d hdq).eventually (hO.mem_nhds h1)] with d' ⟨T, ⟨hT, hT'⟩, hT''⟩
  refine ⟨T - q, ⟨by simpa using hT', by simpa using hT''.symm⟩, ?_⟩
  rw [mem_ball_iff_norm] at hT
  rwa [sub_sub]

/-- `τ = T - q` as a continuous function of the depth -/
lemma exists_tau (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) (r : ℝ) :
    ∃ τ : ℝ → ℂ, (∀ d ∈ Near RT q chart c r, At RT q chart c d (τ d) ∧ ‖τ d‖ ≤ r) ∧
      ContinuousOn τ (Near RT q chart c r) := by
  classical
  choose! τ hτ using fun (d : ℝ) (h : d ∈ Near RT q chart c r) => h.2
  refine ⟨τ, hτ, fun d hdN => ?_⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Near.nhds hi hd hc hdN.1 (hτ d hdN).1 hε).filter_mono
    (nhdsWithin_mono d fun d' (h : d' ∈ Near RT q chart c r) => h.1)
  filter_upwards [h1, self_mem_nhdsWithin] with d' ⟨τ', h2, h3⟩ hd'
  rw [(hτ d' hd').1.uniq hi h2, dist_eq_norm]; exact h3

end chart

namespace Ray
variable {K : Consts} {p q : ℕ} {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ}
  {cΩ aΩ CΩ Y A : ℝ} {j₀ : ℕ} {chart ψS : ℂ → ℂ} {c : ℝ → ℂ} {land : ℂ} {pos : ℕ → ℝ → ℂ} {AJ : ℝ → ℂ → ℂ}
  {b : ℝ → ℂ} {Λ R : ℝ}

/-- The first block: `|τ| < c₂ l` for the depths `q - 4 ≤ d ≤ 2q - ρ₁`, and `|τ| ≤ η ρ₁/2` there. -/
lemma first_block (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b) (N : Num K cΩ aΩ Y A j₀ p q Λ R) :
    ∀ d ∈ Icc ((q : ℝ) - 4) (2 * q - (q : ℝ) ^ (1 / 5 : ℝ)),
      ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.η * (q : ℝ) ^ (1 / 5 : ℝ) / 2 := by
  have hc2l : 0 < K.c₂ * ll q := mul_pos K.c₂_pos N.l0
  have h15 : (0:ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by linarith [N.q0]) _
  have hle : K.c₂ * ll q ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := N.first'; have h2 := N.e1; have h3 := N.e3
    nlinarith [K.η_le]
  have hRT : K.RT + K.c₂ * ll q < q := by linarith [N.RT1]
  have hest : ∀ d ∈ Icc ((q : ℝ) - 4) (2 * q - (q : ℝ) ^ (1 / 5 : ℝ)), ∀ τ, At K.RT q chart c d τ →
      ‖τ‖ ≤ K.c₂ * ll q → ‖τ‖ ≤ K.c₂ * ll q / 2 := by
    intro d hd τ hτ hτl
    have h1 := W.passage d hd.1 (by linarith [hd.2]) τ hτ hτl
    have h2 := W.lem205 _ N.e2 N.e3 d hd.1 hd.2 τ hτ (hτl.trans N.first')
    have h3 : ‖τ‖ ≤ ‖b d‖ + ‖b d - τ‖ := by
      have := norm_sub_le (b d) (b d - τ); rwa [sub_sub_cancel] at this
    linarith [N.first]
  have hall : Icc ((q : ℝ) - 4) (2 * q - (q : ℝ) ^ (1 / 5 : ℝ)) ⊆ Near K.RT q chart c (K.c₂ * ll q) := by
    refine bootstrap (Near.isClosed W.chart_diff W.c_cont hRT le_rfl) ?_ fun t ht htZ => ?_
    · obtain ⟨τ, h1, h2⟩ := W.start
      exact ⟨le_rfl, τ, h1, h2.trans N.start.le⟩
    · obtain ⟨-, τ, h1, h2⟩ := htZ (right_mem_Icc.2 ht.1)
      have h3 := hest t ht τ h1 h2
      have h4 := (Near.nhds W.chart_inj W.chart_diff W.c_cont ht.1 h1
        (show 0 < K.c₂ * ll q / 2 by positivity)).filter_mono
        (nhdsWithin_mono t (Icc_subset_Ici_self : Icc ((q : ℝ) - 4) (2 * (q : ℝ) - (q : ℝ) ^ (1 / 5 : ℝ)) ⊆ _))
      filter_upwards [h4, self_mem_nhdsWithin] with d' ⟨τ', h5, h6⟩ hd'
      refine ⟨hd'.1, τ', h5, ?_⟩
      have := norm_add_le (τ' - τ) τ
      rw [sub_add_cancel] at this
      linarith
  intro d hd
  obtain ⟨-, τ, h1, h2⟩ := hall hd
  exact ⟨τ, h1, (hest d hd τ h1 h2).trans (by linarith [N.first'])⟩

set_option maxHeartbeats 1000000 in
/-- The variation of `τ` and of the `β_i` on an initial interval `[a,t]` of the block `m`, from Lemma 20.2 and
Proposition 21.3. -/
lemma block_var (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    (hcΩ : 0 < cΩ) (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b)
    (N : Num K cΩ aΩ Y A j₀ p q Λ R) {m : ℕ} (hm : 1 ≤ m) (hmΛ : (m : ℝ) + 1 ≤ Λ) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ) {a t : ℝ} (hat : a ≤ t) {τ : ℝ → ℂ}
    (hsub3 : Icc a t ⊆ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)))
    (hτs : ∀ d ∈ Icc a t, At K.RT q chart c d (τ d)) (hτc : ContinuousOn τ (Icc a t))
    (hβall : ∀ d ∈ Icc a t, ∀ i ≤ m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ))
    (h206 : ∀ d ∈ Icc a t, ‖AJ d (pos m d) - τ d‖ ≤ K.C₇ * ρ ∧ |(AJ d (pos m d) - τ d).im| ≤ ll q) :
    ∀ u ∈ Icc a t, ‖τ u - τ a‖ ≤ (2 * K.C₇ + 1) * ρ / (m + 1) ∧
      ∀ i ≤ m, ‖AJ u (pos i u) - AJ a (pos i a)‖ ≤ (4 * K.C₇ + 2) * ρ := by
  obtain ⟨x, hx⟩ := W.lem202 m hm a t hat hsub3 hβall
  have hJ0 : 0 < cΩ * JJ q := mul_pos hcΩ N.J2.2.2
  have hβc : ∀ i ≤ m, ContinuousOn (fun d => AJ d (pos i d)) (Icc a t) := fun i hi =>
    W.AJ_cont.comp (continuousOn_id.prodMk ((W.pos_cont i).mono hsub3)) fun d hd =>
      ⟨hsub3 hd, by simpa using (hβall d hd i hi).1⟩
  have hxc := fun i (hi : 1 ≤ i) (hi' : i ≤ m) => (hx i hi hi').1
  have hgood := fun i (hi : 1 ≤ i) (hi' : i ≤ m) d (hd : d ∈ Icc a t) => ((hx i hi hi').2 d hd).1
  have hyc := fun i (hi : 1 ≤ i) (hi' : i ≤ m) => T.Phi_cont hJ0 N.J2.2.1 (hxc i hi hi') (hgood i hi hi')
  have h1 := fun i (hi : 1 ≤ i) (hi' : i ≤ m) d (hd : d ∈ Icc a t) =>
    (((hx i hi hi').2 d hd).2 (τ d) (hτs d hd)).1
  have h2 := fun i (hi : 1 ≤ i) (hi' : i ≤ m) d (hd : d ∈ Icc a t) =>
    (((hx i hi hi').2 d hd).2 (τ d) (hτs d hd)).2
  have hΩD := (T.Ω_open (JJ q) _ (by simpa using N.J2.2.1) hJ0 (by push_cast; linarith only [hJ0])).2
  refine block_estimate (β := fun i d => AJ d (pos i d)) (x := x) (y := fun i d => Phi f^[n] Ψ φ (JJ q) (x i d))
    (r := (q : ℝ) ^ (1 / 3 : ℝ)) (R := R) (l := ll q) (ρ := ρ) (Y := Y) (B := K.C₁₂) (C₀ := K.C₀) (Λ := Λ)
    hm K.C₁₂_one K.C₀_nonneg T.one_le
    N.l0.le hat hmΛ rfl N.R2 (N.N1.trans hρ) (N.N2.trans hρ) (N.N3.trans hρ) hτc hβc hyc h1 h2
    (fun d hd => W.im_tau d (hsub3 hd).1 _ (hτs d hd))
    h206 (fun i hi d hd => (hβall d hd i hi).2) ?_ ?_
  · intro i hi hi' d hd
    have h3 := hΩD (hgood i hi hi' d hd)
    by_cases h4 : (x i d).im < -Y
    · right
      have h5 := (T.lower _ h4).2
      rw [T.hornG_eq h3] at h5
      exact (abs_im_le_norm _).trans h5
    · left
      exact abs_le.2 ⟨not_lt.1 h4, (T.horn.im_lt ⟨_, h3⟩).le⟩
  · intro hyb
    have h0 : ∀ d ∈ Icc a t, (fun (i : ℕ) (d : ℝ) => AJ d (pos i d)) 0 d = 0 := fun d _ => by
      simp only [W.pos_zero, W.AJ_zero]
    have key := prop_21_3 (β := fun i d => AJ d (pos i d)) (x := x) (τ := τ) (B := K.C₁₂) (R := R) (j := JJ q)
      T hA hinv N.J2.1 N.J2.2.1 hJ0 hm K.C₁₂_one hat hτc hβc hxc hgood h0 h1 h2
    refine key ?_ N.R2 ?_
    · intro i _ hi' d hd
      have := (hβall d hd i hi').2
      exact (add_le_add this le_rfl).trans N.J1
    · intro i hi hi'
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_)
        (Real.sqrt_le_sqrt (add_le_add le_rfl (hyb i hi hi').2))) hA) N.R1
      refine csSup_le ((nonempty_Icc.2 hat).image _) ?_
      rintro _ ⟨d, hd, rfl⟩
      exact (hyb i hi hi').1 d hd

set_option maxHeartbeats 1000000 in
/-- The estimates at the end of an initial interval `[a,t]` of the block `m`, on which `|τ| ≤ η ρ_{m+1}` and
`|β_i| ≤ q^{1/3}` for `i < m`: all bounds improve. `ρ = ρ_m`, `ρ' = ρ_{m+1}`. -/
lemma block_improve (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    (hcΩ : 0 < cΩ) (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b)
    (N : Num K cΩ aΩ Y A j₀ p q Λ R) {m : ℕ} (hm : 1 ≤ m) (hmΛ : (m : ℝ) + 1 ≤ Λ) {ρ ρ' : ℝ}
    (hρ : (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ) (hρ' : ρ' = ρ * (1 + K.C₉ / (m + 1))) (hρ'' : ρ' ≤ (q : ℝ) ^ (1 / 4 : ℝ))
    {t : ℝ} (hat : (m + 1) * (q : ℝ) - ρ ≤ t) (htb : t ≤ (m + 2) * (q : ℝ) - ρ')
    (hτa : ∃ τ, At K.RT q chart c ((m + 1) * q - ρ) τ ∧ ‖τ‖ ≤ K.η * ρ / 2)
    (hβa : ∀ i < m, ‖AJ ((m + 1) * q - ρ) (pos i ((m + 1) * q - ρ))‖ ≤ (5 * K.C₇ + 3) * m * ρ)
    (hτ : Icc ((m + 1) * (q : ℝ) - ρ) t ⊆ Near K.RT q chart c (K.η * ρ'))
    (hβ : ∀ d ∈ Icc ((m + 1) * (q : ℝ) - ρ) t, ∀ i < m, ‖pos i d‖ < 1 / 50 ∧
      ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) :
    (∃ τ, At K.RT q chart c t τ ∧ ‖τ‖ ≤ K.η * ρ' / 2) ∧
      ∀ i ≤ m, ‖pos i t‖ < 1 / 50 ∧ ‖AJ t (pos i t)‖ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by
  set a := (m + 1) * (q : ℝ) - ρ with ha
  have hq0 : (0:ℝ) < q := by linarith [N.q0]
  have hC7 := K.C₇_nonneg
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hC9 := K.one_le_C₉
  have h15 : (0:ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hρ0 : 0 < ρ := h15.trans_le hρ
  have hfrac : 0 ≤ K.C₉ / ((m:ℝ) + 1) := by positivity
  have hρρ' : ρ ≤ ρ' := by rw [hρ']; exact le_mul_of_one_le_right hρ0.le (by linarith only [hfrac])
  have hρ'0 : 0 < ρ' := hρ0.trans_le hρρ'
  have hη1 : K.η * ρ' ≤ ρ' := mul_le_of_le_one_left hρ'0.le K.η_le
  have hηρ : K.η * ρ' ≤ (q : ℝ) ^ (1 / 3 : ℝ) := hη1.trans (hρ''.trans N.e1)
  have hC7ρ : K.C₇ * ρ ≤ K.C₇ * ρ' := mul_le_mul_of_nonneg_left hρρ' hC7
  have hC10 : (K.C₇ + 1) * ρ' ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by
    refine mul_le_mul_of_nonneg_right ?_ hρ'0.le
    have : (5 * K.C₇ + 3) * 1 ≤ (5 * K.C₇ + 3) * ((m:ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm0]) (by linarith only [hC7])
    linarith only [this, hC7]
  have hsub3 := hτ.trans (Near.mono hηρ)
  have hΛρ : (5 * K.C₇ + 3) * (m + 1) * ρ' < (q : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_le_of_lt ?_ N.c10
    have : 0 ≤ Λ := by linarith
    gcongr
  obtain ⟨τ, hτs, hτc⟩ := exists_tau W.chart_inj W.chart_diff W.c_cont (r := (q : ℝ) ^ (1 / 3 : ℝ))
  have hτn : ∀ d ∈ Icc a t, ‖τ d‖ ≤ K.η * ρ' := fun d hd => by
    obtain ⟨-, τ', h1, h2⟩ := hτ hd
    rwa [(hτs d (hsub3 hd)).1.uniq W.chart_inj h1]
  -- Lemma 20.6
  have h206 := fun d (hd : d ∈ Icc a t) => W.lem206 m hm ρ ρ' (N.e2.trans hρ) hρρ' hρ'' t hat htb
    (fun d hd => (hτ hd).2) d hd (τ d) (hτs d (hsub3 hd)).1
  have hβall : ∀ d ∈ Icc a t, ∀ i ≤ m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
    intro d hd i hi
    rcases hi.lt_or_eq with h | rfl
    · exact hβ d hd i h
    · refine ⟨(h206 d hd).1, ?_⟩
      have h1 := norm_add_le (AJ d (pos i d) - τ d) (τ d)
      rw [sub_add_cancel] at h1
      have h2 := (h206 d hd).2.1
      have h3 := hτn d hd
      linarith only [h1, h2, h3, hη1, hC7ρ, hC10, hΛρ]
  have hest := W.block_var T hA hinv hcΩ N hm hmΛ hρ hat hsub3 (fun d hd => (hτs d (hsub3 hd)).1)
    (hτc.mono hsub3) hβall (fun d hd => (h206 d hd).2)
  have htm : t ∈ Icc a t := right_mem_Icc.2 hat
  have ham : a ∈ Icc a t := left_mem_Icc.2 hat
  obtain ⟨h3, h4⟩ := hest t htm
  have hm1 : (0:ℝ) < m + 1 := by linarith
  refine ⟨⟨τ t, (hτs t (hsub3 htm)).1, ?_⟩, fun i hi => ⟨(hβall t htm i hi).1, ?_⟩⟩
  · obtain ⟨τ₀, h5, h6⟩ := hτa
    rw [← (hτs a (hsub3 ham)).1.uniq W.chart_inj h5] at h6
    have h7 := norm_add_le (τ t - τ a) (τ a)
    rw [sub_add_cancel] at h7
    have h8 : K.η * ρ' / 2 = K.η * ρ / 2 + (2 * K.C₇ + 2) * ρ / (m + 1) := by
      rw [hρ', Consts.C₉]
      have := K.η_pos.ne'
      field_simp
    have h9 : (2 * K.C₇ + 1) * ρ / (m + 1) ≤ (2 * K.C₇ + 2) * ρ / (m + 1) := by gcongr; linarith
    linarith only [h3, h6, h7, h8, h9]
  · rcases hi.lt_or_eq with h | rfl
    · have h5 := hβa i h
      have h6 := h4 i hi
      have h7 := norm_add_le (AJ t (pos i t) - AJ a (pos i a)) (AJ a (pos i a))
      rw [sub_add_cancel] at h7
      have h8 : (5 * K.C₇ + 3) * (m + 1) * ρ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by gcongr
      have h9 : 0 ≤ K.C₇ * ρ := mul_nonneg hC7 hρ0.le
      linarith only [h5, h6, h7, h8, h9, hρ0]
    · have h5 := norm_add_le (AJ t (pos i t) - τ t) (τ t)
      rw [sub_add_cancel] at h5
      have h6 := (h206 t htm).2.1
      have h7 := hτn t htm
      linarith only [h5, h6, h7, hη1, hC7ρ, hC10]

set_option maxHeartbeats 1000000 in
/-- One block `(m+1)q - ρ_m ≤ d ≤ (m+2)q - ρ_{m+1}`, `1 ≤ m ≤ m_*`: the bounds at its left end give the bounds on the
whole block, by the continuity test. -/
lemma block (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    (hcΩ : 0 < cΩ) (hcΩ' : cΩ ≤ 1 / 4) (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b)
    (N : Num K cΩ aΩ Y A j₀ p q Λ R) {m : ℕ} (hm : 1 ≤ m) (hmΛ : (m : ℝ) + 1 ≤ Λ) {ρ ρ' : ℝ}
    (hρ : (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ) (hρ' : ρ' = ρ * (1 + K.C₉ / (m + 1))) (hρ'' : ρ' ≤ (q : ℝ) ^ (1 / 4 : ℝ))
    (hτa : ∃ τ, At K.RT q chart c ((m + 1) * q - ρ) τ ∧ ‖τ‖ ≤ K.η * ρ / 2)
    (hβa : ∀ i < m, ‖pos i ((m + 1) * q - ρ)‖ < 1 / 50 ∧
      ‖AJ ((m + 1) * q - ρ) (pos i ((m + 1) * q - ρ))‖ ≤ (5 * K.C₇ + 3) * m * ρ) :
    ∀ t ∈ Icc ((m + 1) * (q : ℝ) - ρ) ((m + 2) * (q : ℝ) - ρ'),
      (∃ τ, At K.RT q chart c t τ ∧ ‖τ‖ ≤ K.η * ρ' / 2) ∧
      ∀ i ≤ m, ‖pos i t‖ < 1 / 50 ∧ ‖AJ t (pos i t)‖ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by
  set a := (m + 1) * (q : ℝ) - ρ with ha
  set e := (m + 2) * (q : ℝ) - ρ' with he
  have hq0 : (0:ℝ) < q := by linarith [N.q0]
  have hC7 := K.C₇_nonneg
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hC9 := K.one_le_C₉
  have h15 : (0:ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hρ0 : 0 < ρ := h15.trans_le hρ
  have hfrac : 0 ≤ K.C₉ / ((m:ℝ) + 1) := by positivity
  have hρρ' : ρ ≤ ρ' := by rw [hρ']; nlinarith
  have hρ'0 : 0 < ρ' := hρ0.trans_le hρρ'
  have hηρ0 : 0 < K.η * ρ' := mul_pos K.η_pos hρ'0
  have hηρ : K.η * ρ' ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by nlinarith [K.η_le, N.e1]
  have haq : (q : ℝ) - 4 ≤ a := by have := N.e4; rw [ha]; nlinarith
  have hΛρ : (5 * K.C₇ + 3) * (m + 1) * ρ' < (q : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_le_of_lt ?_ N.c10
    have : 0 ≤ Λ := by linarith
    gcongr
  have hRT : K.RT + K.η * ρ' < q := by linarith [N.RT1]
  have hJ := N.J2.2.2
  -- `|β| ≤ q^{1/3}` keeps the point well inside the chart
  set δ := (q : ℝ) ^ (1 / 3 : ℝ) / (π * JJ q) with hδ
  have hδ1 : δ < 1 / 50 := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    have h1 := N.J1
    have h2 : cΩ * JJ q ≤ 1 / 4 * JJ q := by gcongr
    have h3 := Real.pi_gt_three
    have h4 : 3 * (JJ q : ℝ) ≤ π * JJ q := by gcongr
    linarith [K.C₁₂_one]
  set Z : Set ℝ := {d | d ∈ Near K.RT q chart c (K.η * ρ') ∧
    ∀ i < m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)} with hZ
  have hZδ : ∀ d ∈ Near K.RT q chart c (K.η * ρ'), ∀ i, (‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) →
      ‖pos i d‖ ≤ δ := fun d hd i h => by
    have h1 := W.AJ_lower d (Near.mono hηρ hd) (pos i d) (by simpa using h.1)
    rw [hδ, le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans h.2
  have hβcont : ∀ i, ContinuousOn (fun d => AJ d (pos i d))
      (Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) ∩ {d | ‖pos i d‖ < 1 / 50}) := fun i =>
    W.AJ_cont.comp (continuousOn_id.prodMk ((W.pos_cont i).mono inter_subset_left)) fun d hd =>
      ⟨hd.1, by simpa using hd.2⟩
  have hNcl := Near.isClosed W.chart_diff W.c_cont hRT (b := e) haq
  have hZcl : IsClosed (Z ∩ Icc a e) := by
    have h1 : Z ∩ Icc a e = ⋂ i : ℕ, {d ∈ Near K.RT q chart c (K.η * ρ') ∩ Icc a e |
        i < m → ‖pos i d‖ ≤ δ ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)} := by
      ext d
      simp only [hZ, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ i
        exact ⟨⟨h1, h3⟩, fun hi => ⟨hZδ d h1 i (h2 i hi), (h2 i hi).2⟩⟩
      · intro h
        exact ⟨⟨(h 0).1.1, fun i hi => ⟨((h i).2 hi).1.trans_lt hδ1, ((h i).2 hi).2⟩⟩, (h 0).1.2⟩
    rw [h1]
    refine isClosed_iInter fun i => ?_
    by_cases hi : i < m
    swap
    · have h2 : {d ∈ Near K.RT q chart c (K.η * ρ') ∩ Icc a e |
          i < m → ‖pos i d‖ ≤ δ ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)} =
          Near K.RT q chart c (K.η * ρ') ∩ Icc a e := by
        ext d; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hi⟩⟩
      rw [h2]; exact hNcl
    have h2 : IsClosed ((Near K.RT q chart c (K.η * ρ') ∩ Icc a e) ∩ (fun d => ‖pos i d‖) ⁻¹' Iic δ) :=
      (((W.pos_cont i).mono (inter_subset_left.trans (Near.mono hηρ))).norm).preimage_isClosed_of_isClosed
        hNcl isClosed_Iic
    have h3 := (((hβcont i).mono (t := (Near K.RT q chart c (K.η * ρ') ∩ Icc a e) ∩ (fun d => ‖pos i d‖) ⁻¹' Iic δ)
      (fun d hd => ⟨Near.mono hηρ hd.1.1, lt_of_le_of_lt hd.2 hδ1⟩)).norm).preimage_isClosed_of_isClosed
        h2 (isClosed_Iic (a := (q : ℝ) ^ (1 / 3 : ℝ)))
    convert h3 using 1
    ext d
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, hi, true_implies]
    tauto
  have himp := fun t (ht : t ∈ Icc a e) (htZ : Icc a t ⊆ Z) =>
    W.block_improve T hA hinv hcΩ N hm hmΛ hρ hρ' hρ'' ht.1 ht.2 hτa (fun i hi => (hβa i hi).2)
      (fun d hd => (htZ hd).1) (fun d hd => (htZ hd).2)
  have hall : Icc a e ⊆ Z := by
    refine bootstrap hZcl ?_ fun t ht htZ => ?_
    · obtain ⟨τ, h1, h2⟩ := hτa
      refine ⟨⟨haq, τ, h1, h2.trans ?_⟩, fun i hi => ⟨(hβa i hi).1, (hβa i hi).2.trans ?_⟩⟩
      · nlinarith [K.η_pos]
      · refine le_trans ?_ hΛρ.le
        have : (5 * K.C₇ + 3) * m * ρ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by gcongr; linarith
        exact this
    · obtain ⟨⟨τ, h1, h2⟩, h3⟩ := himp t ht htZ
      have htq := haq.trans ht.1
      have htN : t ∈ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) := ⟨htq, τ, h1, by linarith⟩
      have h4 := (Near.nhds W.chart_inj W.chart_diff W.c_cont htq h1
        (show 0 < K.η * ρ' / 2 by positivity)).filter_mono
        (nhdsWithin_mono t (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 haq) : Icc a e ⊆ _))
      have h5 : ∀ᶠ d in 𝓝[Icc a e] t, d ∈ Near K.RT q chart c (K.η * ρ') := by
        filter_upwards [h4, self_mem_nhdsWithin] with d ⟨τ', h5, h6⟩ hd
        refine ⟨haq.trans hd.1, τ', h5, ?_⟩
        have := norm_add_le (τ' - τ) τ
        rw [sub_add_cancel] at this
        linarith
      have hN3 : 𝓝[Icc a e] t ≤ 𝓝[Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))] t :=
        le_inf inf_le_left (le_principal_iff.2 (h5.mono fun d hd => Near.mono hηρ hd))
      have h6 : ∀ i < m, ∀ᶠ d in 𝓝[Icc a e] t, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
        intro i hi
        obtain ⟨h7, h8⟩ := h3 i hi.le
        have h9 : ∀ᶠ d in 𝓝[Icc a e] t, ‖pos i d‖ < 1 / 50 :=
          hN3 (((W.pos_cont i).norm t htN).eventually (eventually_lt_nhds h7))
        have hN4 : 𝓝[Icc a e] t ≤
            𝓝[Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) ∩ {d | ‖pos i d‖ < 1 / 50}] t :=
          le_inf inf_le_left (le_principal_iff.2 (by
            filter_upwards [h5, h9] with d hd hd' using ⟨Near.mono hηρ hd, hd'⟩))
        have h10 : ∀ᶠ d in 𝓝[Icc a e] t, ‖AJ d (pos i d)‖ < (q : ℝ) ^ (1 / 3 : ℝ) :=
          hN4 (((hβcont i).norm t ⟨htN, h7⟩).eventually (eventually_lt_nhds (h8.trans_lt hΛρ)))
        filter_upwards [h9, h10] with d h11 h12 using ⟨h11, h12.le⟩
      have h7 : ∀ᶠ d in 𝓝[Icc a e] t, ∀ i ∈ Finset.range m,
          ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) :=
        (Finset.eventually_all _).2 fun i hi => h6 i (Finset.mem_range.1 hi)
      filter_upwards [h5, h7] with d hd hd' using ⟨hd, fun i hi => hd' i (Finset.mem_range.2 hi)⟩
  exact fun t ht => himp t ht ((Icc_subset_Icc le_rfl ht.2).trans hall)

/-- The tail `d ≥ C₈ U q`. -/
lemma tail_bound (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b) (N : Num K cΩ aΩ Y A j₀ p q Λ R) {d : ℝ}
    (hd : K.C₈ * UU p * q ≤ d) : ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.C₂₄ := by
  obtain ⟨w, hw, hcw⟩ := W.tail d hd
  have hq0 : (0:ℝ) < q := by linarith [N.q0]
  have hU := N.tail'
  have h1 : UU p ≤ d / q := by
    rw [le_div_iff₀ hq0]
    refine le_trans ?_ hd
    have := K.C₈_one
    have h2 : 0 ≤ UU p := by linarith
    gcongr; nlinarith
  have h2 := Nat.lt_floor_add_one (d / q / 2)
  have h3 : UU p / 2 - 1 < ⌊d / q / 2⌋₊ := by linarith
  have h4 : (0:ℝ) < ⌊d / q / 2⌋₊ := by linarith
  have hC1 : 0 < 1 + 1 / K.C₁ := by have := K.C₁_pos; positivity
  have hlog : 0 < Real.log (1 + 1 / K.C₁) := Real.log_pos (by have := K.C₁_pos; simp [this])
  have h5 : ‖w‖ < Real.log (1 + 1 / K.C₁) := by
    refine hw.trans_lt ?_
    rw [div_lt_iff₀ h4]
    exact N.tail.trans (by gcongr)
  have h6 : ‖exp w‖ < 1 + 1 / K.C₁ := by
    rw [norm_exp, ← Real.lt_log_iff_exp_lt hC1]
    exact (re_le_norm w).trans_lt h5
  obtain ⟨T, hT, hT', hT''⟩ := W.lem24 _ h6
  exact ⟨T - q, ⟨by simpa using hT, by simpa using hcw.trans hT'⟩, hT''⟩

/-- **Proposition 21.5.** For every choice of the constants (which may depend on `θ`) there is `p₀` such that for
`p ≥ p₀` every point of the ray of the sibling of depth at least `n(q-4)`, and its landing point, have a coordinate
`T`, `|T| > RT` (it is unique, by `Ray.chart_inj`), with `|T - q| < q^{1/4}`. Given: the facts at the root (`Root`),
the filled Julia set and the vertex (`Julia`), and the facts along the ray (`Ray`). -/
theorem prop_21_5 (K : Consts) (cΩ aΩ CΩ Y : ℝ) (hcΩ : 0 < cΩ) (hcΩ' : cΩ ≤ 1 / 4) (hCΩ : 0 ≤ CΩ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ (q : ℕ) (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ)
      (chart ψS : ℂ → ℂ) (c : ℝ → ℂ) (land : ℂ) (pos : ℕ → ℝ → ℂ) (AJ : ℝ → ℂ → ℂ) (b : ℝ → ℂ),
      Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y → Julia f n Ψ D₀ →
      Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b →
      (∀ d : ℝ, (q : ℝ) - 4 ≤ d →
        ∃ T : ℂ, K.RT < ‖T‖ ∧ c d = chart T ∧ ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ)) ∧
      ∃ T : ℂ, K.RT < ‖T‖ ∧ land = chart T ∧ ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨A, j₀, hA, hinv⟩ := Root.lemma_21_2 cΩ aΩ CΩ Y hcΩ hcΩ' hCΩ
  obtain ⟨p₀, hp₀⟩ := exists_num K (aΩ := aΩ) (Y := |Y|) (A := A) j₀ hcΩ (abs_nonneg Y) hA.le
  refine ⟨p₀, fun p hp q f n Ψ φ D₀ Ω chart ψS c land pos AJ b T Jul W => ?_⟩
  obtain ⟨Λ, R, N⟩ := hp₀ p hp q W.q_def
  rw [abs_of_nonneg (by linarith [T.one_le] : 0 ≤ Y)] at N
  have hinv := hinv f n Ψ φ D₀ Ω T (Jul.below T)
  have hq0 : (0:ℝ) < q := by linarith [N.q0]
  have h15 : (0:ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have h14 : (0:ℝ) < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hC7 := K.C₇_nonneg
  have fin : ∀ {d r : ℝ}, r < (q : ℝ) ^ (1 / 4 : ℝ) → (∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ r) →
      ∃ T : ℂ, K.RT < ‖T‖ ∧ c d = chart T ∧ ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ) := by
    rintro d r hr ⟨τ, h1, h2⟩
    exact ⟨q + τ, h1.1, h1.2, by rw [add_sub_cancel_left]; exact h2.trans_lt hr⟩
  constructor
  swap
  · refine ⟨q, ?_, W.land_eq, by simpa using h14⟩
    have h3 : (0:ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by positivity
    rw [Complex.norm_natCast]; linarith [N.RT1]
  -- the radii
  set ρ := rho K.C₉ ((q : ℝ) ^ (1 / 5 : ℝ)) with hρdef
  have hρl : ∀ m, 1 ≤ m → (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ m := fun m hm => (rho_bounds K.one_le_C₉ h15 hm).1
  have hρu : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Λ → ρ m < (q : ℝ) ^ (1 / 4 : ℝ) := fun m hm hmΛ => by
    refine (rho_bounds K.one_le_C₉ h15 hm).2.trans_lt (lt_of_le_of_lt ?_ N.pow)
    rw [mul_comm]
    have := K.one_le_C₉
    gcongr
  have hηhalf : ∀ {r : ℝ}, 0 < r → r ≤ (q : ℝ) ^ (1 / 4 : ℝ) → K.η * r / 2 < (q : ℝ) ^ (1 / 4 : ℝ) :=
    fun h1 h2 => by nlinarith [K.η_le]
  set ms := ⌈K.C₈ * UU p⌉₊ + 2 with hms
  have hU0 : 0 ≤ K.C₈ * UU p := mul_nonneg (zero_le_one.trans K.C₈_one) (by linarith [N.tail'])
  have hmsΛ : (ms : ℝ) + 1 ≤ Λ := by
    have h1 := Nat.ceil_lt_add_one hU0
    have h2 := N.ms
    rw [hms]; push_cast; linarith
  have hblock : ∀ m, 1 ≤ m → m ≤ ms + 1 →
      (∀ d ∈ Icc ((q : ℝ) - 4) ((m + 1) * q - ρ m), ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.η * ρ m / 2) ∧
      ∀ i < m, ‖pos i ((m + 1) * q - ρ m)‖ < 1 / 50 ∧
        ‖AJ ((m + 1) * q - ρ m) (pos i ((m + 1) * q - ρ m))‖ ≤ (5 * K.C₇ + 3) * m * ρ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have e : (((1 : ℕ) : ℝ) + 1) * q = 2 * q := by norm_num
      rw [e, hρdef, rho_one]
      refine ⟨W.first_block N, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      rw [W.pos_zero, W.AJ_zero]
      simp only [norm_zero]
      exact ⟨by norm_num, by positivity⟩
    | succ m hm ih =>
      intro hm'
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hmΛ : (m : ℝ) + 1 ≤ Λ := by
        have : (m : ℝ) ≤ ms := by exact_mod_cast (by omega : m ≤ ms)
        linarith
      have hρs : ρ (m + 1) = ρ m * (1 + K.C₉ / (m + 1)) := rho_succ _ _ hm
      have hρ1 := hρl m hm
      have hρ1' := hρl (m + 1) (by omega)
      have hρ2 := hρu (m + 1) (by omega) (by push_cast; exact hmΛ)
      have hρm : ρ m ≤ ρ (m + 1) := by
        rw [hρs]
        have : 0 ≤ K.C₉ / ((m:ℝ) + 1) := div_nonneg (zero_le_one.trans K.one_le_C₉) (by positivity)
        nlinarith
      have h4 := N.e4
      have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hle : (q : ℝ) - 4 ≤ (m + 1) * q - ρ m := by nlinarith
      have hb := W.block T hA.le hinv hcΩ hcΩ' N hm hmΛ hρ1 hρs hρ2.le (ih1 _ ⟨hle, le_rfl⟩) ih2
      have e : (((m + 1 : ℕ) : ℝ) + 1) * q - ρ (m + 1) = (m + 2) * q - ρ (m + 1) := by push_cast; ring
      rw [e]
      constructor
      · intro d hd
        rcases le_total d ((m + 1) * q - ρ m) with h | h
        · obtain ⟨τ, h5, h6⟩ := ih1 d ⟨hd.1, h⟩
          exact ⟨τ, h5, h6.trans (by have := K.η_pos; gcongr)⟩
        · exact (hb d ⟨h, hd.2⟩).1
      · intro i hi
        have := (hb ((m + 2) * q - ρ (m + 1)) ⟨by nlinarith, le_rfl⟩).2 i (by omega)
        push_cast
        exact this
  intro d hd
  -- the overlap
  rcases le_total d (((ms + 1 : ℕ) + 1) * q - ρ (ms + 1)) with h | h
  · have h1 := hρl (ms + 1) (by omega)
    have h2 := hρu (ms + 1) (by omega) (by push_cast; exact hmsΛ)
    exact fin (hηhalf (h15.trans_le h1) h2.le) ((hblock (ms + 1) (by omega) le_rfl).1 d ⟨hd, h⟩)
  · refine fin N.c24 (W.tail_bound N (le_trans ?_ h))
    have h2 := hρu (ms + 1) (by omega) (by push_cast; exact hmsΛ)
    have h3 := Nat.le_ceil (K.C₈ * UU p)
    have h4 := N.e4
    have h5 : K.C₈ * UU p * q ≤ ms * q := by
      gcongr; rw [hms]; push_cast; linarith
    push_cast
    nlinarith

end Ray

/-- The hypotheses `Ray` alone can be satisfied for every `p ≥ 1`: a constant ray at `T = q`, with all positions at
the origin. (This does not show that `Root`, `Julia` and `Ray` hold together; that is the content of Sections 14-20.) -/
example : ∃ K : Consts, ∀ p : ℕ, 1 ≤ p → ∃ (q : ℕ) (Ψ φ : ℂ → ℂ) (Ω : ℤ → ℝ → Set ℂ) (chart ψS : ℂ → ℂ)
    (c : ℝ → ℂ) (land : ℂ) (pos : ℕ → ℝ → ℂ) (AJ : ℝ → ℂ → ℂ) (b : ℝ → ℂ),
    Ray K p q (fun z => z ^ 2) 1 Ψ φ Ω 1 chart ψS c land pos AJ b := by
  refine ⟨⟨1 / 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, fun _ => 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    tendsto_const_nhds⟩, fun p hp => ?_⟩
  set q := ⌊(p : ℝ) ^ ((1 / 2 : ℝ) / 2)⌋₊ with hq
  have hq1 : 1 ≤ q := by
    rw [hq, Nat.one_le_floor_iff]; exact Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  have hq0 : (0:ℝ) < ‖(q:ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast hq1
  have hU : 0 ≤ UU p := by unfold UU; positivity
  have hAt : ∀ {d : ℝ} {τ : ℂ}, At 0 q (fun z => z) (fun _ => (q : ℂ)) d τ → τ = 0 := fun h => by
    simpa using h.2
  have h0 : ∀ d : ℝ, At 0 q (fun z => z) (fun _ => (q : ℂ)) d 0 := fun d => ⟨by simpa using hq0, by simp⟩
  refine ⟨q, fun z => z, fun _ => JJ q, fun _ _ => univ, fun z => z, fun _ => q, fun _ => q, q, fun _ _ => 0,
    fun _ x => (π * JJ q : ℝ) * x, fun _ => 0, ?_⟩
  constructor
  case q_def => exact hq
  case chart_inj => exact fun x _ y _ h => h
  case chart_diff => exact differentiableOn_id
  case c_cont => exact continuousOn_const
  case im_tau => intro d _ τ h; rw [hAt h]; simp
  case start => exact ⟨0, h0 _, by simpa using hU⟩
  case passage => intro d _ _ τ h _; rw [hAt h]; simp
  case lem205 => intro ρ _ _ d _ _ τ h _; simp
  case lem206 =>
    intro m _ ρ' ρ h1 _ _ d₁ _ _ _ d _ τ h
    have : 0 ≤ ρ' := le_trans (by positivity) h1
    rw [hAt h]; simpa using this
  case lem202 =>
    intro m _ s t _ _ _
    refine ⟨fun _ _ => 0, fun i _ _ => ⟨continuousOn_const, fun d _ => ⟨trivial, fun τ h => ?_⟩⟩⟩
    rw [hAt h]; simp [Phi]
  case pos_cont => exact fun i => continuousOn_const
  case pos_zero => exact fun _ => rfl
  case AJ_zero => intro d; simp
  case AJ_cont => exact Continuous.continuousOn (by unfold Function.uncurry; fun_prop)
  case AJ_lower =>
    intro d _ x _
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  case tail => intro d _; exact ⟨0, by rw [norm_zero]; positivity, rfl⟩
  case lem24 => intro ν _; exact ⟨q, hq0, rfl, by simp⟩
  case land_eq => rfl

end GeneralMultibrot.SatelliteChains
