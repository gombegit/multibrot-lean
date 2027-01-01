/- Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Chains.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module

public import GeneralMultibrot.UnboundedHardBarrierProfiles
public import GeneralMultibrot.SatelliteChainArea
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Chains of passages and the ray of the sibling

Section 21 of [Jas26b] (pages 124-130).

* `Julia.lemma_21_1`: Lemma 21.1, the area bound for the components of `{Re G > 1}` and `{Re G < -1}`.
* `Julia.lemma_21_2`: Lemma 21.2, the inverse estimate.
* `prop_21_3`: Proposition 21.3, the variation of `τ` along a chain of `m` passages (`chain_core` is its proof).
* `exists_num`: every comparison "for large `p`" in the proof of Proposition 21.5.
* `Ray.prop_21_5`: Proposition 21.5, `|T - q| < q^{1/4}` on the ray of the sibling from the depth `n(q-4)` on.

The results of the paper that these proofs use are the fields of three structures: `Root` (Section 18), `Julia` (the
filled Julia set, 18.1, 18.4) and `Ray` (Sections 2, 14, 16, 17, 20). Each field names its source.

Differences from the proofs in the paper: in Lemma 21.1 no simple closed polygon and no Jordan curve is used, but
continuous logarithms (`Line`, `Same`, `Julia.transfer`); in Lemma 21.2 an area estimate replaces Koebe's theorem. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace GeneralMultibrot.SatelliteChains
open GeneralMultibrot.SatelliteChainArea

/-- `osc` of a real function on `[a,b]`, as in Section 21.3. -/
noncomputable def osc (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (f '' Icc a b) - sInf (f '' Icc a b)

section osc
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma exists_max (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, sSup (f '' Icc a b) = f t ∧ ∀ s ∈ Icc a b, f s ≤ f t := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hf
  exact ⟨t, ht, IsGreatest.csSup_eq ⟨mem_image_of_mem f ht, by rintro _ ⟨s, hs, rfl⟩; exact h hs⟩, fun s hs => h hs⟩

lemma exists_min (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, sInf (f '' Icc a b) = f t ∧ ∀ s ∈ Icc a b, f t ≤ f s := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf
  exact ⟨t, ht, IsLeast.csInf_eq ⟨mem_image_of_mem f ht, by rintro _ ⟨s, hs, rfl⟩; exact h hs⟩, fun s hs => h hs⟩

lemma osc_le_iff (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {r : ℝ} :
    osc f a b ≤ r ↔ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f s - f t ≤ r := by
  obtain ⟨p, hp, hp', hpm⟩ := exists_max hab hf
  obtain ⟨n, hn, hn', hnm⟩ := exists_min hab hf
  rw [osc, hp', hn']
  exact ⟨fun h s hs t ht => by linarith [hpm s hs, hnm t ht], fun h => h p hp n hn⟩

lemma sub_le_osc (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : f s - f t ≤ osc f a b := (osc_le_iff hab hf).1 le_rfl s hs t ht

lemma osc_nonneg (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : 0 ≤ osc f a b := by
  simpa using sub_le_osc hab hf (left_mem_Icc.2 hab) (left_mem_Icc.2 hab)

lemma osc_mono (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) : osc f c d ≤ osc f a b := by
  have hs := Icc_subset_Icc hac hdb
  exact (osc_le_iff hcd (hf.mono hs)).2 fun s h t h' => sub_le_osc hab hf (hs h) (hs h')

end osc

/-- The conclusion of Lemma 21.2 for one path `x`, `y = Φ_j(x)`, on the interval `[a,b]`, with the error `R`:
`osc Re x ≤ R` or (21.1). -/
def Alt (x y : ℝ → ℂ) (R a b : ℝ) : Prop :=
  osc (fun t => (x t).re) a b ≤ R ∨ ∀ t ∈ Icc a b,
    -sSup ((fun t => (y t).re) '' Icc a b) - R ≤ (x t).re ∧
    (x t).re ≤ -sInf ((fun t => (y t).re) '' Icc a b) + R

/-- pointwise form of `Alt` for real functions -/
def AltR (X Y : ℝ → ℝ) (R a b : ℝ) : Prop :=
  (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, X s - X t ≤ R) ∨ ∀ t ∈ Icc a b,
    (∃ s ∈ Icc a b, -Y s - R ≤ X t) ∧ ∃ s ∈ Icc a b, X t ≤ -Y s + R

lemma Alt.real {x y : ℝ → ℂ} {R a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hy : ContinuousOn y (Icc a b)) (h : Alt x y R a b) :
    AltR (fun t => (x t).re) (fun t => (y t).re) R a b := by
  have hx' : ContinuousOn (fun t => (x t).re) (Icc a b) := continuous_re.comp_continuousOn hx
  have hy' : ContinuousOn (fun t => (y t).re) (Icc a b) := continuous_re.comp_continuousOn hy
  rcases h with h | h
  · exact Or.inl ((osc_le_iff hab hx').1 h)
  · obtain ⟨p, hp, hp', -⟩ := exists_max hab hy'
    obtain ⟨n, hn, hn', -⟩ := exists_min hab hy'
    rw [hp', hn'] at h
    exact Or.inr fun t ht => ⟨⟨p, hp, (h t ht).1⟩, ⟨n, hn, (h t ht).2⟩⟩

lemma AltR.neg {X Y : ℝ → ℝ} {R a b : ℝ} (h : AltR X Y R a b) :
    AltR (fun t => -X t) (fun t => -Y t) R a b := by
  rcases h with h | h
  · exact Or.inl fun s hs t ht => by linarith [h t ht s hs]
  · refine Or.inr fun t ht => ?_
    obtain ⟨⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩ := h t ht
    exact ⟨⟨s', hs', by linarith⟩, ⟨s, hs, by linarith⟩⟩

/-- the subinterval `I''` of the proof: a maximum point, and `T` drops by exactly `c` -/
lemma exists_drop {T : ℝ → ℝ} {a b c : ℝ} (hT : ContinuousOn T (Icc a b)) (hc : 0 ≤ c)
    {p n : ℝ} (hp : p ∈ Icc a b) (hn : n ∈ Icc a b) (hpn : c ≤ T p - T n) :
    ∃ a' b' r, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ p ∈ Icc a' b' ∧ r ∈ Icc a' b' ∧ T r = T p - c ∧
      ∀ t ∈ Icc a' b', T p - c ≤ T t := by
  rcases le_total p n with h | h
  · have hsub : Icc p n ⊆ Icc a b := Icc_subset_Icc hp.1 hn.2
    have hcl : IsClosed (Icc p n ∩ T ⁻¹' {T p - c}) :=
      (hT.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hne : (Icc p n ∩ T ⁻¹' {T p - c}).Nonempty := by
      obtain ⟨r, hr, h'⟩ := intermediate_value_Icc' h (hT.mono hsub)
        (show T p - c ∈ Icc (T n) (T p) from ⟨by linarith, by linarith⟩)
      exact ⟨r, hr, h'⟩
    have hbd : BddBelow (Icc p n ∩ T ⁻¹' {T p - c}) := ⟨p, fun t ht => ht.1.1⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.csInf_mem hne hbd
    set r := sInf (Icc p n ∩ T ⁻¹' {T p - c})
    refine ⟨p, r, r, hp.1, h1, h2.trans hn.2, ⟨le_rfl, h1⟩, ⟨h1, le_rfl⟩, h3, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨r', hr', h'⟩ := intermediate_value_Icc' ht.1
      (hT.mono ((Icc_subset_Icc le_rfl (ht.2.trans h2)).trans hsub))
      (show T p - c ∈ Icc (T t) (T p) from ⟨hlt.le, by linarith⟩)
    have h4 : r ≤ r' := csInf_le hbd ⟨⟨hr'.1, hr'.2.trans (ht.2.trans h2)⟩, h'⟩
    have h5 : r' = t := le_antisymm hr'.2 (ht.2.trans h4)
    rw [h5] at h'
    exact hlt.ne h'
  · have hsub : Icc n p ⊆ Icc a b := Icc_subset_Icc hn.1 hp.2
    have hcl : IsClosed (Icc n p ∩ T ⁻¹' {T p - c}) :=
      (hT.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hne : (Icc n p ∩ T ⁻¹' {T p - c}).Nonempty := by
      obtain ⟨r, hr, h'⟩ := intermediate_value_Icc h (hT.mono hsub)
        (show T p - c ∈ Icc (T n) (T p) from ⟨by linarith, by linarith⟩)
      exact ⟨r, hr, h'⟩
    have hbd : BddAbove (Icc n p ∩ T ⁻¹' {T p - c}) := ⟨p, fun t ht => ht.1.2⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.csSup_mem hne hbd
    set r := sSup (Icc n p ∩ T ⁻¹' {T p - c})
    refine ⟨r, p, r, hn.1.trans h1, h2, hp.2, ⟨h2, le_rfl⟩, ⟨le_rfl, h2⟩, h3, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨r', hr', h'⟩ := intermediate_value_Icc ht.2
      (hT.mono ((Icc_subset_Icc (h1.trans ht.1) le_rfl).trans hsub))
      (show T p - c ∈ Icc (T t) (T p) from ⟨hlt.le, by linarith⟩)
    have h4 : r' ≤ r := le_csSup hbd ⟨⟨(h1.trans ht.1).trans hr'.1, hr'.2⟩, h'⟩
    have h5 : r' = t := le_antisymm (h4.trans ht.1) hr'.1
    rw [h5] at h'
    exact hlt.ne h'

/-- first inequality of (21.5), pointwise: on `[a,b]` the maximum of `X` is at least `i max T - E` -/
def Up (T X : ℝ → ℝ) (i E a b : ℝ) : Prop := ∃ t ∈ Icc a b, ∀ s ∈ Icc a b, i * T s - E ≤ X t

/-- one step of the induction in Proposition 21.3, for the maximum -/
lemma step {T X Y X' : ℝ → ℝ} {a b R B i : ℝ} (hT : ContinuousOn T (Icc a b)) (hi : 1 ≤ i) (hR : 0 < R)
    (hRB : 2 * B ≤ R) (hab : a ≤ b)
    (halt : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → AltR X Y R a' b')
    (hX' : ∀ t ∈ Icc a b, T t - Y t - 2 * B ≤ X' t)
    (ih : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
      (∃ s ∈ Icc a' b', ∃ t ∈ Icc a' b', (6 * i - 2) * R ≤ T s - T t) →
      Up T X i ((3 * i ^ 2 - 2 * i) * R) a' b' ∧
      Up (fun t => -T t) (fun t => -X t) i ((3 * i ^ 2 - 2 * i) * R) a' b')
    (hosc : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, (6 * (i + 1) - 2) * R ≤ T s - T t) :
    Up T X' (i + 1) ((3 * (i + 1) ^ 2 - 2 * (i + 1)) * R) a b := by
  obtain ⟨p, hp, -, hpm⟩ := exists_max hab hT
  obtain ⟨s, hs, n, hn, hsn⟩ := hosc
  have hc : 0 ≤ (6 * i - 2) * R := by nlinarith
  obtain ⟨a', b', r, h1, h2, h3, hp', hr, hTr, hTt⟩ := exists_drop hT hc hp hn
    (by nlinarith [hpm s hs] : (6 * i - 2) * R ≤ T p - T n)
  obtain ⟨⟨t₀, ht₀, h4⟩, ⟨t₁, ht₁, h5⟩⟩ := ih a' b' h1 h2 h3 ⟨p, hp', r, hr, by linarith⟩
  have h4 := h4 p hp'
  have h5 := h5 r hr
  simp only [hTr] at h5
  have hsub := Icc_subset_Icc h1 h3
  rcases halt a' b' h1 h2 h3 with h | h
  · have := h t₀ ht₀ t₁ ht₁
    nlinarith
  · obtain ⟨-, u, hu, h6⟩ := h t₀ ht₀
    refine ⟨u, hsub hu, fun v hv => ?_⟩
    have h7 := hX' u (hsub hu)
    have h8 := hTt u hu
    have h9 : (i + 1) * T v ≤ (i + 1) * T p := mul_le_mul_of_nonneg_left (hpm v hv) (by linarith)
    nlinarith

/-- **Proposition 21.3, quantitative core.** Lemma 21.2 enters through `halt`: its conclusion for each path
`x i`, `1 ≤ i ≤ m`, on every closed subinterval, with the common error `R`. -/
theorem chain_core {m : ℕ} (hm : 1 ≤ m) {B R a b : ℝ} (hB : 1 ≤ B) (hRB : 2 * B ≤ R) (hab : a ≤ b)
    {τ : ℝ → ℂ} {β x y : ℕ → ℝ → ℂ} (hτ : ContinuousOn τ (Icc a b))
    (hβ : ∀ i ≤ m, ContinuousOn (β i) (Icc a b))
    (hx : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (x i) (Icc a b))
    (hy : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (y i) (Icc a b))
    (hβ0 : ∀ t ∈ Icc a b, β 0 t = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖x i t - τ t + β (i - 1) t‖ ≤ B)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖y i t - β i t‖ ≤ B)
    (halt : ∀ i, 1 ≤ i → i ≤ m → ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → Alt (x i) (y i) R a' b') :
    osc (fun t => (τ t).re) a b ≤ osc (fun t => (τ t - β m t).re) a b / (m + 1) + 6 * (m + 1) * R ∧
    ∀ i, 1 ≤ i → i ≤ m → osc (fun t => (β (i - 1) t).re) a b
      ≤ osc (fun t => (τ t).re) a b + osc (fun t => (β i t).re) a b + 4 * B + 2 * R := by
  have hR : 0 < R := by linarith
  have cre {f : ℝ → ℂ} {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun t => (f t).re) s :=
    continuous_re.comp_continuousOn hf
  have hT := cre hτ
  have h1r : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, |(x i t).re - (τ t).re + (β (i - 1) t).re| ≤ B :=
    fun i hi hi' t ht => by simpa using (abs_re_le_norm _).trans (h1 i hi hi' t ht)
  have h2r : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, |(y i t).re - (β i t).re| ≤ B :=
    fun i hi hi' t ht => by simpa using (abs_re_le_norm _).trans (h2 i hi hi' t ht)
  have haltR : ∀ i, 1 ≤ i → i ≤ m → ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
      AltR (fun t => (x i t).re) (fun t => (y i t).re) R a' b' := fun i hi hi' a' b' ha h hb =>
    (halt i hi hi' a' b' ha h hb).real h ((hx i hi hi').mono (Icc_subset_Icc ha hb))
      ((hy i hi hi').mono (Icc_subset_Icc ha hb))
  constructor
  · -- `X i` for `1 ≤ i ≤ m + 1`
    set X : ℕ → ℝ → ℝ := fun i t => if i ≤ m then (x i t).re else (τ t - β m t).re with hX
    have key : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
        (∃ s ∈ Icc a' b', ∃ t ∈ Icc a' b', (6 * (i : ℝ) - 2) * R ≤ (τ s).re - (τ t).re) →
        Up (fun t => (τ t).re) (X i) i ((3 * (i : ℝ) ^ 2 - 2 * i) * R) a' b' ∧
        Up (fun t => -(τ t).re) (fun t => -X i t) i ((3 * (i : ℝ) ^ 2 - 2 * i) * R) a' b' := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ a' b' ha h hb _
        have hs := Icc_subset_Icc ha hb
        have hx1 : ∀ t ∈ Icc a' b', |(x 1 t).re - (τ t).re| ≤ B := fun t ht => by
          simpa [hβ0 t (hs ht)] using h1r 1 le_rfl hm t (hs ht)
        obtain ⟨p, hp, -, hpm⟩ := exists_max h (hT.mono hs)
        obtain ⟨n, hn, -, hnm⟩ := exists_min h (hT.mono hs)
        simp only [hX, hm, ite_true]
        constructor
        · refine ⟨p, hp, fun s hs' => ?_⟩
          have := abs_le.1 (hx1 p hp); have := hpm s hs'
          push_cast; linarith
        · refine ⟨n, hn, fun s hs' => ?_⟩
          have := abs_le.1 (hx1 n hn); have := hnm s hs'
          push_cast; linarith
      | succ i hi ih =>
        intro hi' a' b' ha h hb hosc
        have him : i ≤ m := by omega
        have ih := ih (by omega)
        have hs := Icc_subset_Icc ha hb
        have hXi : X i = fun t => (x i t).re := by ext t; simp [hX, him]
        rw [hXi] at ih
        have hnext : ∀ t ∈ Icc a' b', |X (i + 1) t - (τ t).re + (y i t).re| ≤ 2 * B := fun t ht => by
          have e2 := abs_le.1 (h2r i hi him t (hs ht))
          rw [abs_le]
          by_cases hlt : i + 1 ≤ m
          · have e1 := abs_le.1 (h1r (i + 1) (by omega) hlt t (hs ht))
            simp only [hX, hlt, ite_true, Nat.add_sub_cancel] at e1 ⊢
            constructor <;> linarith
          · have : i = m := by omega
            subst this
            simp only [hX, hlt, ite_false, sub_re]
            constructor <;> linarith
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
        push_cast at hosc ⊢
        constructor
        · exact step (hT.mono hs) hi1 hR hRB h
            (fun a'' b'' h1 h2 h3 => haltR i hi him a'' b'' (ha.trans h1) h2 (h3.trans hb))
            (fun t ht => by linarith [(abs_le.1 (hnext t ht)).1])
            (fun a'' b'' h1 h2 h3 => ih a'' b'' (ha.trans h1) h2 (h3.trans hb)) hosc
        · refine step (Y := fun t => -(y i t).re) (hT.mono hs).neg hi1 hR hRB h
            (fun a'' b'' h1 h2 h3 => (haltR i hi him a'' b'' (ha.trans h1) h2 (h3.trans hb)).neg)
            (fun t ht => by linarith [(abs_le.1 (hnext t ht)).2])
            (fun a'' b'' h1 h2 h3 ho => ?_) ?_
          · obtain ⟨s, hs, t, ht, hst⟩ := ho
            have := ih a'' b'' (ha.trans h1) h2 (h3.trans hb) ⟨t, ht, s, hs, by linarith⟩
            exact ⟨this.2, by simpa using this.1⟩
          · obtain ⟨s, hs, t, ht, hst⟩ := hosc
            exact ⟨t, ht, s, hs, by linarith⟩
    have hm0 : (0 : ℝ) < m + 1 := by positivity
    have hZ : ContinuousOn (fun t => (τ t - β m t).re) (Icc a b) := cre (hτ.sub (hβ m le_rfl))
    have hZ0 := osc_nonneg hab hZ
    obtain ⟨p, hp, hp', hpm⟩ := exists_max hab hT
    obtain ⟨n, hn, hn', hnm⟩ := exists_min hab hT
    have hoT : osc (fun t => (τ t).re) a b = (τ p).re - (τ n).re := by rw [osc, hp', hn']
    rw [hoT]
    rcases le_or_gt ((6 * ((m + 1 : ℕ) : ℝ) - 2) * R) ((τ p).re - (τ n).re) with hbig | hsmall
    · obtain ⟨⟨t, ht, h3⟩, ⟨s, hs, h4⟩⟩ := key (m + 1) (by omega) le_rfl a b le_rfl hab le_rfl
        ⟨p, hp, n, hn, hbig⟩
      have h3 := h3 p hp
      have h4 := h4 n hn
      have hXm : X (m + 1) = fun t => (τ t - β m t).re := by ext t; simp [hX]
      rw [hXm] at h3 h4
      have h5 := sub_le_osc hab hZ ht hs
      have : ((τ p).re - (τ n).re) - 6 * (m + 1) * R ≤ osc (fun t => (τ t - β m t).re) a b / (m + 1) := by
        rw [le_div_iff₀ hm0]
        push_cast at h3 h4
        nlinarith
      linarith
    · have := div_nonneg hZ0 hm0.le
      push_cast at hsmall
      nlinarith
  · intro i hi hi'
    have hYc := cre (hy i hi hi')
    have hbc := cre (hβ i hi')
    have hXosc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        (x i s).re - (x i t).re ≤ osc (fun t => (β i t).re) a b + 2 * B + 2 * R := by
      intro s hs t ht
      rcases haltR i hi hi' a b le_rfl hab le_rfl with h | h
      · have := h s hs t ht
        have := osc_nonneg hab hbc
        linarith
      · obtain ⟨-, u, hu, h3⟩ := h s hs
        obtain ⟨⟨v, hv, h4⟩, -⟩ := h t ht
        have h5 := sub_le_osc hab hbc hv hu
        have h6 := abs_le.1 (h2r i hi hi' u hu)
        have h7 := abs_le.1 (h2r i hi hi' v hv)
        simp only at h3 h4 h5
        linarith
    refine (osc_le_iff hab (cre (hβ (i - 1) (by omega)))).2 fun s hs t ht => ?_
    have h3 := hXosc t ht s hs
    have h4 := sub_le_osc hab hT hs ht
    have h5 := abs_le.1 (h1r i hi hi' s hs)
    have h6 := abs_le.1 (h1r i hi hi' t ht)
    linarith

/-! ### A loop that winds around `0` separates `0` from infinity -/

/-- `γ - w` has a continuous logarithm along `[0,1]` that returns to its initial value. -/
def NoWind (γ : ℝ → ℂ) (w : ℂ) : Prop :=
  ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, exp (ℓ t) = γ t - w) ∧ ℓ 1 = ℓ 0

lemma NoWind.move {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (h01 : γ 1 = γ 0) {w w' : ℂ}
    (h : NoWind γ w) (hw : ∀ t ∈ Icc (0:ℝ) 1, ‖w' - w‖ < ‖γ t - w‖) : NoWind γ w' := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  have hne : ∀ t ∈ Icc (0:ℝ) 1, γ t - w ≠ 0 := fun t ht =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (hw t ht))
  have hsl : ∀ t ∈ Icc (0:ℝ) 1, 1 - (w' - w) / (γ t - w) ∈ slitPlane := fun t ht => by
    refine Or.inl ?_
    have h4 : ‖(w' - w) / (γ t - w)‖ < 1 := by
      rw [norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt (hw t ht))).2 (hw t ht)
    have := (abs_le.1 (abs_re_le_norm ((w' - w) / (γ t - w)))).2
    simp only [sub_re, one_re]; linarith
  refine ⟨fun t => ℓ t + log (1 - (w' - w) / (γ t - w)), ?_, fun t ht => ?_, ?_⟩
  · refine h1.add (ContinuousOn.clog ?_ hsl)
    have h5 : ContinuousOn (fun t => γ t - w) (Icc 0 1) := hγ.sub continuousOn_const
    have h6 : ContinuousOn (fun t => (w' - w) / (γ t - w)) (Icc 0 1) := ContinuousOn.div₀ continuousOn_const h5 hne
    exact continuousOn_const.sub h6
  · rw [exp_add, h2 t ht, exp_log (slitPlane_ne_zero (hsl t ht)), mul_sub, mul_one, mul_div_cancel₀ _ (hne t ht)]
    ring
  · simp only [h3, h01]

/-- If the continuous path `p` runs from `p 0` to `p 0 + m`, `m ≠ 0` an integer, then the component of `0` in
the complement of the loop `exp(-2πi p)` is bounded. -/
lemma bounded_component {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1)) {m : ℤ} (hm : m ≠ 0)
    (h01 : p 1 = p 0 + m) :
    Bornology.IsBounded
      (connectedComponentIn ((fun t => exp (-2 * π * I * p t)) '' Icc (0:ℝ) 1)ᶜ 0) := by
  set γ : ℝ → ℂ := fun t => exp (-2 * π * I * p t) with hγdef
  have hγ : ContinuousOn γ (Icc 0 1) := (continuousOn_const.mul hp).cexp
  have hγ01 : γ 1 = γ 0 := by
    simp only [hγdef, h01]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-m, by push_cast; ring⟩
  set K := γ '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ
  have h0K : (0:ℂ) ∈ Kᶜ := by rintro ⟨t, -, ht⟩; exact exp_ne_zero _ ht
  -- `0` winds
  have hw0 : ¬ NoWind γ 0 := by
    rintro ⟨ℓ, h1, h2, h3⟩
    have hint : ∀ t ∈ Icc (0:ℝ) 1, ∃ n : ℤ, (ℓ t + 2 * π * I * p t) / (2 * π * I) = n := fun t ht => by
      have := h2 t ht
      rw [sub_zero] at this
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
      refine ⟨n, ?_⟩
      rw [hn, div_eq_iff two_pi_I_ne_zero]; ring
    have hcont : ContinuousOn (fun t => (ℓ t + 2 * π * I * p t) / (2 * π * I)) (Icc 0 1) :=
      (h1.add (continuousOn_const.mul hp)).div_const _
    have hconst : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, (ℓ t + 2 * π * I * p t) / (2 * π * I) =
        (ℓ s + 2 * π * I * p s) / (2 * π * I) := by
      have hpc : IsPreconnected (Icc (0:ℝ) 1) := isPreconnected_Icc
      choose! n hn using hint
      have hn' : ContinuousOn n (Icc (0:ℝ) 1) := by
        have : ContinuousOn (fun t => ((n t : ℤ) : ℂ)) (Icc 0 1) := hcont.congr fun t ht => (hn t ht).symm
        exact (Complex.isClosedEmbedding_intCast.isInducing.continuousOn_iff).2 this
      intro t ht s hs
      rw [hn t ht, hn s hs, hpc.constant hn' ht hs]
    have := hconst 1 (by simp) 0 (by simp)
    rw [div_left_inj₀ two_pi_I_ne_zero, h3, h01] at this
    have h4 : (2 * π * I : ℂ) * m = 0 := by linear_combination this
    rcases mul_eq_zero.1 h4 with h | h
    · exact two_pi_I_ne_zero h
    · exact hm (by exact_mod_cast h)
  -- local constancy
  have hloc : ∀ w ∈ Kᶜ, ∃ ε > 0, ball w ε ⊆ Kᶜ ∧ ∀ w' ∈ ball w ε, (NoWind γ w ↔ NoWind γ w') := by
    intro w hw
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw
    have hfar : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ ‖γ t - w‖ := fun t ht => by
      by_contra h
      push Not at h
      exact hball (mem_ball_iff_norm.2 h) (mem_image_of_mem γ ht)
    refine ⟨δ / 3, by positivity, (ball_subset_ball (by linarith)).trans hball, fun w' hw' => ?_⟩
    rw [mem_ball_iff_norm] at hw'
    refine ⟨fun h => h.move hγ hγ01 fun t ht => by linarith [hfar t ht], fun h => h.move hγ hγ01 fun t ht => ?_⟩
    have h1 := hfar t ht
    have h2 : ‖γ t - w‖ ≤ ‖γ t - w'‖ + ‖w' - w‖ := by
      have := norm_add_le (γ t - w') (w' - w); rwa [sub_add_sub_cancel] at this
    rw [norm_sub_rev]; linarith
  by_contra hub
  set C := connectedComponentIn Kᶜ 0
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCK : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hopen : ∀ P : Prop, IsOpen {w | w ∈ Kᶜ ∧ (NoWind γ w ↔ P)} := fun P => by
    rw [Metric.isOpen_iff]
    rintro w ⟨hw, hP⟩
    obtain ⟨ε, hε, h1, h2⟩ := hloc w hw
    exact ⟨ε, hε, fun w' hw' => ⟨h1 hw', (h2 w' hw').symm.trans hP⟩⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨w, hwC, hwR⟩ : ∃ w ∈ C, max R 0 < ‖w‖ := by
    by_contra h
    push Not at h
    exact hub (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
  have hwR' : R < ‖w‖ := (le_max_left _ _).trans_lt hwR
  have hw0' : w ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hwR)
  have hNw : NoWind γ w := by
    have hsl : ∀ t ∈ Icc (0:ℝ) 1, 1 - γ t / w ∈ slitPlane := fun t ht => by
      refine Or.inl ?_
      have h4 : ‖γ t / w‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one (norm_pos_iff.2 hw0')).2 ((hR _ (mem_image_of_mem γ ht)).trans_lt hwR')
      have := (abs_le.1 (abs_re_le_norm (γ t / w))).2
      simp only [sub_re, one_re]; linarith
    refine ⟨fun t => log (-w) + log (1 - γ t / w), continuousOn_const.add
      (ContinuousOn.clog (continuousOn_const.sub (hγ.div_const _)) hsl), fun t ht => ?_, by simp only [hγ01]⟩
    rw [exp_add, exp_log (neg_ne_zero.2 hw0'), exp_log (slitPlane_ne_zero (hsl t ht))]
    field_simp; ring
  have h0C : (0:ℂ) ∈ C := mem_connectedComponentIn h0K
  obtain ⟨u, huC, ⟨hu1, hu2⟩, ⟨-, hu3⟩⟩ := hC _ _ (hopen True) (hopen False)
    (fun u hu => by by_cases h : NoWind γ u
                    · exact Or.inl ⟨hCK hu, by simp [h]⟩
                    · exact Or.inr ⟨hCK hu, by simp [h]⟩)
    ⟨w, hwC, hCK hwC, by simp [hNw]⟩ ⟨0, h0C, h0K, by simp [hw0]⟩
  exact (hu3.1 (hu2.2 trivial))

/-! ### Lemma 21.1 -/

/-- the coordinate `ξ = exp(-2πiz)` of the cylinder -/
noncomputable def cylMap (z : ℂ) : ℂ := exp (-2 * π * I * z)

/-- The image of `E` in the coordinate `ξ`, with the lower end `ξ = 0` added. -/
noncomputable def cyl (E : Set ℂ) : Set ℂ := insert 0 (cylMap '' E)

/-- Every loop in `E` around the cylinder has the whole part of the cylinder below it, up to the end `ξ = 0`, in `E`.
This is what "We show that the part of the plane below `Γ` lies in `E`" gives in the proof of Lemma 21.1; the loop
need not be simple here, so no Jordan curve is extracted. Proved from the dynamics in `Julia.below`. -/
def Below (E : Set ℂ) : Prop := ∀ (p : ℝ → ℂ) (m : ℤ), ContinuousOn p (Icc 0 1) → (∀ t ∈ Icc (0:ℝ) 1, p t ∈ E) →
  m ≠ 0 → p 1 = p 0 + m →
  connectedComponentIn ((fun t => exp (-2 * π * I * p t)) '' Icc (0:ℝ) 1)ᶜ 0 ⊆ cyl E

/-- The facts on the lifted horn map `G` (minus the identity) on its domain `E` that Lemma 21.1 uses. NEW, PROVED where used (`Chains.Root.horn`):
Section 18.4 and Proposition 18.7 of [Jas26b]. -/
structure Horn (E : Set ℂ) (G : ℂ → ℂ) (Y : ℝ) : Prop where
  /-- 18.4 -/
  isOpen : IsOpen E
  /-- 18.4: `E + 1 = E` -/
  add_one : ∀ z, z + 1 ∈ E ↔ z ∈ E
  /-- 18.4 -/
  periodic : ∀ z ∈ E, G (z + 1) = G z
  /-- 18.4 -/
  diff : DifferentiableOn ℂ G E
  /-- 18.7 -/
  one_le : 1 ≤ Y
  /-- 18.7(a) -/
  upper : ∀ z, Y < z.im → z ∉ E
  /-- 18.7(b) -/
  lower : ∀ z, z.im < -Y → z ∈ E ∧ ‖G z‖ ≤ 1
  /-- 18.7(b): `|G(z)| ≤ C/|Im z|` -/
  decay : ∃ C, ∀ z, z.im < -Y → ‖G z‖ ≤ C / |z.im|

namespace Horn
variable {E : Set ℂ} {G : ℂ → ℂ} {Y : ℝ}

lemma neg (H : Horn E G Y) : Horn E (fun z => -G z) Y where
  isOpen := H.isOpen
  add_one := H.add_one
  periodic z hz := by simp [H.periodic z hz]
  diff := H.diff.neg
  one_le := H.one_le
  upper := H.upper
  lower z hz := by simpa using H.lower z hz
  decay := by simpa using H.decay

lemma im_lt (H : Horn E G Y) {z : ℂ} (hz : z ∈ E) : z.im < Y := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 H.isOpen z hz
  have h1 : z + (ε / 2 : ℝ) * I ∈ E := hb (by
    rw [mem_ball_iff_norm]
    simp only [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith)
  have h2 := not_lt.1 fun h => H.upper _ h h1
  simp at h2
  linarith

lemma add_int (H : Horn E G Y) (n : ℤ) (z : ℂ) : z + n ∈ E ↔ z ∈ E := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← ih, ← H.add_one (z + ((n:ℤ):ℂ))]; push_cast; rw [add_assoc]
  | pred n ih => rw [← ih, ← H.add_one]; push_cast; rw [show z + (-(n:ℂ) - 1) + 1 = z + -n by ring]

/-- `G` as a function of `ξ`, with the value `0` at the end. -/
lemma exists_cusp (H : Horn E G Y) : ∃ g : ℂ → ℂ, g 0 = 0 ∧ (∀ z ∈ E, g (cylMap z) = G z) ∧
    ∀ ξ ∈ cyl E, DifferentiableAt ℂ g ξ := by
  classical
  set f : ℂ → ℂ := fun z => if -z ∈ E then G (-z) else 0 with hf
  have hper : Function.Periodic f ((1:ℝ):ℂ) := fun z => by
    have e : -z = -(z + ((1:ℝ):ℂ)) + 1 := by push_cast; ring
    have h1 : -(z + ((1:ℝ):ℂ)) ∈ E ↔ -z ∈ E := by rw [e, H.add_one]
    simp only [hf, h1]
    split_ifs with h
    · conv_rhs => rw [e]
      exact (H.periodic _ (h1.2 h)).symm
    · rfl
  have hq : ∀ z, Function.Periodic.qParam 1 (-z) = cylMap z := fun z => by
    simp [Function.Periodic.qParam, cylMap]
  have hdiff : ∀ z, -z ∈ E → DifferentiableAt ℂ f z := fun z hz => by
    have hev : f =ᶠ[𝓝 z] fun z => G (-z) := by
      have : ∀ᶠ w in 𝓝 z, -w ∈ E := continuous_neg.continuousAt.eventually (H.isOpen.mem_nhds hz)
      filter_upwards [this] with w hw
      simp [hf, hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (H.diff.differentiableAt (H.isOpen.mem_nhds hz)).comp z differentiableAt_id.neg
  have hinf : ∀ᶠ z in comap Complex.im atTop, Y < z.im := tendsto_comap.eventually (eventually_gt_atTop Y)
  have hz0 : BoundedAtFilter (comap Complex.im atTop) f ∧ ZeroAtFilter (comap Complex.im atTop) f := by
    obtain ⟨C, hC⟩ := H.decay
    have : Tendsto f (comap Complex.im atTop) (𝓝 0) := by
      have ht : Tendsto (fun z : ℂ => C / z.im) (comap Complex.im atTop) (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_comap
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [hinf] with z hz
      have h0 : 0 < z.im := by linarith [H.one_le]
      have h1 := hC (-z) (by simpa using hz)
      have h2 := (H.lower (-z) (by simpa using hz)).1
      simpa [hf, h2, abs_of_pos h0] using h1
    exact ⟨ZeroAtFilter.boundedAtFilter this, this⟩
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ f z := by
    filter_upwards [hinf] with z hz using hdiff z (H.lower _ (by simpa using hz)).1
  refine ⟨Function.Periodic.cuspFunction 1 f, Function.Periodic.cuspFunction_zero_of_zero_at_inf one_pos hz0.2,
    fun z hz => ?_, ?_⟩
  · rw [← hq, Function.Periodic.eq_cuspFunction one_ne_zero hper]
    simp [hf, hz]
  · rintro ξ (rfl | ⟨z, hz, rfl⟩)
    · exact Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hhol hz0.1
    · rw [← hq]
      exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper (hdiff _ (by simpa using hz))

/-- First assertion of Lemma 21.1 for a connected open set `V` with `Re G > 1`. -/
lemma no_translate (H : Horn E G Y)
    (bel : Below E)
    {V : Set ℂ} (hVo : IsOpen V) (hV : IsPreconnected V) (hVE : ∀ z ∈ V, z ∈ E ∧ 1 < (G z).re)
    {z : ℂ} (hz : z ∈ V) {m : ℤ} (hzm : z + m ∈ V) : m = 0 := by
  by_contra hm
  have hpc : IsPathConnected V := hVo.isConnected_iff_isPathConnected.1 ⟨⟨z, hz⟩, hV⟩
  obtain ⟨P, hP⟩ := hpc.joinedIn z hz (z + m) hzm
  have hbd := bounded_component (p := P.extend) P.continuous_extend.continuousOn hm (by simp)
  set K := (fun t => exp (-2 * π * I * P.extend t)) '' Icc (0:ℝ) 1 with hKdef
  have hPV : ∀ t ∈ Icc (0:ℝ) 1, P.extend t ∈ V := fun t ht => by
    rw [P.extend_apply ht]; exact hP _
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_const.mul P.continuous_extend.continuousOn).cexp
  have hKE : K ⊆ cyl E := by
    rintro _ ⟨t, ht, rfl⟩; exact Or.inr ⟨_, (hVE _ (hPV t ht)).1, rfl⟩
  have h0K : (0:ℂ) ∈ Kᶜ := by rintro ⟨t, -, ht⟩; exact exp_ne_zero _ ht
  set U := connectedComponentIn Kᶜ 0
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have h0U : (0:ℂ) ∈ U := mem_connectedComponentIn h0K
  have hUE : U ⊆ cyl E := bel P.extend m P.continuous_extend.continuousOn (fun t ht => (hVE _ (hPV t ht)).1) hm (by simp)
  have hfr : frontier U ⊆ K := by
    intro ξ hξ
    by_contra hξK
    have hcl : ξ ∈ closure U := frontier_subset_closure hξ
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hcl _
      ((hK.isClosed.isOpen_compl.connectedComponentIn (x := ξ)).mem_nhds (mem_connectedComponentIn hξK))
    have : ξ ∈ U := by
      rw [show U = connectedComponentIn Kᶜ ξ from
        (connectedComponentIn_eq hu').trans (connectedComponentIn_eq hu).symm]
      exact mem_connectedComponentIn hξK
    rw [hUo.frontier_eq] at hξ
    exact hξ.2 this
  obtain ⟨g, hg0, hgE, hgd⟩ := H.exists_cusp
  have hclE : closure U ⊆ cyl E := by
    rw [closure_eq_self_union_frontier]; exact union_subset hUE (hfr.trans hKE)
  have hd : DiffContOnCl ℂ (fun ξ => exp (-g ξ)) U :=
    DifferentiableOn.diffContOnCl fun ξ hξ => ((hgd ξ (hclE hξ)).neg.cexp).differentiableWithinAt
  have := norm_le_of_forall_mem_frontier_norm_le hbd hd (C := Real.exp (-1)) (fun ξ hξ => ?_)
    (subset_closure h0U)
  · simp only [hg0, neg_zero, Complex.exp_zero, norm_one] at this
    have h2 : Real.exp (-1) < 1 := by simp
    linarith
  · obtain ⟨t, ht, rfl⟩ := hfr hξ
    have h1 := hVE _ (hPV t ht)
    have h2 := hgE _ h1.1
    rw [cylMap] at h2
    simp only [h2, norm_exp, neg_re]
    exact Real.exp_le_exp.2 (by linarith [h1.2])

/-- area of an open set without integer translations inside a strip -/
lemma volume_le {V : Set ℂ} (hVo : IsOpen V)
    (hV : ∀ z ∈ V, ∀ m : ℤ, z + m ∈ V → m = 0) (hs : ∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y) :
    volume V ≤ ENNReal.ofReal (2 * Y) := by
  set A : ℤ → Set ℂ := fun k => {z | z + k ∈ V ∧ 0 ≤ z.re ∧ z.re < 1} with hA
  have hm : ∀ k, MeasurableSet (A k) := fun k =>
    (((hVo.preimage (continuous_id.add continuous_const)).measurableSet).inter
      ((measurableSet_le measurable_const measurable_re).inter
        (measurableSet_lt measurable_re measurable_const)))
  have hcov : V ⊆ ⋃ k : ℤ, (fun z : ℂ => z + -(k:ℂ)) ⁻¹' A k := fun z hz => by
    refine mem_iUnion.2 ⟨⌊z.re⌋, ?_⟩
    simp only [hA, mem_preimage, Set.mem_ofPred_eq]
    refine ⟨by simpa using hz, ?_, ?_⟩
    · simp; linarith [Int.floor_le z.re]
    · simp; linarith [Int.lt_floor_add_one z.re]
  have hdis : Pairwise (Function.onFun Disjoint A) := fun k l hkl => by
    refine disjoint_left.2 fun z hz hz' => hkl ?_
    have := hV _ hz.1 (l - k) (by push_cast; rw [show z + k + (l - k) = z + l by ring]; exact hz'.1)
    omega
  calc volume V ≤ ∑' k : ℤ, volume ((fun z : ℂ => z + -(k:ℂ)) ⁻¹' A k) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' k : ℤ, volume (A k) := by simp only [measure_preimage_add_right]
    _ = volume (⋃ k : ℤ, A k) := (measure_iUnion hdis hm).symm
    _ ≤ volume (Icc (0:ℝ) 1 ×ℂ Icc (-Y) Y) := measure_mono (by
        refine iUnion_subset fun k z hz => ?_
        have := hs _ hz.1
        simp at this
        exact ⟨⟨hz.2.1, hz.2.2.le⟩, ⟨this.1, this.2.le⟩⟩)
    _ = ENNReal.ofReal (2 * Y) := by
        have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv (Icc (0:ℝ) 1 ×ˢ Icc (-Y) Y)
        have e : Complex.measurableEquivRealProd ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc (-Y) Y) = Icc (0:ℝ) 1 ×ℂ Icc (-Y) Y := by
          ext ⟨x, y⟩; simp [mem_reProdIm]; tauto
        rw [← e, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- **Lemma 21.1.** `V` is the component of `z₀` in `{z ∈ E : Re G(z) > 1}` or in `{z ∈ E : Re G(z) < -1}`. -/
theorem lemma_21_1 (H : Horn E G Y)
    (bel : Below E) {V : Set ℂ} {z₀ : ℂ}
    (hV : V = connectedComponentIn {z ∈ E | 1 < (G z).re} z₀ ∨
      V = connectedComponentIn {z ∈ E | (G z).re < -1} z₀) :
    (∀ z ∈ V, ∀ z' ∈ V, ∀ m : ℤ, z' - z = m → z' = z) ∧ (∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y) ∧
      volume V ≤ ENNReal.ofReal (2 * Y) := by
  wlog h : V = connectedComponentIn {z ∈ E | 1 < (G z).re} z₀ generalizing G
  · have h' := hV.resolve_left h
    have e : {z ∈ E | (G z).re < -1} = {z ∈ E | 1 < (-G z).re} := by
      ext z; simp only [Set.mem_ofPred_eq, neg_re, and_congr_right_iff]; intro _; constructor <;> intro h <;> linarith
    rw [e] at h'
    exact this H.neg (Or.inl h') h'
  have hSo : IsOpen {z ∈ E | 1 < (G z).re} := by
    have := ContinuousOn.isOpen_inter_preimage (f := fun z => (G z).re)
      (continuous_re.comp_continuousOn H.diff.continuousOn) H.isOpen (isOpen_Ioi (a := (1:ℝ)))
    exact this
  have hVS : V ⊆ {z ∈ E | 1 < (G z).re} := h ▸ connectedComponentIn_subset _ _
  have hVo : IsOpen V := h ▸ hSo.connectedComponentIn
  have hVp : IsPreconnected V := h ▸ isPreconnected_connectedComponentIn
  have h1 : ∀ z ∈ V, ∀ m : ℤ, z + m ∈ V → m = 0 := fun z hz m hzm =>
    H.no_translate bel hVo hVp hVS hz hzm
  have h2 : ∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y := fun z hz => by
    refine ⟨not_lt.1 fun hlt => ?_, H.im_lt (hVS hz).1⟩
    have h3 := (H.lower z hlt).2
    have h4 := (hVS hz).2
    linarith [(abs_le.1 (abs_re_le_norm (G z))).2]
  refine ⟨fun z hz z' hz' m hm => ?_, h2, volume_le hVo h1 h2⟩
  have := h1 z hz m (by rw [← hm]; simpa using hz')
  rw [this] at hm
  simpa [sub_eq_zero] using hm

end Horn

/-! ### Lemma 21.2: the geometry -/

/-- The strip `|Im w| < π/2`, a model of the hyperbolic plane in which the real axis is a geodesic with
arclength `|dw|`. -/
def hstrip : Set ℂ := {w | |w.im| < π / 2}

lemma isOpen_hstrip : IsOpen hstrip := isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma ball_subset_hstrip {u : ℝ} {r : ℝ} (hr : r ≤ 1) : ball (u : ℂ) r ⊆ hstrip := fun w hw => by
  rw [mem_ball_iff_norm] at hw
  have := abs_im_le_norm (w - u)
  simp at this
  have h2 := Real.pi_gt_three
  show |w.im| < π / 2
  linarith

/-- `z` and `w` have distance exactly `L` in the hyperbolic metric (curvature `-1`) of the simply connected domain
`D`: some conformal map `k` of the strip onto `D` takes `0` to `z` and `L` to `w`. -/
structure HypSeg (D : Set ℂ) (k : ℂ → ℂ) (L : ℝ) (z w : ℂ) : Prop where
  diff : DifferentiableOn ℂ k hstrip
  inj : InjOn k hstrip
  image : k '' hstrip = D
  left : k 0 = z
  right : k L = w
  nonneg : 0 ≤ L

/-- A map of the strip into `Im < Y` moves little near a point of the real axis with `Im k ≥ -Y`. -/
lemma small_move {k : ℂ → ℂ} {Y : ℝ} (hY : 1 ≤ Y) (hd : DifferentiableOn ℂ k hstrip)
    (hk : ∀ w ∈ hstrip, (k w).im < Y) {u : ℝ} (hu : -Y ≤ (k u).im) {w : ℂ}
    (hw : ‖w - u‖ < 1 / (8 * Y)) : ‖k w - k u‖ ≤ 1 := by
  have hr : 1 / (8 * Y) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmaps : ∀ z ∈ ball (0:ℂ) 1, (u : ℂ) + z ∈ hstrip := fun z hz =>
    ball_subset_hstrip (u := u) le_rfl (by simpa [mem_ball_iff_norm] using hz)
  have h := borelCaratheodory_zero (f := fun z => -I * (k (u + z) - k u)) (M := 2 * Y) (R := 1)
    (z := w - u) (by linarith)
    (((hd.comp (by fun_prop) hmaps).sub_const _).const_mul _)
    (fun z hz => by
      have := hk _ (hmaps z hz)
      simp only [Set.mem_ofPred_eq, mul_re, neg_re, neg_im, I_re, I_im, sub_im]
      linarith) one_pos (by rw [mem_ball_zero_iff]; linarith) (by simp)
  simp only [add_sub_cancel, norm_mul, norm_neg, norm_I, one_mul] at h
  refine h.trans ?_
  rw [div_le_one (by linarith)]
  have h1 : 8 * Y * ‖w - u‖ < 1 := by
    rwa [lt_div_iff₀ (by linarith), mul_comm] at hw
  linarith

/-- `π h² |k'(w)|²` is at most the area of the image of the disk of radius `h`. -/
lemma deriv_area {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) {w : ℂ} {h : ℝ}
    (hh : 0 < h) (hb : ball w h ⊆ hstrip) :
    ENNReal.ofReal (π * (h * ‖deriv k w‖) ^ 2) ≤ volume (k '' ball w h) := by
  have hmaps : ∀ z ∈ ball (0:ℂ) 1, w + h * z ∈ ball w h := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hh.le]
    nlinarith
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have himg : (fun z : ℂ => w + h * z) '' ball 0 1 = ball w h := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z hz) fun z hz => ?_
    refine ⟨(z - w) / h, ?_, by field_simp; ring⟩
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hh.le, div_lt_one hh]
    exact hz
  have hU : Unif (fun z => k (w + h * z)) (k '' ball w h) (k w) :=
    { diff := hd.comp (by fun_prop) fun z hz => hb (hmaps z hz)
      inj := fun a ha b hb' hab => by
        have := hi (hb (hmaps a ha)) (hb (hmaps b hb')) hab
        exact mul_left_cancel₀ hc (add_left_cancel this)
      image := by rw [← himg, image_image]
      zero := by simp }
  have h1 := hU.area
  have h2 : deriv (fun z => k (w + h * z)) 0 = h * deriv k w := by
    have hk : HasDerivAt k (deriv k w) (w + h * 0) := by
      rw [mul_zero, add_zero]
      exact (hd.differentiableAt (isOpen_hstrip.mem_nhds (hb (mem_ball_self hh)))).hasDerivAt
    have hl : HasDerivAt (fun z : ℂ => w + h * z) h 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (h:ℂ)).const_add w
    have hcomp : HasDerivAt (fun z : ℂ => k (w + h * z)) (deriv k w * h) 0 :=
      HasDerivAt.comp (h₂ := k) (h := fun z : ℂ => w + h * z) (0:ℂ) hk hl
    rw [hcomp.deriv, mul_comm]
  rwa [h2, norm_mul, norm_real, Real.norm_of_nonneg hh.le] at h1

/-- one step of length `h` along the real axis -/
lemma step_len {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) {u h : ℝ}
    (hh : 0 < h) (hb : ball (u : ℂ) (2 * h) ⊆ hstrip) (hfin : volume (k '' ball (u : ℂ) (2 * h)) ≠ ⊤) :
    ‖k ((u + h : ℝ) : ℂ) - k u‖ ≤ √((volume (k '' ball (u : ℂ) (2 * h))).toReal / π) := by
  set v := (volume (k '' ball (u : ℂ) (2 * h))).toReal
  have hsub : ∀ w ∈ closedBall (u : ℂ) h, ball w h ⊆ ball (u : ℂ) (2 * h) := fun w hw =>
    ball_subset_ball' (by rw [mem_closedBall] at hw; linarith)
  have hin : ∀ w ∈ closedBall (u : ℂ) h, w ∈ hstrip := fun w hw => hb (hsub w hw (mem_ball_self hh))
  have hder : ∀ w ∈ closedBall (u : ℂ) h, ‖deriv k w‖ ≤ √(v / π) / h := fun w hw => by
    have h1 := (deriv_area hd hi hh ((hsub w hw).trans hb)).trans
      (measure_mono (image_mono (hsub w hw)))
    rw [ENNReal.ofReal_le_iff_le_toReal hfin] at h1
    rw [le_div_iff₀ hh, mul_comm]
    refine Real.le_sqrt_of_sq_le ?_
    rwa [le_div_iff₀ Real.pi_pos, mul_comm]
  have := (convex_closedBall (u : ℂ) h).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun w hw => hd.differentiableAt (isOpen_hstrip.mem_nhds (hin w hw))) hder
    (mem_closedBall_self hh.le) (y := ((u + h : ℝ) : ℂ)) (by
      rw [mem_closedBall_iff_norm]; push_cast; rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg hh.le])
  refine this.trans (le_of_eq ?_)
  push_cast
  rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg hh.le, div_mul_cancel₀ _ hh.ne']

/-- sets of which those with indices at distance at least `4` are disjoint -/
lemma sum_measure_le_four {A : ℕ → Set ℂ} (hA : ∀ i, MeasurableSet (A i)) {W : Set ℂ} (hAW : ∀ i, A i ⊆ W)
    (hW : MeasurableSet W)
    (hd : ∀ i j, i + 4 ≤ j → Disjoint (A i) (A j)) (n : ℕ) :
    ∑ i ∈ Finset.range n, volume (A i) ≤ 4 * volume W := by
  classical
  have h1 : ∀ x, ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ENNReal)) x ≤
      W.indicator (fun _ => 4) x := by
    intro x
    set T := (Finset.range n).filter fun i => x ∈ A i with hT
    have e : ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ENNReal)) x = T.card := by
      rw [hT, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]
    rw [e]
    rcases T.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    · have hmem : ∀ i ∈ T, x ∈ A i := fun i hi => (Finset.mem_filter.1 hi).2
      have hsub : T ⊆ Finset.Ico (T.min' h0) (T.min' h0 + 4) := fun i hi => by
        rw [Finset.mem_Ico]
        refine ⟨T.min'_le i hi, not_le.1 fun h => ?_⟩
        exact disjoint_left.1 (hd _ _ h) (hmem _ (T.min'_mem h0)) (hmem i hi)
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
      rw [indicator_of_mem (hAW _ (hmem _ (T.min'_mem h0)))]
      exact_mod_cast hc
  calc ∑ i ∈ Finset.range n, volume (A i)
      = ∫⁻ x, ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ENNReal)) x := by
        rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA i)]
        exact Finset.sum_congr rfl fun i _ => by rw [lintegral_indicator_const (hA i), one_mul]
    _ ≤ ∫⁻ x, W.indicator (fun _ => 4) x := lintegral_mono h1
    _ = 4 * volume W := lintegral_indicator_const hW 4

/-- Length of a piece of the geodesic from the area of its neighborhood. -/
lemma chain_len {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) {c d r S : ℝ}
    (hcd : c ≤ d) (hr : 0 < r) (hr1 : r ≤ 1) (hS : 0 ≤ S)
    (hvol : volume (k '' (⋃ u ∈ Icc c d, ball (u : ℂ) r)) ≤ ENNReal.ofReal S) :
    ‖k d - k c‖ ≤ √((2 * (d - c) / r + 1) * (4 * S / π)) := by
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  set n := ⌈2 * (d - c) / r⌉₊ with hn
  have hpos : 0 < 2 * (d - c) / r := by have := sub_pos.2 hlt; positivity
  have hn1 : 0 < n := Nat.ceil_pos.2 hpos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hnle : (n : ℝ) ≤ 2 * (d - c) / r + 1 := (Nat.ceil_lt_add_one hpos.le).le
  set h := (d - c) / n with hh
  have hh0 : 0 < h := div_pos (sub_pos.2 hlt) hn0
  have hnh : n * h = d - c := by rw [hh]; field_simp
  have hhr : 2 * h ≤ r := by
    have h1 := Nat.le_ceil (2 * (d - c) / r)
    rw [div_le_iff₀ hr] at h1
    rw [hh, mul_div_assoc', div_le_iff₀ hn0]
    linarith
  set u : ℕ → ℝ := fun i => c + i * h with hu
  set W := ⋃ u ∈ Icc c d, ball (u : ℂ) r with hWdef
  have hWs : W ⊆ hstrip := iUnion₂_subset fun u _ => ball_subset_hstrip hr1
  have hWo : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hkopen : ∀ O ⊆ hstrip, IsOpen O → MeasurableSet (k '' O) := fun O hO hOo =>
    hOo.measurableSet.image_of_continuousOn_injOn (hd.continuousOn.mono hO) (hi.mono hO)
  -- cut off the indices beyond `n`
  set B : ℕ → Set ℂ := fun i => if i < n then ball (u i : ℂ) (2 * h) else ∅ with hB
  have hBW : ∀ i, B i ⊆ W := fun i => by
    simp only [hB]
    split_ifs with hin
    · refine Subset.trans (ball_subset_ball hhr) (subset_iUnion₂_of_subset (u i) ?_ Subset.rfl)
      have : (i : ℝ) ≤ n := by exact_mod_cast hin.le
      exact ⟨by simp only [hu]; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)], by simp only [hu]; nlinarith⟩
    · exact empty_subset _
  have hBo : ∀ i, IsOpen (B i) := fun i => by
    simp only [hB]; split_ifs; exacts [isOpen_ball, isOpen_empty]
  have hsum := sum_measure_le_four (A := fun i => k '' B i) (W := k '' W)
    (fun i => hkopen _ ((hBW i).trans hWs) (hBo i)) (fun i => image_mono (hBW i)) (hkopen _ hWs hWo)
    (fun i j hij => by
      have hdj : Disjoint (B i) (B j) := by
        simp only [hB]
        split_ifs
        · refine ball_disjoint_ball ?_
          have : (i : ℝ) + 4 ≤ j := by exact_mod_cast hij
          rw [dist_comm, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
          refine le_trans ?_ (le_abs_self _)
          simp only [hu]; nlinarith
        all_goals simp
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have := hi (((hBW j).trans hWs) hb) (((hBW i).trans hWs) ha) hab
      exact disjoint_left.1 hdj ha (this ▸ hb)) n
  have hWfin : volume (k '' W) ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hfin : ∀ i, volume (k '' B i) ≠ ⊤ := fun i =>
    ((measure_mono (image_mono (hBW i))).trans_lt (lt_top_iff_ne_top.2 hWfin)).ne
  set v : ℕ → ℝ := fun i => (volume (k '' B i)).toReal with hv
  have hsumv : ∑ i ∈ Finset.range n, v i ≤ 4 * S := by
    have h1 := hsum.trans (mul_le_mul_right hvol 4)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_sum fun i _ => hfin i, ENNReal.toReal_ofReal (by positivity)] at h2
  have hstep : ∀ i ∈ Finset.range n, ‖k (u (i + 1)) - k (u i)‖ ≤ √(v i / π) := fun i hin => by
    have hin' := Finset.mem_range.1 hin
    have e : u (i + 1) = u i + h := by simp only [hu]; push_cast; ring
    have hBi : B i = ball (u i : ℂ) (2 * h) := by simp only [hB, hin', ite_true]
    have := step_len hd hi (u := u i) hh0 (hBi ▸ (hBW i).trans hWs) (hBi ▸ hfin i)
    rw [e]
    simpa only [hv, hBi] using this
  have htel : k d - k c = ∑ i ∈ Finset.range n, (k (u (i + 1)) - k (u i)) := by
    rw [Finset.sum_range_sub (fun i => k (u i))]
    simp only [hu]
    rw [hnh]; simp
  rw [htel]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => √(v i / π))
  refine hcs.trans ?_
  have hv0 : ∀ i, 0 ≤ v i / π := fun i => div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le
  simp only [Real.sq_sqrt (hv0 _), Finset.card_range]
  rw [← Finset.sum_div]
  have : (∑ i ∈ Finset.range n, v i) / π ≤ 4 * S / π := by gcongr
  exact mul_le_mul hnle this (by rw [Finset.sum_div]; exact Finset.sum_nonneg fun i _ => hv0 i) (by positivity)

section geo
variable {E D : Set ℂ} {G k : ℂ → ℂ} {Y : ℝ}

/-- the bound for one piece of the geodesic on which `Re G` is large in the unit neighborhood -/
lemma Horn.piece (H : Horn E G Y)
    (bel : Below E)
    (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) (hkE : ∀ w ∈ hstrip, k w ∈ E) {c d : ℝ}
    (hcd : c ≤ d)
    (hG : ∀ u ∈ Icc c d, ∀ w ∈ hstrip, ‖k w - k u‖ ≤ 1 → 1 < (G (k w)).re) :
    ‖k d - k c‖ ≤ √((16 * Y * (d - c) + 1) * (8 * Y / π)) := by
  have hY := H.one_le
  have hr : 0 < 1 / (8 * Y) := by positivity
  have hr1 : 1 / (8 * Y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ hstrip := fun u => ball_subset_hstrip le_rfl (mem_ball_self one_pos)
  set W := ⋃ u ∈ Icc c d, ball (u : ℂ) (1 / (8 * Y)) with hW
  have hWs : W ⊆ hstrip := iUnion₂_subset fun u _ => ball_subset_hstrip hr1
  have hIm : ∀ u ∈ Icc c d, -Y ≤ (k u).im := fun u hu => by
    refine not_lt.1 fun hlt => ?_
    have h3 := (H.lower _ hlt).2
    have h4 := hG u hu u (hreal u) (by simp)
    linarith [(abs_le.1 (abs_re_le_norm (G (k u)))).2]
  have hWG : k '' W ⊆ {z ∈ E | 1 < (G z).re} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hw
    refine ⟨hkE _ (hWs hw), hG u hu w (hWs hw) ?_⟩
    exact small_move hY hd (fun w hw => H.im_lt (hkE w hw)) (hIm u hu) (mem_ball_iff_norm.1 hwu)
  have hWp : IsPreconnected W := by
    have e : W = Metric.thickening (1 / (8 * Y)) ((fun u : ℝ => (u : ℂ)) '' Icc c d) := by
      rw [Metric.thickening_eq_biUnion_ball, biUnion_image]
    rw [e]
    exact (Convex.thickening ((convex_Icc c d).linear_image ofRealCLM.toLinearMap) _).isPreconnected
  have hmemW : k c ∈ k '' W := mem_image_of_mem k (mem_iUnion₂.2 ⟨c, left_mem_Icc.2 hcd, mem_ball_self hr⟩)
  have hsub := (hWp.image k (hd.continuousOn.mono hWs)).subset_connectedComponentIn hmemW hWG
  have hvol := (measure_mono (μ := volume) hsub).trans (H.lemma_21_1 bel (Or.inl rfl)).2.2
  refine (chain_len hd hi hcd hr hr1 (by positivity) hvol).trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

/-- Dichotomy for the geodesic: the statement about the parts to the right of `r₊` and to the left of `r₋`. -/
lemma Horn.geodesic (H : Horn E G Y)
    (bel : Below E)
    {L : ℝ} {p p' : ℂ} (S : HypSeg D k L p p') (hDE : D ⊆ E) {y₀ M : ℝ}
    (hM : ∀ z ∈ D, ‖G z - z - y₀‖ < M + 1 / 2) :
    |p'.re - p.re| ≤ √((16 * Y * L + 1) * (8 * Y / π)) ∨
    ∀ z ∈ ({p, p'} : Set ℂ), -y₀ - (M + 4) - √((16 * Y * L + 1) * (8 * Y / π)) ≤ z.re ∧
      z.re ≤ -y₀ + (M + 4) + √((16 * Y * L + 1) * (8 * Y / π)) := by
  set ℓ := √((16 * Y * L + 1) * (8 * Y / π)) with hℓ
  have hY := H.one_le
  have hL := S.nonneg
  have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
  have hkD : ∀ w ∈ hstrip, k w ∈ D := fun w hw => S.image ▸ mem_image_of_mem k hw
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ hstrip := fun u => ball_subset_hstrip le_rfl (mem_ball_self one_pos)
  have hGre : ∀ w ∈ hstrip, |(G (k w)).re - (k w).re - y₀| < M + 1 / 2 := fun w hw => by
    have h1 := (abs_re_le_norm (G (k w) - k w - y₀)).trans_lt (hM _ (hkD w hw))
    simpa using h1
  have hre : ∀ {u : ℝ} {w : ℂ}, ‖k w - k u‖ ≤ 1 → |(k w).re - (k u).re| ≤ 1 := fun h => by
    simpa using (abs_re_le_norm _).trans h
  have hmono : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → √((16 * Y * (d - c) + 1) * (8 * Y / π)) ≤ ℓ :=
    fun c d h0 h1 h2 => by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith
  have hright : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → (∀ u ∈ Icc c d, -y₀ + (M + 4) ≤ (k u).re) →
      |(k d).re - (k c).re| ≤ ℓ := fun c d h0 h1 h2 h => by
    have h3 := (H.piece bel S.diff S.inj (fun w hw => hDE (hkD w hw)) h1 fun u hu w hw hwu => by
      have := abs_lt.1 (hGre w hw); have := abs_le.1 (hre hwu); have := h u hu
      linarith).trans (hmono c d h0 h1 h2)
    simpa using (abs_re_le_norm _).trans h3
  have hleft : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → (∀ u ∈ Icc c d, (k u).re ≤ -y₀ - (M + 4)) →
      |(k d).re - (k c).re| ≤ ℓ := fun c d h0 h1 h2 h => by
    have h3 := (H.neg.piece bel S.diff S.inj (fun w hw => hDE (hkD w hw)) h1 fun u hu w hw hwu => by
      have := abs_lt.1 (hGre w hw); have := abs_le.1 (hre hwu); have := h u hu
      simp only [neg_re]
      linarith).trans (hmono c d h0 h1 h2)
    simpa using (abs_re_le_norm _).trans h3
  have hcont : ContinuousOn (fun u : ℝ => (k u).re) (Icc 0 L) :=
    continuous_re.comp_continuousOn (S.diff.continuousOn.comp continuous_ofReal.continuousOn fun u _ => hreal u)
  have hcont' : ContinuousOn (fun u : ℝ => -(k u).re) (Icc 0 L) := hcont.neg
  have hsym : ∀ {a' b' u r : ℝ}, 0 ≤ a' → b' ≤ L → u ∈ Icc a' b' → r ∈ Icc a' b' →
      ((∀ t ∈ Icc a' b', -y₀ + (M + 4) ≤ (k t).re) ∨ (∀ t ∈ Icc a' b', (k t).re ≤ -y₀ - (M + 4))) →
      |(k u).re - (k r).re| ≤ ℓ := by
    intro a' b' u r h0 hbL hu hr h
    rcases le_total r u with hru | hru
    · have hs := Icc_subset_Icc hr.1 hu.2
      exact h.elim (fun h => hright r u (h0.trans hr.1) hru (hu.2.trans hbL) fun t ht => h t (hs ht))
        (fun h => hleft r u (h0.trans hr.1) hru (hu.2.trans hbL) fun t ht => h t (hs ht))
    · have hs := Icc_subset_Icc hu.1 hr.2
      rw [abs_sub_comm]
      exact h.elim (fun h => hright u r (h0.trans hu.1) hru (hr.2.trans hbL) fun t ht => h t (hs ht))
        (fun h => hleft u r (h0.trans hu.1) hru (hr.2.trans hbL) fun t ht => h t (hs ht))
  have h0m : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL
  have hLm : L ∈ Icc (0:ℝ) L := right_mem_Icc.2 hL
  have ep : p = k ((0:ℝ):ℂ) := by rw [ofReal_zero]; exact S.left.symm
  have ep' : p' = k (L:ℂ) := S.right.symm
  by_cases hR : ∀ u ∈ Icc 0 L, -y₀ + (M + 4) ≤ (k u).re
  · left; rw [ep, ep']; exact hright 0 L le_rfl hL le_rfl hR
  by_cases hLe : ∀ u ∈ Icc 0 L, (k u).re ≤ -y₀ - (M + 4)
  · left; rw [ep, ep']; exact hleft 0 L le_rfl hL le_rfl hLe
  right
  push Not at hR hLe
  obtain ⟨n, hn, hn'⟩ := hR
  obtain ⟨n', hnn, hnn'⟩ := hLe
  have key : ∀ u ∈ Icc 0 L, -y₀ - (M + 4) - ℓ ≤ (k u).re ∧ (k u).re ≤ -y₀ + (M + 4) + ℓ := by
    intro u hu
    constructor
    · by_contra hlt
      push Not at hlt
      obtain ⟨a', b', r, h1, -, h3, hu', hr, hTr, hTt⟩ := exists_drop hcont'
        (c := -(k u).re - (y₀ + (M + 4))) (by linarith) hu hnn (by linarith)
      have := abs_le.1 (hsym h1 h3 hu' hr (Or.inr fun t ht => by linarith [hTt t ht]))
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨a', b', r, h1, -, h3, hu', hr, hTr, hTt⟩ := exists_drop hcont
        (c := (k u).re - (-y₀ + (M + 4))) (by linarith) hu hn (by linarith)
      have := abs_le.1 (hsym h1 h3 hu' hr (Or.inl fun t ht => by linarith [hTt t ht]))
      linarith
  rintro z (rfl | rfl)
  · rw [ep]; exact key 0 h0m
  · rw [ep']; exact key L hLm

end geo

end GeneralMultibrot.SatelliteChains
