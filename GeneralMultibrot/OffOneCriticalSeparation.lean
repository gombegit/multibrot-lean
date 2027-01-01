/-
The critical-prefix separation part of degree-d Proposition 4.4,
extracted from the already verified general-degree A2 first case.
A unit-modulus limit is enough: no assumption that it equals 1.
-/
module
public import GeneralMultibrot.OffOneFirstCase

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree Uniformization)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
theorem first_case_critical_separation {T : CuspTheory} (N : CuspLemmas T) (hS : GeneralMultibrot.ElementarySchottkyConsequences.Schottky) {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ}
    [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} (hp : ∀ n, 2 ≤ p n)
    (hμnorm : Tendsto (fun n => ‖(B n).mult‖) 𝒰 (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n) K)
    (hF : FirstCase T 𝒰 B) :
    ∃ h d : ℝ,0<h ∧ 0<d ∧ ∀ᶠ n in 𝒰,
      (∀ l, 1 ≤ l → l ≤ p n → ∀ m, h * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) ∧
      ∀ l, 1 ≤ l → l ≤ p n → ∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖ := by
  obtain ⟨ρ₀, C, hρ, hρ3, hC, h25⟩ := N.l25 K hK
  obtain ⟨C₀, u, hC₀, -, -, h21⟩ := N.l21
  obtain ⟨C₁, hC₁, h22⟩ := N.l22
  obtain ⟨C₂, h24⟩ := N.l24
  have h21' : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e := fun E e h1 h2 =>
    ⟨(h21 E e h1 h2).1, (h21 E e h1 h2).2.1⟩
  have hC0 : 0 < C := by linarith
  -- a statement of the first case with the constants of Lemma 2.3
  have hFS : ∀ ε > 0, ∃ ε' C' k : ℝ, 0 < ε' ∧ ε' < 1 ∧ 1 ≤ C' ∧ 0 < k ∧ Seen T (1 - ε') C' k ∧
      ∀ᶠ n in 𝒰, FirstAt T (B n) ε ε' := fun ε hε => by
    obtain ⟨ε', h1, h2, h3⟩ := hF ε hε
    obtain ⟨C', k, h4, h5, h6⟩ := N.l23 (1 - ε') (by linarith) (by linarith)
    exact ⟨ε', C', k, h1, h2, h4, h5, h6, h3⟩
  have hK1 : (0 : ℝ) < (1 + K)⁻¹ := by positivity
  -- Step 3, for a given `h₁`
  have hstep3 : ∀ h₁ > 0, ∃ d c' : ℝ, 0 < d ∧ 0 < c' ∧ ∀ᶠ n in 𝒰, ∀ r, Frame (B n) K ρ₀ C r → ∀ l, 1 ≤ l → l ≤ p n →
      (∀ m, h₁ * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) →
      (∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖) ∧
      ∀ D, (∀ m, D ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) → c' * D ≤ ‖Pil (c n) l‖ * r ^ Deg.d := fun h₁ hh₁ => by
    have hε₂ : 0 < min (min ρ₀ (h₁ / C)) (1 + K)⁻¹ := by positivity
    have hε₃ : 0 < min (1 / 3) (1 + K)⁻¹ := by positivity
    obtain ⟨e2, e2p, e2l, hf2⟩ := hF _ hε₂
    obtain ⟨e3, e3p, e3l, hf3⟩ := hF _ hε₃
    have hm : 0 < min e2 e3 := lt_min e2p e3p
    have hm1 : min e2 e3 < 1 := (min_le_left _ _).trans_lt e2l
    obtain ⟨C', k, hC', hk, hseen⟩ := N.l23 (1 - min e2 e3) (by linarith) (by linarith)
    refine ⟨k * min (min ρ₀ (h₁ / C)) (1 + K)⁻¹,
      min k h₁ / C' / (C₀ ^ Deg.d * Real.exp (Real.log (2 * C' / min k h₁) + 2 * C₁)), by positivity, ?_, ?_⟩
    rotate_left 1
    · filter_upwards [hf2, hf3] with n g2 g3 r Fr l hl hlp hz
      obtain ⟨a1, a2⟩ := Fr.step3 N hh₁ (g2.mono (min_le_left _ _)) (g3.mono (min_le_right _ _)) hseen hC' hk hC₀ hC₁
        h21' h22 hl hlp hz
      exact ⟨fun i hi => (a1 i hi).imp fun m hm => by rw [mul_assoc]; exact hm, a2⟩
    · have : 0 < min k h₁ := lt_min hk hh₁
      positivity
  -- Step 1
  obtain ⟨ε₁, C'₁, k₁, e1, e2, hC'₁, hk₁, hseen₁, hf₁⟩ := hFS (min ρ₀ C⁻¹) (lt_min hρ (inv_pos.2 hC0))
  obtain ⟨α, hα, hα1, hαk⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ C'₁ * α ^ Deg.d < k₁ := by
    have hC'p : 0 < C'₁ := by linarith
    refine ⟨min (1 / 2) (k₁ / (2 * C'₁)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    set a := min (1 / 2) (k₁ / (2 * C'₁))
    have ha : 0 < a := by positivity
    have h1 : a ≤ 1 / 2 := min_le_left _ _
    have h2 : a ≤ k₁ / (2 * C'₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have hpow : a^Deg.d≤a := by
      exact (pow_le_pow_of_le_one ha.le (by linarith) (by have := Deg.hd;omega : 1≤Deg.d)).trans_eq (pow_one _)
    have hh := mul_le_mul_of_nonneg_left hpow hC'p.le
    nlinarith
  -- Step 4
  set c₁₂ := Real.exp (-(Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)) / C₀
  have hc₁₂ : 0 < c₁₂ := by positivity
  obtain ⟨_, c', _, hc', h3⟩ := hstep3 (c₁₂ / 2) (by positivity)
  set ε₀ := α ^ Deg.d * (c' * c₁₂) / (4 * (4:ℝ)^Deg.d)
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀' : (2 * (4:ℝ)^Deg.d) * ε₀ < α ^ Deg.d * (c' * c₁₂) := by
    have : 0 < α ^ Deg.d * (c' * c₁₂) := by positivity
    have hden : (0:ℝ)<(4:ℝ)^Deg.d := by positivity
    calc _ = α^Deg.d*(c'*c₁₂)/2 := by
           unfold ε₀
           field_simp
           ring
      _ < _ := half_lt_self this
  obtain ⟨δ, hδ, hsmall⟩ := small_of_omit hS hε₀
  obtain ⟨h, hh, hh1, hh2, hh3, hh4⟩ : ∃ h > 0, C * (C * h) < ρ₀ ∧ C * h ≤ c₁₂ / 2 ∧ C * h ≤ δ ∧ C * h < (1 + K)⁻¹ := by
    set q := min (min (ρ₀ / (2 * C)) (c₁₂ / 2)) (min δ ((1 + K)⁻¹ / 2))
    have hq : 0 < q := by positivity
    have q1 : q ≤ ρ₀ / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have q2 : q ≤ c₁₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have q3 : q ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have q4 : q ≤ (1 + K)⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨q / C, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ hC0.ne']
    refine ⟨?_, q2, q3, by linarith⟩
    rw [le_div_iff₀ (by positivity)] at q1; linarith
  obtain ⟨d, _, hd, _, h5⟩ := hstep3 h hh
  have hμ0 : ∀ᶠ n in 𝒰, (B n).mult ≠ 0 :=
    (hμnorm.eventually_ne one_ne_zero).mono fun n hn=>norm_ne_zero_iff.1 hn
  have hμ2 : ∀ᶠ n in 𝒰, ‖(B n).mult‖ ≤ 2 := hμnorm.eventually_le_const one_lt_two
  -- the critical values are separated
  have key : ∀ᶠ n in 𝒰, (∀ l, 1 ≤ l → l ≤ p n → ∀ m, h * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) ∧
      ∀ l, 1 ≤ l → l ≤ p n → ∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖ := by
    filter_upwards [hμ0, hμ2, hf₁, h3, h5] with n g0 g2 g3 g4 g5
    obtain ⟨r, hr, hr1, hr2⟩ := exists_r (B n) g0
    have Fr : Frame (B n) K ρ₀ C r := ⟨hp n, g0, hK, hL n, h25 _ _ (B n) (hp n) g0 g2 (hL n), hρ, hρ3, hC, hr, hr1, hr2⟩
    have hneg := Fr.rot_apart g2 hC₀ h21' (h24 _ _ (B n) K (hp n) g0 hK (hL n))
    have hall := Fr.step4 hc₁₂ hneg hα (fun x hx => Fr.step1 g3 hseen₁ hC'₁ hα hα1 hαk hx)
      (fun l hl hlp hz => (g4 r Fr l hl hlp hz).2) hε₀' hsmall hh hh1 hh2 hh3 hh4
    exact ⟨hall, fun l hl hlp => (g5 r Fr l hl hlp (hall l hl hlp)).1⟩
  exact ⟨h,d,hh,hd,key⟩

end GeneralMultibrot.UnboundedA2
