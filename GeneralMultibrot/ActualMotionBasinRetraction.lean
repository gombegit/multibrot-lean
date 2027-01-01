/- Actual geometric radial retraction and path correction for a
finite system of true closed Riemann charts. Adapted degree-neutral
source Kurik Centers.lean, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.ActualMotionCore106
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 3500000
variable {x y z : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}
/-- comparison of derivatives by comparison of increments -/
lemma norm_deriv_le_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {t M : ℝ} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (h : ∀ᶠ s in 𝓝 t, ‖g s - g t‖ ≤ M * ‖f s - f t‖) : ‖deriv g t‖ ≤ M * ‖deriv f t‖ := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt).norm.const_mul M
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).norm
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm]
  gcongr

lemma koebe_out {B : ℂ → ℂ} (hd : DifferentiableOn ℂ B (ball 0 1)) (hi : InjOn B (ball 0 1)) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (har : ball a r ⊆ ball 0 1) {x : ℂ} (hx : ∀ b ∈ ball a r, B b ≠ x) : r * ‖deriv B a‖ / 4 ≤ ‖x - B a‖ := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := KoebeQuarter.quarter' hr (hd.mono har) (hi.mono har) (mem_ball_iff_norm.2 h)
  exact hx b hb hb'

/-- `Short`, with a representative all of whose points lie in `A` -/
def ShortA (U A : Set ℂ) (ρ : ℂ → ℝ) {x y : ℂ} (γ : Path x y) (ℓ : ℝ) : Prop :=
  ∃ γ' : Path x y, LocallyLipschitz γ'.extend ∧ HomIn U γ γ' ∧ (∀ t, γ' t ∈ A) ∧ len ρ γ'.extend 0 1 ≤ ENNReal.ofReal ℓ

/-- a map that is Lipschitz near each point, with a constant that compares the length elements -/
lemma retract {W E A A' : Set ℂ} {R : ℂ → ℂ} {ρ ρ' : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hρ' : ∀ z, 0 ≤ ρ' z)
    (hR : ∀ z ∉ W, ∃ M : ℝ≥0, (∃ s ∈ 𝓝 z, LipschitzOnWith M R s) ∧ M * ρ' (R z) ≤ K * ρ z)
    (hE : MapsTo R Wᶜ Eᶜ) (hA : ∀ z ∈ A, z ∉ W → R z ∈ A') (hc : ContinuousOn R Wᶜ) {γ : Path x y} (hγ : ∀ t, γ t ∈ Wᶜ) {ℓ : ℝ}
    (h : ShortA Wᶜ A ρ γ ℓ) : ShortA Eᶜ A' ρ' (mapOn γ hc hγ) (K * ℓ) := by
  obtain ⟨γ', h1, h2, h3, h4⟩ := h
  have h5 : ∀ t, γ' t ∈ Wᶜ := fun t => h2.right t
  refine ⟨mapOn γ' hc h5, ?_, h2.image hc hE (fun t => rfl) (fun t => rfl), fun t => hA _ (h3 t) (h5 t), ?_⟩
  · intro t
    obtain ⟨M, ⟨s, hs, hM⟩, -⟩ := hR _ (extend_mem h5 t)
    obtain ⟨K', s', hs', hK'⟩ := h1 t
    exact ⟨M * K', s' ∩ γ'.extend ⁻¹' s, inter_mem hs' (h1.continuous.continuousAt.preimage_mem_nhds hs),
      hM.comp (hK'.mono inter_subset_left) fun x hx => hx.2⟩
  · rw [ENNReal.ofReal_mul hK]
    refine le_trans ?_ (mul_le_mul_right h4 _)
    unfold len
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Icc ?_
    filter_upwards [ae_diff h1] with t ht _
    obtain ⟨M, ⟨s, hs, hM⟩, h6⟩ := hR _ (extend_mem h5 t)
    have h7 : ‖deriv (mapOn γ' hc h5).extend t‖ ≤ M * ‖deriv γ'.extend t‖ := by
      by_cases hd : DifferentiableAt ℝ (mapOn γ' hc h5).extend t
      · refine norm_deriv_le_of ht hd ?_
        filter_upwards [h1.continuous.continuousAt.preimage_mem_nhds hs] with r hr
        have := hM.dist_le_mul _ hr _ (mem_of_mem_nhds hs)
        rwa [dist_eq_norm, dist_eq_norm] at this
      · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]; positivity
    rw [mapOn_extend, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hρ' _)]
    rcases le_or_gt 0 (ρ (γ'.extend t)) with h8 | h8
    · rw [← ENNReal.ofReal_mul h8, ← ENNReal.ofReal_mul hK]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ ρ' (R (γ'.extend t)) * (M * ‖deriv γ'.extend t‖) := mul_le_mul_of_nonneg_left h7 (hρ' _)
        _ = (M * ρ' (R (γ'.extend t))) * ‖deriv γ'.extend t‖ := by ring
        _ ≤ (K * ρ (γ'.extend t)) * ‖deriv γ'.extend t‖ := by gcongr
        _ = _ := by ring
    · have h9 : ρ' (R (γ'.extend t)) * ‖deriv (mapOn γ' hc h5).extend t‖ ≤ 0 := by
        calc _ ≤ ρ' (R (γ'.extend t)) * (M * ‖deriv γ'.extend t‖) := mul_le_mul_of_nonneg_left h7 (hρ' _)
          _ = (M * ρ' (R (γ'.extend t))) * ‖deriv γ'.extend t‖ := by ring
          _ ≤ (K * ρ (γ'.extend t)) * ‖deriv γ'.extend t‖ := by gcongr
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hK h8.le) (norm_nonneg _)
      rw [ENNReal.ofReal_of_nonpos h9]; exact zero_le

/-- a map given in a chart -/
lemma chart_lip {Ψ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hd : DifferentiableOn ℂ Ψ Ω) (hi : InjOn Ψ Ω) {cl : ℂ → ℂ} {b : ℂ} (hb : b ∈ Ω)
    (hcb : cl b ∈ Ω) {N : ℝ≥0} (hcl : ∃ s ∈ 𝓝 b, LipschitzOnWith N cl s) {R : ℂ → ℂ} (hR : ∀ᶠ b' in 𝓝 b, R (Ψ b') = Ψ (cl b')) :
    ∃ s ∈ 𝓝 (Ψ b), LipschitzOnWith (2 * ‖deriv Ψ (cl b)‖₊ * (N * (2 * ‖deriv Ψ b‖₊⁻¹))) R s := by
  have h1 := ProperExterior.deriv_ne_zero_of_injOn hΩ hd hi hb
  have h2 := ProperExterior.deriv_ne_zero_of_injOn hΩ hd hi hcb
  have hs := (hd.analyticAt (hΩ.mem_nhds hb)).hasStrictDerivAt
  have hs' := (hd.analyticAt (hΩ.mem_nhds hcb)).hasStrictDerivAt
  set g := hs.localInverse Ψ _ b h1
  have hg0 : g (Ψ b) = b := (hs.hasStrictFDerivAt_equiv h1).localInverse_apply_image
  have hg : HasStrictDerivAt g (deriv Ψ b)⁻¹ (Ψ b) := hs.to_localInverse h1
  have hgr : ∀ᶠ z in 𝓝 (Ψ b), Ψ (g z) = z := (hs.hasStrictFDerivAt_equiv h1).eventually_right_inverse
  have hgt : Tendsto g (𝓝 (Ψ b)) (𝓝 b) := by have := hg.hasDerivAt.continuousAt.tendsto; rwa [hg0] at this
  have hp : 0 < ‖deriv Ψ b‖₊ := nnNorm_pos.2 h1
  have hp' : 0 < ‖deriv Ψ (cl b)‖₊ := nnNorm_pos.2 h2
  obtain ⟨s1, hs1, hL1⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt (2 * ‖deriv Ψ b‖₊⁻¹) (by
    have : ‖ContinuousLinearMap.toSpanSingleton ℂ (deriv Ψ b)⁻¹‖₊ = ‖deriv Ψ b‖₊⁻¹ := by
      rw [ContinuousLinearMap.nnNorm_toSpanSingleton, nnNorm_inv]
    rw [this]
    have h3 : 0 < ‖deriv Ψ b‖₊⁻¹ := inv_pos.2 hp
    rw [two_mul]; exact lt_add_of_pos_left _ h3)
  obtain ⟨s2, hs2, hL2⟩ := hs'.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt (2 * ‖deriv Ψ (cl b)‖₊) (by
    rw [ContinuousLinearMap.nnNorm_toSpanSingleton, two_mul]; exact lt_add_of_pos_left _ hp')
  obtain ⟨s3, hs3, hL3⟩ := hcl
  have hclc : ContinuousAt cl b := (hL3.continuousOn).continuousAt hs3
  refine ⟨s1 ∩ g ⁻¹' (s3 ∩ cl ⁻¹' s2) ∩ {z | Ψ (g z) = z} ∩ g ⁻¹' {b' | R (Ψ b') = Ψ (cl b')},
    inter_mem (inter_mem (inter_mem hs1 (hgt (inter_mem hs3 (hclc.preimage_mem_nhds hs2)))) hgr) (hgt hR), ?_⟩
  have h3 : LipschitzOnWith (2 * ‖deriv Ψ (cl b)‖₊ * (N * (2 * ‖deriv Ψ b‖₊⁻¹))) (Ψ ∘ (cl ∘ g))
      (s1 ∩ g ⁻¹' (s3 ∩ cl ⁻¹' s2) ∩ {z | Ψ (g z) = z} ∩ g ⁻¹' {b' | R (Ψ b') = Ψ (cl b')}) :=
    hL2.comp (hL3.comp (hL1.mono fun z hz => hz.1.1.1) fun z hz => hz.1.1.2.1) fun z hz => hz.1.1.2.2
  have h5 : ∀ z ∈ s1 ∩ g ⁻¹' (s3 ∩ cl ⁻¹' s2) ∩ {z | Ψ (g z) = z} ∩ g ⁻¹' {b' | R (Ψ b') = Ψ (cl b')}, R z = (Ψ ∘ (cl ∘ g)) z :=
    fun z hz => by
      have h4 : R (Ψ (g z)) = Ψ (cl (g z)) := hz.2
      rw [show Ψ (g z) = z from hz.1.2] at h4
      exact h4
  intro z hz z' hz'
  rw [h5 z hz, h5 z' hz']
  exact h3 hz hz'

open Classical in
/-- radial retraction to the outside of the disk of radius `ρ` -/
noncomputable def cout (ρ : ℝ) (b : ℂ) : ℂ := if ‖b‖ < ρ then rad' ρ b else b

lemma cout_lip {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {b : ℂ} (hb : b ≠ 0) (hb1 : ‖b‖ ≤ 1) :
    ∃ s ∈ 𝓝 b, LipschitzOnWith (4 / ‖b‖₊) (cout ρ) s := by
  have hp := norm_pos_iff.2 hb
  have key : ∀ b1 b2 : ℂ, ‖b‖ / 2 < ‖b1‖ → ‖b‖ / 2 < ‖b2‖ → ‖b1‖ ≤ ‖b2‖ → ‖cout ρ b1 - cout ρ b2‖ ≤ 4 / ‖b‖ * ‖b1 - b2‖ := by
    intro b1 b2 h2 h3 h4
    have h5 : b1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h6 : b2 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h7 : (4:ℝ) ≤ 4 / ‖b‖ := by rw [le_div_iff₀ hp]; linarith
    have hn := norm_nonneg (b1 - b2)
    unfold cout
    split_ifs with h8 h9 h9
    · refine (rad'_sub h0 h5 h6).trans ?_
      have : 2 * ρ / ‖b1‖ ≤ 4 / ‖b‖ := by
        rw [div_le_div_iff₀ (norm_pos_iff.2 h5) hp]; nlinarith
      gcongr
    · have h10 : ‖rad' ρ b1 - b1‖ = ρ - ‖b1‖ := by
        have h11 : rad' ρ b1 - b1 = (((ρ - ‖b1‖) / ‖b1‖ : ℝ) : ℂ) * b1 := by
          have : (‖b1‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h5).ne'
          rw [rad']; push_cast; field_simp
        have := norm_pos_iff.2 h5
        rw [h11, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
          div_mul_cancel₀ _ this.ne']
      have h12 := norm_add_le (rad' ρ b1 - b1) (b1 - b2)
      rw [sub_add_sub_cancel, h10] at h12
      have h13 := norm_sub_norm_le b2 b1
      rw [norm_sub_rev] at h13
      nlinarith
    · linarith
    · nlinarith
  refine ⟨{b' | ‖b‖ / 2 < ‖b'‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp only [mem_ofPred_eq]; linarith),
    LipschitzOnWith.of_dist_le_mul fun b1 h2 b2 h3 => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; push_cast
  rcases le_total ‖b1‖ ‖b2‖ with h | h
  · exact key b1 b2 h2 h3 h
  · rw [norm_sub_rev, norm_sub_rev b1]; exact key b2 b1 h3 h2 h

/-- The closed immediate basins of a cycle, `D_i = B_i(𝔻)`, `i < m`, with coordinates that extend continuously to the circle. -/
structure Sys (m : ℕ) (B : ℕ → ℂ → ℂ) : Prop where
  pos : 0 < m
  diff : ∀ i < m, DifferentiableOn ℂ (B i) (ball 0 1)
  cont : ∀ i < m, ContinuousOn (B i) (closedBall 0 1)
  inj : ∀ i < m, InjOn (B i) (ball 0 1)
  disj : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (B i '' ball 0 1) (B j '' ball 0 1)

namespace Sys
variable {m : ℕ} {B : ℕ → ℂ → ℂ} (S : Sys m B)
include S

lemma eq_of_eq {i j : ℕ} (hi : i < m) (hj : j < m) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : B i a = B j b) : i = j ∧ a = b := by
  have ha' : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hb' : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, S.inj i hi ha' hb' h⟩
  · exact absurd ⟨_, hb', h.symm⟩ (disjoint_left.1 (S.disj i hi j hj hij) (mem_image_of_mem _ ha'))

omit S in
open Classical in
/-- the radial retraction of the basins without their marked points to internal moduli at least `ρ` -/
noncomputable def R (m : ℕ) (B : ℕ → ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  if h : ∃ p : ℕ × ℂ, p.1 < m ∧ ‖p.2‖ < ρ ∧ B p.1 p.2 = z then B h.choose.1 (rad' ρ h.choose.2) else z

lemma R_chart {ρ : ℝ} (hρ : ρ ≤ 1) {i : ℕ} (hi : i < m) {b : ℂ} (hb : ‖b‖ < 1) : R m B ρ (B i b) = B i (cout ρ b) := by
  unfold R cout
  split_ifs with h h' h'
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    obtain ⟨h4, h5⟩ := S.eq_of_eq h1 hi (h2.trans_le hρ) hb h3
    rw [h4, h5]
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    obtain ⟨h4, h5⟩ := S.eq_of_eq h1 hi (h2.trans_le hρ) hb h3
    exact absurd (h5 ▸ h2) h'
  · exact absurd ⟨(i, b), hi, h', rfl⟩ h
  · rfl

omit S in
lemma R_out {ρ : ℝ} {z : ℂ} (h : ∀ i < m, ∀ b : ℂ, ‖b‖ < ρ → B i b ≠ z) : R m B ρ z = z := by
  unfold R
  rw [dite_eq_right]
  rintro ⟨p, h1, h2, h3⟩
  exact h _ h1 _ h2 h3

omit S in
/-- the marked points of the cycle -/
def marks (m : ℕ) (B : ℕ → ℂ → ℂ) : Set ℂ := {z | ∃ i < m, z = B i 0}

/-- outside the disks `{|b_i| < ρ}` the distance to the cycle is bounded by the distance to the marks `E` -/
lemma far {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) {E : Set ℂ} (hEn : E.Nonempty)
    (hE : ∀ e ∈ E, ∃ i < m, ∃ b : ℂ, ‖b‖ ≤ 1 - 2 * η ∧ B i b = e) {z : ℂ} (hz : ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ z)
    (hzE : z ∉ E) (hEf : E.Finite) : ed E z ≤ 5 / η ^ 4 * ed (marks m B) z := by
  have h2 : infDist z (marks m B) ≤ 5 / η ^ 4 * infDist z E := by
    rw [← div_le_iff₀' (by positivity), le_infDist hEn]
    rintro e he
    obtain ⟨i, hi, b, hb, rfl⟩ := hE e he
    rw [div_le_iff₀' (by positivity)]
    have hb1 : ‖b‖ < 1 := by linarith
    have hr0 : 0 < ‖deriv (B i) 0‖ := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi) (S.inj i hi)
      (mem_ball_self one_pos))
    have h3 := koebe_out (S.diff i hi) (S.inj i hi) (a := b) (r := η) (x := z) h0 (ball_subset_ball' (by rw [dist_zero_right]; linarith))
      fun b' hb' => hz i hi b' (by
        have := norm_add_le (b' - b) b
        rw [sub_add_cancel] at this
        rw [mem_ball_iff_norm] at hb'; linarith)
    have h4 := UnboundedKoebeGrowth.growth (S.diff i hi) (S.inj i hi) hb1
    have h5 := (UnboundedKoebeGrowth.distortion (S.diff i hi) (S.inj i hi) hb1).2
    have hn := norm_nonneg b
    set r := ‖deriv (B i) 0‖
    set d := ‖deriv (B i) b‖
    have h6 : r * η / 4 ≤ d := by
      refine le_trans ?_ h5
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h7 : (1 + ‖b‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
      calc r * η * (1 + ‖b‖) ^ 3 ≤ r * η * 2 ^ 3 := by gcongr
        _ = r * (2 * η) * 4 := by ring
        _ ≤ r * (1 - ‖b‖) * 4 := by gcongr; linarith
    have h7 : ‖B i b - B i 0‖ ≤ r / (4 * η ^ 2) := by
      refine h4.trans ?_
      have h8 : (2 * η) ^ 2 ≤ (1 - ‖b‖) ^ 2 := by gcongr; linarith
      calc r * ‖b‖ / (1 - ‖b‖) ^ 2 ≤ r * 1 / (2 * η) ^ 2 := by gcongr
        _ = _ := by ring
    have h8 : r / (4 * η ^ 2) ≤ 4 / η ^ 4 * ‖z - B i b‖ := by
      have h9 : η * (r * η / 4) / 4 ≤ ‖z - B i b‖ := le_trans (by gcongr) h3
      calc r / (4 * η ^ 2) = 4 / η ^ 4 * (η * (r * η / 4) / 4) := by field_simp
        _ ≤ _ := by gcongr
    have h9 : infDist z (marks m B) ≤ ‖z - B i 0‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨i, hi, rfl⟩
    have h10 := norm_add_le (z - B i b) (B i b - B i 0)
    rw [sub_add_sub_cancel] at h10
    rw [dist_eq_norm]
    have h11 : (1:ℝ) ≤ 1 / η ^ 4 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ h0.le (by linarith)
    calc _ ≤ ‖z - B i b‖ + 4 / η ^ 4 * ‖z - B i b‖ := by linarith
      _ ≤ 1 / η ^ 4 * ‖z - B i b‖ + 4 / η ^ 4 * ‖z - B i b‖ := by nlinarith [norm_nonneg (z - B i b)]
      _ = _ := by ring
  have h3 : 0 < infDist z E := (hEf.isClosed.notMem_iff_infDist_pos hEn).1 hzE
  unfold ed
  rcases (infDist_nonneg (x := z) (s := marks m B)).eq_or_lt with h4 | h4
  · -- the point lies on the cycle: excluded, as `z` is outside the disks
    exfalso
    have hW : (marks m B).Finite := by
      refine ((Finset.range m).finite_toSet.image fun i => B i 0).subset ?_
      rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by simpa using hi, rfl⟩
    have hWn : (marks m B).Nonempty := ⟨_, 0, S.pos, rfl⟩
    obtain ⟨i, hi, h5⟩ := (hW.isClosed.mem_iff_infDist_zero hWn).2 h4.symm
    exact hz i hi 0 (by rw [norm_zero]; linarith) h5.symm
  · rw [inv_le_comm₀ h3 (by positivity), mul_inv, inv_inv, ← div_eq_inv_mul, div_le_iff₀' (by positivity)]
    exact h2

/-- **The retraction at `s = -s₀`** (and at the center of `H`), Section 10.5. The marks `E` have internal moduli at most `1 - 2η`; the
retraction to moduli at least `1 - η` increases the lengths at most by the factor `512/η⁴`. -/
lemma R_local {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) {E : Set ℂ} (hEn : E.Nonempty)
    (hE : ∀ e ∈ E, ∃ i < m, ∃ b : ℂ, ‖b‖ ≤ 1 - 2 * η ∧ B i b = e) (hEf : E.Finite) {z : ℂ} (hz : z ∉ marks m B) :
    (∃ M : ℝ≥0, (∃ s ∈ 𝓝 z, LipschitzOnWith M (R m B (1 - η)) s) ∧
      M * ed E (R m B (1 - η) z) ≤ 512 / η ^ 4 * ed (marks m B) z) ∧
    ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ R m B (1 - η) z := by
  have hρ : 1 - η ≤ 1 := by linarith
  have hEout : ∀ z, (∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ z) → z ∉ E := fun z hz he => by
    obtain ⟨i, hi, b, hb, h2⟩ := hE z he
    exact hz i hi b (by linarith) h2
  have hedW := ed_nonneg (marks m B) z
  have h45 : 5 / η ^ 4 ≤ 160 / η ^ 4 := by gcongr; norm_num
  by_cases hzi : ∃ i < m, ∃ b : ℂ, ‖b‖ < 1 ∧ B i b = z
  · obtain ⟨i, hi, b, hb, rfl⟩ := hzi
    have hb0 : b ≠ 0 := by rintro rfl; exact hz ⟨i, hi, rfl⟩
    have hbp := norm_pos_iff.2 hb0
    have hbB : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb
    have hc1 : ‖cout (1 - η) b‖ < 1 := by
      unfold cout; split_ifs
      · rw [norm_rad' (by linarith) hb0]; linarith
      · exact hb
    have hcρ : 1 - η ≤ ‖cout (1 - η) b‖ := by
      unfold cout; split_ifs with h
      · rw [norm_rad' (by linarith) hb0]
      · exact not_lt.1 h
    have hcB : cout (1 - η) b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hc1
    have hRz : R m B (1 - η) (B i b) = B i (cout (1 - η) b) := S.R_chart hρ hi hb
    have hout : ∀ j < m, ∀ b' : ℂ, ‖b'‖ < 1 - η → B j b' ≠ R m B (1 - η) (B i b) := by
      intro j hj b' hb' h2
      rw [hRz] at h2
      have := (S.eq_of_eq hj hi (hb'.trans_le hρ) hc1 h2).2
      rw [← this] at hcρ; linarith
    refine ⟨?_, hout⟩
    have hL := chart_lip isOpen_ball (S.diff i hi) (S.inj i hi) hbB hcB (cout_lip (by linarith) hρ hb0 hb.le) (R := R m B (1 - η)) (by
      filter_upwards [isOpen_ball.mem_nhds hbB] with b' hb'
      exact S.R_chart hρ hi (mem_ball_zero_iff.1 hb'))
    refine ⟨_, hL, ?_⟩
    have hd := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi) (S.inj i hi) hbB)
    have hdc := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi) (S.inj i hi) hcB)
    push_cast
    rcases lt_or_ge ‖b‖ (1 - η) with h2 | h2
    · -- inside
      have hcn : ‖cout (1 - η) b‖ = 1 - η := by unfold cout; rw [ite_eq_left h2, norm_rad' (by linarith) hb0]
      set c := cout (1 - η) b
      have h3 : ed E (B i c) ≤ 4 / (η * ‖deriv (B i) c‖) := by
        rw [ed, inv_le_comm₀ ((hEf.isClosed.notMem_iff_infDist_pos hEn).1 (hRz ▸ hEout _ hout)) (by positivity), inv_div, le_infDist hEn]
        intro e he
        obtain ⟨j, hj, a, ha, h4⟩ := hE e he
        rw [dist_comm, dist_eq_norm]
        refine koebe_out (S.diff i hi) (S.inj i hi) h0 (ball_subset_ball' (by rw [dist_zero_right, hcn]; linarith)) fun b' hb' h5 => ?_
        have hb1 : ‖b' - c‖ < η := mem_ball_iff_norm.1 hb'
        have hb2 : ‖b'‖ < 1 := by
          have := norm_add_le (b' - c) c
          rw [sub_add_cancel, hcn] at this; linarith
        have h6 := (S.eq_of_eq hi hj hb2 (by linarith) (h5.trans h4.symm)).2
        have := norm_sub_norm_le c b'
        rw [norm_sub_rev, h6, hcn] at this
        rw [h6] at hb1; linarith
      have h4 := UnboundedKoebeGrowth.growth (S.diff i hi) (S.inj i hi) hb
      have h5 := (UnboundedKoebeGrowth.distortion (S.diff i hi) (S.inj i hi) hb).2
      set r := ‖deriv (B i) 0‖
      have hr0 : 0 < r := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (S.diff i hi) (S.inj i hi) (mem_ball_self one_pos))
      have h6 : r * η / 8 ≤ ‖deriv (B i) b‖ := by
        refine le_trans ?_ h5
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h7 : (1 + ‖b‖) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
        calc r * η * (1 + ‖b‖) ^ 3 ≤ r * η * 2 ^ 3 := by gcongr
          _ = r * η * 8 := by ring
          _ ≤ r * (1 - ‖b‖) * 8 := by gcongr; linarith
      have h7 : infDist (B i b) (marks m B) ≤ r * ‖b‖ / η ^ 2 := by
        refine (infDist_le_dist_of_mem (show B i 0 ∈ marks m B from ⟨i, hi, rfl⟩)).trans ?_
        rw [dist_eq_norm]
        refine h4.trans ?_
        have h8 : η ^ 2 ≤ (1 - ‖b‖) ^ 2 := by gcongr; linarith
        gcongr
      have h8 : 0 < infDist (B i b) (marks m B) := by
        have hW : (marks m B).Finite := by
          refine ((Finset.range m).finite_toSet.image fun i => B i 0).subset ?_
          rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by simpa using hi, rfl⟩
        exact (hW.isClosed.notMem_iff_infDist_pos ⟨_, 0, S.pos, rfl⟩).1 hz
      have h9 : η ^ 2 / (r * ‖b‖) ≤ ed (marks m B) (B i b) := by
        rw [ed, le_inv_comm₀ (by positivity) h8, inv_div]; exact h7
      rw [hRz]
      calc 2 * ‖deriv (B i) c‖ * (4 / ‖b‖ * (2 * ‖deriv (B i) b‖⁻¹)) * ed E (B i c)
          ≤ 2 * ‖deriv (B i) c‖ * (4 / ‖b‖ * (2 * (r * η / 8)⁻¹)) * (4 / (η * ‖deriv (B i) c‖)) := by
            have := ed_nonneg E (B i c); gcongr
        _ = 512 / η ^ 4 * (η ^ 2 / (r * ‖b‖)) := by field_simp; ring
        _ ≤ _ := by gcongr
    · -- in the collar
      have hcn : cout (1 - η) b = b := by unfold cout; rw [ite_eq_right (not_lt.2 h2)]
      rw [hRz, hcn]
      have h3 := S.far h0 h1 hEn hE (z := B i b) (fun j hj b' hb' h => by
        have := (S.eq_of_eq hj hi (by linarith) hb h).2
        rw [this] at hb'; linarith) (hEout _ (by rw [hRz, hcn] at hout; exact hout)) hEf
      have h4 : 4 / ‖b‖ ≤ 8 := by rw [div_le_iff₀ hbp]; linarith
      calc 2 * ‖deriv (B i) b‖ * (4 / ‖b‖ * (2 * ‖deriv (B i) b‖⁻¹)) * ed E (B i b)
          = 4 * (4 / ‖b‖) * ed E (B i b) := by field_simp; ring
        _ ≤ 4 * 8 * (5 / η ^ 4 * ed (marks m B) (B i b)) := by gcongr; exact ed_nonneg _ _
        _ = 160 / η ^ 4 * ed (marks m B) (B i b) := by ring
        _ ≤ _ := by gcongr; norm_num
  · push Not at hzi
    have hout : ∀ i < m, ∀ b : ℂ, ‖b‖ < 1 - η → B i b ≠ z := fun i hi b hb => hzi i hi b (by linarith)
    rw [R_out hout]
    have hcl : IsClosed (⋃ i ∈ Finset.range m, B i '' closedBall 0 (1 - η)) :=
      isClosed_biUnion_finset fun i hi => ((isCompact_closedBall _ _).image_of_continuousOn
        ((S.cont i (Finset.mem_range.1 hi)).mono (closedBall_subset_closedBall hρ))).isClosed
    refine ⟨⟨1, ⟨_, hcl.isOpen_compl.mem_nhds ?_, ?_⟩, ?_⟩, hout⟩
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      rintro i hi ⟨b, hb, h2⟩
      exact hzi i (Finset.mem_range.1 hi) b (by rw [mem_closedBall_zero_iff] at hb; linarith) h2
    · have h2 : ∀ w ∈ (⋃ i ∈ Finset.range m, B i '' closedBall 0 (1 - η))ᶜ, R m B (1 - η) w = w := fun w hw => by
        refine R_out fun i hi b hb h3 => hw ?_
        simp only [mem_iUnion]
        exact ⟨i, Finset.mem_range.2 hi, b, mem_closedBall_zero_iff.2 hb.le, h3⟩
      intro w hw w' hw'
      rw [h2 w hw, h2 w' hw', ENNReal.coe_one, one_mul]
    · have h2 := S.far h0 h1 hEn hE hout (hEout z hout) hEf
      rw [NNReal.coe_one, one_mul]
      refine h2.trans ?_
      gcongr; norm_num


end Sys
theorem swap {Ψ : ℂ → ℂ} (hΨ : JordanChart Ψ) {E : Set ℂ} (hE : E.Nonempty) {P : Set ℂ} (hp : ∀ b ∈ closedBall (0 : ℂ) 1, b ∉ P → Ψ b ∉ E)
    {a₁ a₂ u : ℂ} (κ₁ : Path a₁ u) (κ₂ : Path a₂ u) {η Λ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hΛ : 0 ≤ Λ)
    (h1 : ∀ t, κ₁ t ∈ closedBall (0 : ℂ) 1) (h2 : ∀ t, κ₂ t ∈ closedBall (0 : ℂ) 1) (hP1 : ∀ t, ∀ p ∈ P, η ≤ ‖κ₁ t - p‖)
    (hP2 : ∀ t, ∀ p ∈ P, η ≤ ‖κ₂ t - p‖) (ha1 : ‖a₁‖ ≤ 1 - η / 2) (ha2 : ‖a₂‖ ≤ 1 - η / 2)
    (hL1 : ∀ s t : I, ‖κ₁ s - κ₁ t‖ ≤ Λ * |(s : ℝ) - t|) (hL2 : ∀ s t : I, ‖κ₂ s - κ₂ t‖ ≤ Λ * |(s : ℝ) - t|)
    {R : Path (Ψ u) y} (hR : ∀ t, R t ∉ E) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : Short Eᶜ (ed E) ((mapOn κ₂ hΨ.cont h2).trans R) ℓ) :
    Short Eᶜ (ed E) ((mapOn κ₁ hΨ.cont h1).trans R) (16 * (256 * Λ / η + 2) + ℓ) := by
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 256 * Λ / η + 1 ≤ N ∧ (N : ℝ) ≤ 256 * Λ / η + 2 := by
    refine ⟨⌈256 * Λ / η + 1⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (show 0 ≤ 256 * Λ / η + 1 by positivity)
    linarith
  have h0 : 0 ≤ 256 * Λ / η := by positivity
  have hNp : (0 : ℝ) < N := by linarith
  have hN' : 0 < N := by exact_mod_cast hNp
  have hnP1 : ∀ t, κ₁ t ∉ P := fun t ht => by have := hP1 t _ ht; rw [sub_self, norm_zero] at this; linarith
  have hnP2 : ∀ t, κ₂ t ∉ P := fun t ht => by have := hP2 t _ ht; rw [sub_self, norm_zero] at this; linarith
  have hω : Λ * (2 * (1 / N)) ≤ η / 128 := by
    have h3 : 256 * Λ / η ≤ N := by linarith
    rw [div_le_iff₀ hη] at h3
    rw [mul_one_div, mul_div_assoc', div_le_iff₀ hNp]; linarith
  have hext : ∀ {a : ℂ} (γ : Path a u), (∀ s t : I, ‖γ s - γ t‖ ≤ Λ * |(s : ℝ) - t|) → ∀ s s' : ℝ, |s - s'| ≤ 2 * (1 / N) →
      ‖γ.extend s - γ.extend s'‖ ≤ η / 128 := fun γ hγ s s' hs => by
    refine (hγ (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one s')).trans (le_trans ?_ hω)
    gcongr
    exact (clip_sub s s').trans hs
  have hmod := trans_mod κ₁ κ₂.symm (hext κ₁ hL1) (fun s s' hs => by
    rw [Path.extend_symm_apply, Path.extend_symm_apply]
    exact hext κ₂ hL2 _ _ (by rwa [show 1 - s - (1 - s') = -(s - s') by ring, abs_neg]))
  have hall : ∀ t, (κ₁.trans κ₂.symm) t ∈ closedBall (0 : ℂ) 1 \ P ∧ ∀ p ∈ P, η ≤ ‖(κ₁.trans κ₂.symm) t - p‖ := fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact ⟨⟨h1 _, hnP1 _⟩, hP1 _⟩
    · rw [symm_ap]; exact ⟨⟨h2 _, hnP2 _⟩, hP2 _⟩
  have key := disk_short hΨ.cont hΨ.diff hΨ.inj' hE hp (κ₁.trans κ₂.symm) (fun t => (hall t).1) hη hη1 (fun t => (hall t).2) ha1 ha2
    (unif_mono N) (unif_zero N) (unif_self hN') fun i _ s hs => by
      have := hmod s (unif N i) (unif_diff hN' i hs); linarith
  have key2 : Short Eᶜ (ed E) ((mapOn κ₁ hΨ.cont h1).trans (mapOn κ₂ hΨ.cont h2).symm) (16 * N) := by
    refine short_of_eq (fun t => ?_) key
    change Ψ ((κ₁.trans κ₂.symm) t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  refine (key2.change h (by positivity) hℓ (fun t => hp _ (h1 t) (hnP1 t)) (fun t => hp _ (h2 t) (hnP2 t)) hR).mono ?_
  gcongr


end GeneralMultibrot.ActualMotionQuasisymmetry
