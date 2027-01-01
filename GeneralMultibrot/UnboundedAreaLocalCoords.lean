/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Actual general-degree local parametric Koenigs charts and their
uniform local inverses, adapted from pinned AreaMap §8. -/
module
public import GeneralMultibrot.UnboundedAreaActualTrap
public import GeneralMultibrot.KoebeQuarter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedAreaBoundaryModel GeneralMultibrot.UnboundedAreaKoenigsParam
open GeneralMultibrot.UnboundedAreaActualTrap
namespace GeneralMultibrot.UnboundedAreaLocalCoords
set_option maxHeartbeats 2200000
variable {Bl:ℂ→ℂ→ℂ} {bet:ℂ→ℝ}
structure Loc (d:ℕ)(Bl:ℂ→ℂ→ℂ)(bet:ℂ→ℝ)(ψ y : ℂ → ℂ) (q : ℕ) (μ₀ : ℂ) (s ρ ρ' : ℝ) (Φ χ : ℂ → ℂ → ℂ) : Prop where
  s_pos : 0 < s
  sub : ball μ₀ s ⊆ ball 0 1
  ρ'_pos : 0 < ρ'
  Φc : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ)
  hΦ : ∀ μ ∈ ball μ₀ s, PhiG Bl bet μ ρ (Φ μ)
  χc : ContinuousOn (fun p : ℂ × ℂ => χ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ')
  rep : ∀ μ ∈ ball μ₀ s, 1 < ‖cycleMultiplier d (ψ μ) (y μ) q‖
  χd : ∀ μ ∈ ball μ₀ s, DifferentiableOn ℂ (χ μ) (ball 0 ρ')
  χ0 : ∀ μ ∈ ball μ₀ s, χ μ 0 = 0
  χ1 : ∀ μ ∈ ball μ₀ s, HasDerivAt (χ μ) 1 0
  χi : ∀ μ ∈ ball μ₀ s, ∀ u ∈ ball (0 : ℂ) ρ', ∀ v ∈ ball (0 : ℂ) ρ', ‖χ μ u - χ μ v - (u - v)‖ ≤ 1 / 4 * ‖u - v‖
  χe : ∀ μ ∈ ball μ₀ s, ∀ v ∈ ball (0 : ℂ) ρ', cycleMultiplier d (ψ μ) (y μ) q * v ∈ ball (0 : ℂ) ρ' →
    (criticalIter d (ψ μ))^[q] (y μ + χ μ v) = y μ + χ μ (cycleMultiplier d (ψ μ) (y μ) q * v)

lemma exists_loc {d:ℕ}(hB:Model Bl bet) {ψ y : ℂ → ℂ} {q : ℕ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hy : DifferentiableOn ℂ y (ball 0 1))
    (hf : ∀ μ ∈ ball (0 : ℂ) 1, (criticalIter d (ψ μ))^[q] (y μ) = y μ) (hrep : ∀ μ ∈ ball (0 : ℂ) 1, 1 < ‖cycleMultiplier d (ψ μ) (y μ) q‖) {μ₀ : ℂ}
    (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1) : ∃ s ρ ρ' Φ χ, Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ := by
  have hψc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt ψ μ := fun μ hμ => (hψ.differentiableAt (isOpen_ball.mem_nhds hμ)).continuousAt
  have hyc : ∀ μ ∈ ball (0 : ℂ) 1, ContinuousAt y μ := fun μ hμ => (hy.differentiableAt (isOpen_ball.mem_nhds hμ)).continuousAt
  have hev : ∀ᶠ μ in 𝓝 μ₀, μ ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hμ₀
  obtain ⟨s₁, ρ', χ, hs₁, hsub, hρ', h1, h2⟩ := koenigs_param' (G := fun μ z => (criticalIter d (ψ μ))^[q] (y μ + z) - y μ)
    (D := fun μ => cycleMultiplier d (ψ μ) (y μ) q) (t₀ := μ₀) (by
      have : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, 0), p.1 ∈ ball (0 : ℂ) 1 := (continuous_fst.tendsto (μ₀, (0 : ℂ))).eventually hev
      filter_upwards [this] with p hp
      have c1 : Tendsto (fun p : ℂ × ℂ => ψ p.1) (𝓝 p) (𝓝 (ψ p.1)) := (hψc _ hp).tendsto.comp (continuous_fst.tendsto p)
      have c2 : Tendsto (fun p : ℂ × ℂ => y p.1) (𝓝 p) (𝓝 (y p.1)) := (hyc _ hp).tendsto.comp (continuous_fst.tendsto p)
      refine ⟨((continuous_orbitPoint_joint d q).continuousAt.tendsto.comp (c1.prodMk_nhds (c2.add (continuous_snd.tendsto p)))).sub c2, ?_⟩
      have d1 := ((hasDerivAt_orbitPoint d (ψ p.1) (y p.1 + p.2) q).comp_const_add (y p.1) p.2).sub_const (y p.1)
      exact d1.differentiableAt) (by
      filter_upwards [hev] with μ hμ
      refine ⟨by rw [add_zero, hf μ hμ, sub_self], ?_, (continuous_cycleMultiplier_joint d q).continuousAt.tendsto.comp ((hψc μ hμ).tendsto.prodMk_nhds (hyc μ hμ).tendsto)⟩
      have d1 := (((hasDerivAt_orbitPoint d (ψ μ) (y μ + 0) q).comp_const_add (y μ) 0).sub_const (y μ))
      simp only [add_zero] at d1
      exact d1) (hrep μ₀ hμ₀) hev
  obtain ⟨s, ρ, Φ, hs, hsb, hρ, hΦc, hΦ⟩ := exists_PhiG hB hμ₀ (ball_mem_nhds μ₀ hs₁)
  have hsb1 : ball μ₀ s ⊆ ball μ₀ s₁ := fun μ hμ => (hsb hμ).1
  refine ⟨s, ρ, ρ', Φ, χ, ⟨hs, fun μ hμ => (hsb hμ).2, hρ', hΦc, hΦ, h1.mono (prod_mono hsb1 subset_rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.2.1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.2.2.1
  · exact fun μ hμ => (h2 μ (hsb1 hμ)).2.2.2.2.1
  · intro μ hμ v hv hv'
    have := (h2 μ (hsb1 hμ)).2.2.2.2.2 v hv hv'
    linear_combination this

namespace Loc
variable {d:ℕ} {ψ y : ℂ → ℂ} {q : ℕ} {μ₀ : ℂ} {s ρ ρ' : ℝ} {Φ χ : ℂ → ℂ → ℂ}

lemma injχ (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {μ : ℂ} (hμ : μ ∈ ball μ₀ s) : InjOn (χ μ) (ball 0 ρ') := fun u hu v hv e => by
  have := inj_of_close (L.χi μ hμ) hu hv
  rw [e, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- the inverse of `χ` -/
noncomputable def X (χ : ℂ → ℂ → ℂ) (ρ' : ℝ) (μ x : ℂ) : ℂ := invFunOn (χ μ) (ball 0 ρ') x

lemma X_spec (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {μ x : ℂ} (hμ : μ ∈ ball μ₀ s) (hx : ‖x‖ < ρ' / 4) :
    X χ ρ' μ x ∈ ball (0 : ℂ) ρ' ∧ χ μ (X χ ρ' μ x) = x ∧ ‖X χ ρ' μ x‖ ≤ 2 * ‖x‖ := by
  have himg : x ∈ χ μ '' ball 0 ρ' := by
    refine KoebeQuarter.quarter' L.ρ'_pos (L.χd μ hμ) (L.injχ hμ) ?_
    rw [L.χ0 μ hμ, (L.χ1 μ hμ).deriv, norm_one,mul_one,mem_ball_zero_iff]; exact hx
  have h1 : X χ ρ' μ x ∈ ball (0 : ℂ) ρ' := invFunOn_mem himg
  have h2 : χ μ (X χ ρ' μ x) = x := invFunOn_eq himg
  refine ⟨h1, h2, ?_⟩
  have := inj_of_close (L.χi μ hμ) h1 (mem_ball_self L.ρ'_pos)
  rwa [L.χ0 μ hμ, h2, sub_zero, sub_zero] at this

lemma X_cont_aux (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {μ x v : ℂ} (hμ : μ ∈ ball μ₀ s) (h1 : v ∈ ball (0 : ℂ) ρ') (h2 : χ μ v = x) :
    Tendsto (fun p : ℂ × ℂ => 2 * ‖p.2 - χ p.1 v‖) (𝓝 (μ, x)) (𝓝 0) := by
  have c0 : Tendsto (fun p : ℂ × ℂ => χ p.1 p.2) (𝓝 (μ, v)) (𝓝 x) := by
    have := (L.χc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds (mk_mem_prod hμ h1))).tendsto
    rwa [h2] at this
  have c00 : Tendsto (fun p : ℂ × ℂ => (p.1, v)) (𝓝 (μ, x)) (𝓝 (μ, v)) := (continuous_fst.tendsto (μ, x)).prodMk_nhds tendsto_const_nhds
  have c1 : Tendsto (fun p : ℂ × ℂ => χ p.1 v) (𝓝 (μ, x)) (𝓝 x) := c0.comp c00
  have c3 : Tendsto (fun p : ℂ × ℂ => p.2 - χ p.1 v) (𝓝 (μ, x)) (𝓝 (x - x)) := (continuous_snd.tendsto (μ, x)).sub c1
  rw [sub_self] at c3
  have c4 := c3.norm.const_mul 2
  rwa [norm_zero, mul_zero] at c4

lemma X_cont (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {μ x : ℂ} (hμ : μ ∈ ball μ₀ s) (hx : ‖x‖ < ρ' / 4) :
    ContinuousAt (fun p : ℂ × ℂ => X χ ρ' p.1 p.2) (μ, x) := by
  obtain ⟨h1, h2, -⟩ := L.X_spec hμ hx
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ (L.X_cont_aux hμ h1 h2)
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ, x), p.1 ∈ ball μ₀ s := (continuous_fst.tendsto (μ, x)).eventually (isOpen_ball.mem_nhds hμ)
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ, x), ‖p.2‖ < ρ' / 4 := (continuous_snd.tendsto (μ, x)).norm.eventually (gt_mem_nhds hx)
  filter_upwards [e1, e2] with p hp hp'
  obtain ⟨h3, h4, -⟩ := L.X_spec hp hp'
  have := inj_of_close (L.χi p.1 hp) h3 h1
  rwa [h4] at this

lemma X_diff (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {μ x : ℂ} (hμ : μ ∈ ball μ₀ s) (hx : ‖x‖ < ρ' / 4) :
    DifferentiableAt ℂ (X χ ρ' μ) x := by
  have hImg:ball (0:ℂ) (ρ'/4)⊆χ μ '' ball 0 ρ':=by
    obtain h:=KoebeQuarter.quarter' L.ρ'_pos (L.χd μ hμ) (L.injχ hμ)
    rwa [L.χ0 μ hμ,(L.χ1 μ hμ).deriv,norm_one,mul_one] at h
  have hD:=DifferentiableOn.invFunOn (L.χd μ hμ) isOpen_ball (L.injχ hμ)
  exact (hD.mono hImg).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))

lemma χ_iter (L : Loc d Bl bet ψ y q μ₀ s ρ ρ' Φ χ) {μ : ℂ} (hμ : μ ∈ ball μ₀ s) (i : ℕ) {v : ℂ}
    (hv : cycleMultiplier d (ψ μ) (y μ) q ^ i * v ∈ ball (0 : ℂ) ρ') : (criticalIter d (ψ μ))^[q * i] (y μ + χ μ v) = y μ + χ μ (cycleMultiplier d (ψ μ) (y μ) q ^ i * v) := by
  have hl := L.rep μ hμ
  set l := cycleMultiplier d (ψ μ) (y μ) q
  induction i with
  | zero => simp
  | succ i ih =>
    have e : l ^ (i + 1) * v = l * (l ^ i * v) := by ring
    have h1 : l ^ i * v ∈ ball (0 : ℂ) ρ' := by
      rw [e, mem_ball_zero_iff, norm_mul] at hv
      rw [mem_ball_zero_iff]
      exact (le_mul_of_one_le_left (norm_nonneg _) hl.le).trans_lt hv
    rw [mul_add, mul_one, add_comm, iterate_add_apply, ih h1, L.χe μ hμ _ h1 (by rw [← e]; exact hv), ← e]

end Loc

lemma PhiG.iter (hB:Model Bl bet) {μ : ℂ} (hμ : ‖μ‖ < 1) {ρ : ℝ} {Φ : ℂ → ℂ} (h : PhiG Bl bet μ ρ Φ) (i : ℕ) {u : ℂ} (hu : (bet μ : ℂ) ^ i * u ∈ ball (0 : ℂ) ρ) :
    (Bl μ)^[i] (Φ u) = Φ ((bet μ : ℂ) ^ i * u) := by
  have hβ := hB.bet_gt _ (mem_ball_zero_iff.2 hμ)
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (bet μ : ℂ) ^ (i + 1) * u = bet μ * ((bet μ : ℂ) ^ i * u) := by ring
    have h1 : (bet μ : ℂ) ^ i * u ∈ ball (0 : ℂ) ρ := by
      rw [e, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hu
      rw [mem_ball_zero_iff]
      exact (le_mul_of_one_le_left (norm_nonneg _) hβ.le).trans_lt hu
    rw [iterate_succ_apply', ih h1, h.eqn _ h1 (by rw [← e]; exact hu), ← e]

/-- the scaled point `β^{-j} w` -/
noncomputable def sc (bet:ℂ→ℝ) (μ : ℂ) (j : ℕ) (w : ℂ) : ℂ := (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * w

lemma sc_succ (hB:Model Bl bet) {μ : ℂ} (hμ : ‖μ‖ < 1) (j : ℕ) (w : ℂ) : (bet μ : ℂ) * sc bet μ (j + 1) w = sc bet μ j w := by
  have : (0 : ℝ) < bet μ := one_pos.trans (hB.bet_gt _ (mem_ball_zero_iff.2 hμ))
  rw [sc, sc, ← mul_assoc, ← ofReal_mul, pow_succ']
  congr 2; field_simp

lemma sc_im (hB:Model Bl bet) {μ : ℂ} (hμ : ‖μ‖ < 1) (j : ℕ) {w : ℂ} (hw : 0 < w.im) : 0 < (sc bet μ j w).im := by
  have : (0 : ℝ) < bet μ := one_pos.trans (hB.bet_gt _ (mem_ball_zero_iff.2 hμ))
  rw [sc, im_ofReal_mul]; positivity

lemma sc_tendsto (hB:Model Bl bet) {μ : ℂ} (hμ : ‖μ‖ < 1) (w : ℂ) : Tendsto (fun j => sc bet μ j w) atTop (𝓝 0) := by
  have hβ := hB.bet_gt _ (mem_ball_zero_iff.2 hμ)
  have hβ0 : (0 : ℝ) < bet μ := by linarith
  have := ((continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (bet μ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ hβ))).mul_const w
  rw [ofReal_zero, zero_mul] at this
  exact this


end GeneralMultibrot.UnboundedAreaLocalCoords
