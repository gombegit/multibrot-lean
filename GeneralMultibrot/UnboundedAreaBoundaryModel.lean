/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Generalized boundary normalization, source pinned AreaMap §§5,7.
No quadratic return formula: actual family data supplied by degree-d model. -/
module
public import GeneralMultibrot.UnboundedAreaKoenigsParam
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedAreaKoenigsParam
namespace GeneralMultibrot.UnboundedAreaBoundaryModel
set_option maxHeartbeats 2200000
structure Model (Bl:ℂ→ℂ→ℂ)(bet:ℂ→ℝ):Prop where
  fixed : ∀μ∈ball (0:ℂ) 1,Bl μ 1=1
  der : ∀μ∈ball (0:ℂ) 1,HasDerivAt (Bl μ) (bet μ) 1
  bet_gt : ∀μ∈ball (0:ℂ) 1,1<bet μ
  bet_cont : ∀μ∈ball (0:ℂ) 1,ContinuousAt bet μ
  maps : ∀μ∈ball (0:ℂ) 1,∀z∈ball (0:ℂ) 1,Bl μ z∈ball (0:ℂ) 1
  regular : ∀μ∈ball (0:ℂ) 1,∀ᶠ p:ℂ × ℂ in 𝓝 (μ,1),
    ContinuousAt (fun p:ℂ × ℂ=>Bl p.1 p.2) p ∧ DifferentiableAt ℂ (Bl p.1) p.2
variable {Bl:ℂ→ℂ→ℂ} {bet:ℂ→ℝ}
/-- the point `1 + i ε w` of the disk -/
noncomputable def pt (ε : ℝ) (w : ℂ) : ℂ := 1 + I * ε * w

lemma pt_mem {ε : ℝ} {w : ℂ} (hε : 0 < ε) (h : ε * ‖w‖ ^ 2 < 2 * w.im) : pt ε w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply]
  rw [Complex.sq_norm, normSq_apply] at h
  simp only [pt, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, mul_im, one_mul, zero_add,
    add_im, one_im, zero_sub]
  nlinarith

lemma pt_ev {w₀ : ℂ} (h : 0 < w₀.im) : ∃ r > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ w ∈ ball w₀ r, pt ε w ∈ ball (0 : ℂ) 1 := by
  refine ⟨w₀.im / 2, by positivity, ?_⟩
  set M := ‖w₀‖ + w₀.im
  have hM : 0 < M := by positivity
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < w₀.im / M ^ 2 := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3 w hw
  rw [mem_ball_iff_norm] at hw
  refine pt_mem h3 ?_
  have h4 : ‖w‖ ≤ M := by
    have := norm_add_le (w - w₀) w₀
    rw [sub_add_cancel] at this; simp only [M]; linarith
  have h5 := (abs_le.1 ((abs_im_le_norm _).trans hw.le)).1
  rw [sub_im] at h5
  have h6 : ε * ‖w‖ ^ 2 ≤ ε * M ^ 2 := by have : (0 : ℝ) < ε := h3; gcongr
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith


/-- `Φ` is the inverse of a linearizing coordinate of `B` at its fixed point `1` that takes the inside of the circle to the upper
half-plane: `Φ(β u) = B(Φ(u))`, normalized by `Φ'(0) = i`. -/
structure PhiG (Bl:ℂ→ℂ→ℂ) (bet:ℂ→ℝ) (μ : ℂ) (ρ : ℝ) (Φ : ℂ → ℂ) : Prop where
  pos : 0 < ρ
  diff : DifferentiableOn ℂ Φ (ball 0 ρ)
  inj : InjOn Φ (ball 0 ρ)
  zero : Φ 0 = 1
  der : HasDerivAt Φ I 0
  maps : ∀ u ∈ ball (0 : ℂ) ρ, 0 < u.im → Φ u ∈ ball (0 : ℂ) 1
  eqn : ∀ u ∈ ball (0 : ℂ) ρ, bet μ * u ∈ ball (0 : ℂ) ρ → Bl μ (Φ u) = Φ (bet μ * u)

lemma tendsto_quot {χ : ℂ → ℂ} {d : ℂ} (h : HasDerivAt χ d 0) (h0 : χ 0 = 0) {ι : Type*} {l : Filter ι} {t : ι → ℂ} (ht : Tendsto t l (𝓝 0))
    (htn : ∀ᶠ i in l, t i ≠ 0) (w : ℂ) : Tendsto (fun i => χ (t i * w) / t i) l (𝓝 (d * w)) := by
  have h1 : HasDerivAt (fun x => χ (x * w)) (d * w) 0 := by
    have h2 : HasDerivAt (fun x : ℂ => x * w) w 0 := by simpa using (hasDerivAt_id' (0 : ℂ)).mul_const w
    exact h.comp_of_eq 0 h2 (by simp)
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).comp (tendsto_nhdsWithin_iff.2 ⟨ht, htn⟩)
  refine h2.congr fun i => ?_
  simp [slope_def_field, h0]

/-- `B` in the coordinate `u`, `b = 1 + i u` -/
noncomputable def BG (Bl:ℂ→ℂ→ℂ) (μ u : ℂ) : ℂ := (Bl μ (1 + I * u) - 1) / I

lemma BG_eq (μ u : ℂ) : Bl μ (1 + I * u) = 1 + I * BG Bl μ u := by
  simp only [BG]; rw [mul_div_cancel₀ _ I_ne_zero]; ring

lemma BG_reg (hB:Model Bl bet) {μ₀ : ℂ} (hμ₀ : ‖μ₀‖ < 1) : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ₀, 0), ContinuousAt (fun p : ℂ × ℂ => BG Bl p.1 p.2) p ∧
    DifferentiableAt ℂ (BG Bl p.1) p.2 := by
  let A:ℂ × ℂ→ℂ × ℂ:=fun p=>(p.1,1+I*p.2)
  have hA:Continuous A:=by fun_prop
  have hAt:Tendsto A (𝓝 (μ₀,(0:ℂ))) (𝓝 (μ₀,(1:ℂ))):=by simpa [A] using hA.tendsto (μ₀, (0:ℂ))
  filter_upwards [hAt.eventually (hB.regular _ (mem_ball_zero_iff.2 hμ₀))] with p hp
  refine ⟨((hp.1.comp (hA.continuousAt)).sub continuousAt_const).div_const _,?_⟩
  exact ((hp.2.comp p.2 (by fun_prop : DifferentiableAt ℂ (fun u:ℂ=>1+I*u) p.2)).sub_const _).div_const _

lemma BG_deriv (hB:Model Bl bet) {μ : ℂ} (hμ : ‖μ‖ < 1) : BG Bl μ 0 = 0 ∧ HasDerivAt (BG Bl μ) (bet μ) 0 := by
  refine ⟨by simp [BG, hB.fixed _ (mem_ball_zero_iff.2 hμ)], ?_⟩
  have h3 : HasDerivAt (fun u : ℂ => 1 + I * u) I 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul I).const_add 1
  have h4 := ((((hB.der _ (mem_ball_zero_iff.2 hμ))).comp_of_eq 0 h3 (by simp)).sub_const 1).div_const I
  exact h4.congr_deriv (mul_div_cancel_right₀ _ I_ne_zero)

/-- the upper half-disk goes into the disk -/
lemma maps_aux (hB:Model Bl bet) {μ : ℂ} (hμ' : ‖μ‖ < 1) {χ : ℂ → ℂ} {ρ : ℝ} (a3 : χ 0 = 0) (a4 : HasDerivAt χ 1 0)
    (heq : ∀ u ∈ ball (0 : ℂ) ρ, bet μ * u ∈ ball (0 : ℂ) ρ → Bl μ (1 + I * χ u) = 1 + I * χ (bet μ * u)) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) ρ) (hui : 0 < u.im) : 1 + I * χ u ∈ ball (0 : ℂ) 1 := by
  have hβ := hB.bet_gt _ (mem_ball_zero_iff.2 hμ')
  have hβ0 : (0 : ℝ) < bet μ := by linarith
  have hle : ∀ j : ℕ, (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u ∈ ball (0 : ℂ) ρ := fun j => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ.le))).trans_lt hu
  have ht : Tendsto (fun j : ℕ => (bet μ)⁻¹ ^ j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hβ),
      Eventually.of_forall fun j => by change 0 < (bet μ)⁻¹ ^ j; positivity⟩
  have htc : Tendsto (fun j : ℕ => (((bet μ)⁻¹ ^ j : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto (0 : ℝ)).comp (ht.mono_right nhdsWithin_le_nhds); rwa [ofReal_zero] at this
  have h3 := tendsto_quot a4 a3 htc (Eventually.of_forall fun j => by
    refine ofReal_ne_zero.2 ?_; positivity) u
  rw [one_mul] at h3
  obtain ⟨r, hr, hr'⟩ := pt_ev hui
  obtain ⟨j, hj, hj'⟩ := ((ht.eventually hr').and (h3.eventually (ball_mem_nhds _ hr))).exists
  have h4 := hj _ hj'
  have h5 : pt ((bet μ)⁻¹ ^ j) (χ ((((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u) / (((bet μ)⁻¹ ^ j : ℝ) : ℂ)) =
      1 + I * χ ((((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u) := by
    have : (((bet μ)⁻¹ ^ j : ℝ) : ℂ) ≠ 0 := by refine ofReal_ne_zero.2 ?_; positivity
    rw [pt, mul_assoc, mul_div_cancel₀ _ this]
  rw [h5] at h4
  have h6 : ∀ i ≤ j, 1 + I * χ ((((bet μ)⁻¹ ^ (j - i) : ℝ) : ℂ) * u) ∈ ball (0 : ℂ) 1 := by
    intro i
    induction i with
    | zero => intro _; simpa using h4
    | succ i ih =>
      intro hi
      have h7 := hB.maps _ (mem_ball_zero_iff.2 hμ') _ (ih (by omega))
      have h8 : (bet μ : ℂ) * ((((bet μ)⁻¹ ^ (j - i) : ℝ) : ℂ) * u) = (((bet μ)⁻¹ ^ (j - (i + 1)) : ℝ) : ℂ) * u := by
        rw [← mul_assoc, ← ofReal_mul, show j - i = (j - (i + 1)) + 1 by omega, pow_succ']
        congr 2; field_simp
      rw [heq _ (hle _) (by rw [h8]; exact hle _), h8] at h7
      exact h7
  have := h6 j le_rfl
  simpa using this

lemma PhiG_of (hB:Model Bl bet) {μ : ℂ} (hμ' : ‖μ‖ < 1) {χ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (a2 : DifferentiableOn ℂ χ (ball 0 ρ)) (a3 : χ 0 = 0)
    (a4 : HasDerivAt χ 1 0) (a5 : ∀ x ∈ ball (0 : ℂ) ρ, ∀ y ∈ ball (0 : ℂ) ρ, ‖χ x - χ y - (x - y)‖ ≤ 1 / 4 * ‖x - y‖)
    (a7 : ∀ w ∈ ball (0 : ℂ) ρ, bet μ * w ∈ ball (0 : ℂ) ρ → BG Bl μ (χ w) = χ (bet μ * w)) : PhiG Bl bet μ ρ (fun u => 1 + I * χ u) := by
  have heq : ∀ u ∈ ball (0 : ℂ) ρ, bet μ * u ∈ ball (0 : ℂ) ρ → Bl μ (1 + I * χ u) = 1 + I * χ (bet μ * u) := fun u hu hu' => by
    rw [BG_eq (Bl := Bl), a7 u hu hu']
  constructor
  · exact hρ
  · exact (a2.const_mul I).const_add 1
  · intro x hx y hy e
    have e' : χ x = χ y := mul_left_cancel₀ I_ne_zero (add_left_cancel e)
    have := inj_of_close a5 hx hy
    rw [e', sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · simp [a3]
  · have := (a4.const_mul I).const_add 1
    rwa [mul_one] at this
  · exact fun u hu hui => maps_aux hB hμ' a3 a4 heq hu hui
  · exact heq

lemma exists_PhiG (hB:Model Bl bet) {μ₀ : ℂ} (hμ₀ : μ₀ ∈ ball (0 : ℂ) 1) {V : Set ℂ} (hV : V ∈ 𝓝 μ₀) : ∃ (s ρ : ℝ) (Φ : ℂ → ℂ → ℂ), 0 < s ∧
    ball μ₀ s ⊆ V ∩ ball 0 1 ∧ 0 < ρ ∧ ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ) ∧
      ∀ μ ∈ ball μ₀ s, PhiG Bl bet μ ρ (Φ μ) := by
  have hμn : ‖μ₀‖ < 1 := by simpa using hμ₀
  have hD : ∀ᶠ t in 𝓝 μ₀, BG Bl t 0 = 0 ∧ HasDerivAt (BG Bl t) ((fun μ => (bet μ : ℂ)) t) 0 ∧ ContinuousAt (fun μ => (bet μ : ℂ)) t := by
    filter_upwards [isOpen_ball.mem_nhds hμ₀] with μ hμ
    have hμ' : ‖μ‖ < 1 := by simpa using hμ
    exact ⟨(BG_deriv hB hμ').1, (BG_deriv hB hμ').2, continuous_ofReal.continuousAt.comp (hB.bet_cont _ hμ)⟩
  have hD1 : 1 < ‖(fun μ => (bet μ : ℂ)) μ₀‖ := by
    have h1 := hB.bet_gt _ (mem_ball_zero_iff.2 hμn)
    have h2 : ‖(bet μ₀ : ℂ)‖ = bet μ₀ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp only [h2]; exact h1
  obtain ⟨s, ρ, χ, hs, hsV, hρ, h1, h2⟩ := koenigs_param' (BG_reg hB hμn) hD hD1 (inter_mem hV (isOpen_ball.mem_nhds hμ₀))
  have hc : ContinuousOn (fun p : ℂ × ℂ => 1 + I * χ p.1 p.2) (ball μ₀ s ×ˢ ball 0 ρ) :=
    continuousOn_const.add (continuousOn_const.mul h1)
  refine ⟨s, ρ, fun μ u => 1 + I * χ μ u, hs, hsV, hρ, hc, fun μ hμ => ?_⟩
  obtain ⟨-, a2, a3, a4, a5, a7⟩ := h2 μ hμ
  have hμ' : ‖μ‖ < 1 := by simpa using (hsV hμ).2
  exact PhiG_of hB hμ' hρ a2 a3 a4 a5 a7

/-- The coordinate is unique. -/
lemma PhiG.unique (hB:Model Bl bet) {μ : ℂ} (hμ : ‖μ‖ < 1) {ρ ρ' : ℝ} {Φ Φ' : ℂ → ℂ} (h : PhiG Bl bet μ ρ Φ) (h' : PhiG Bl bet μ ρ' Φ') : ∀ᶠ u in 𝓝 (0 : ℂ), Φ u = Φ' u := by
  have hβ := hB.bet_gt _ (mem_ball_zero_iff.2 hμ)
  have hβ0 : (0 : ℝ) < bet μ := by linarith
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := UnboundedPLYLin.exists_local_inverse (h'.diff.analyticAt (ball_mem_nhds _ h'.pos)) h'.zero h'.der I_ne_zero
  have hΦ : Tendsto Φ (𝓝 0) (𝓝 1) := by have := h.der.continuousAt.tendsto; rwa [h.zero] at this
  set χ : ℂ → ℂ := fun u => g (Φ u)
  have hχd : HasDerivAt χ 1 0 := by
    have := g3.comp_of_eq 0 h.der h.zero.symm
    exact this.congr_deriv (inv_mul_cancel₀ I_ne_zero)
  have hχ0 : χ 0 = 0 := by simp only [χ]; rw [h.zero, g2]
  have hχt : Tendsto χ (𝓝 0) (𝓝 0) := by have := hχd.continuousAt.tendsto; rwa [hχ0] at this
  have hbt : ∀ {q : ℂ → ℂ}, Tendsto q (𝓝 0) (𝓝 0) → Tendsto (fun u => (bet μ : ℂ) * q u) (𝓝 0) (𝓝 0) := fun {q} hq => by
    simpa using hq.const_mul (bet μ : ℂ)
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), χ (bet μ * u) = bet μ * χ u ∧ Φ' (χ u) = Φ u := by
    filter_upwards [ball_mem_nhds _ h.pos, (hbt tendsto_id).eventually (ball_mem_nhds _ h.pos), hΦ.eventually g5,
      hχt.eventually (ball_mem_nhds _ h'.pos), (hbt hχt).eventually (ball_mem_nhds _ h'.pos), (hbt hχt).eventually g4]
      with u a1 a2 a3 a4 a5 a6
    refine ⟨?_, a3⟩
    have b1 : Φ (bet μ * u) = Φ' (bet μ * χ u) := by rw [← h.eqn u a1 a2, ← a3, h'.eqn _ a4 a5]
    change g (Φ (bet μ * u)) = _
    rw [b1, a6]
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [ball_mem_nhds _ hr] with u hu
  have hle : ∀ j : ℕ, (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u ∈ ball (0 : ℂ) r := fun j => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ.le))).trans_lt hu
  have hq : ∀ j : ℕ, χ ((((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u) / (((bet μ)⁻¹ ^ j : ℝ) : ℂ) = χ u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      have h8 : (bet μ : ℂ) * ((((bet μ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * u) = (((bet μ)⁻¹ ^ j : ℝ) : ℂ) * u := by
        rw [← mul_assoc, ← ofReal_mul, pow_succ']
        congr 2; field_simp
      have h9 := (H _ (hle (j + 1))).1
      rw [h8] at h9
      rw [h9, pow_succ', ofReal_mul]
      have : (((bet μ)⁻¹ ^ j : ℝ) : ℂ) ≠ 0 := by refine ofReal_ne_zero.2 ?_; positivity
      have h10 : ((bet μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ0.ne'
      push_cast at this ⊢
      field_simp
  have ht : Tendsto (fun j : ℕ => (((bet μ)⁻¹ ^ j : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (bet μ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hβ))
    rwa [ofReal_zero] at this
  have h3 := tendsto_quot hχd hχ0 ht (Eventually.of_forall fun j => by
      refine ofReal_ne_zero.2 ?_; positivity) u
  rw [one_mul] at h3
  have h4 : χ u = u := tendsto_nhds_unique (tendsto_const_nhds.congr fun j => (hq j).symm) h3
  have h5 := (H u hu).2
  rw [h4] at h5
  exact h5.symm


end GeneralMultibrot.UnboundedAreaBoundaryModel
