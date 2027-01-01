/- Degree-neutral conformal GMap setup in Section 9, adapted from Kaarel
Kurik, MLC/Shorten.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. No assumption on degree or physical Fatou chart. -/
module
public import GeneralMultibrot.UnboundedCenterPick
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1500000
lemma isOpen_image {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ F U) (hi : InjOn F U) : IsOpen (F '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := ProperExterior.deriv_ne_zero_of_injOn hU hd hi hz
  have h2 : HasStrictDerivAt F (deriv F z) z := (hd.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  rw [← h2.map_nhds_eq h1]
  exact image_mem_map (hU.mem_nhds hz)

/-- **Harnack's inequality for `1 - g_i(b_i^{-1}(b)) / b`**: `q : 𝔻 → 𝔻`, `q(0) = 0`, `q'(0) = ρ > 0` with `1 - ρ ≤ ε²/4`. Then
`|q(b) - b| ≤ ε` for `|b| ≤ 1 - 2ε`. -/
lemma harnack_q {q : ℂ → ℂ} (hd : DifferentiableOn ℂ q (ball 0 1)) (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖q z‖ < 1) (h0 : q 0 = 0) {ρ ε : ℝ}
    (hρ : deriv q 0 = ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ1 : 1 - ρ ≤ ε ^ 2 / 4) {b : ℂ} (hb : ‖b‖ ≤ 1 - 2 * ε) : ‖q b - b‖ ≤ ε := by
  have hb1 : ‖b‖ < 1 := by linarith
  have hsd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 hd
  have hle : ∀ z : ℂ, ‖z‖ < 1 → ‖dslope q 0 z‖ ≤ 1 := fun z hz => by
    have := norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) hd (fun z hz => by
      rw [h0, mem_closedBall_zero_iff]; exact (hm z (by simpa using hz)).le) (z := z) (by simpa using hz)
    simpa using this
  have hρ2 : ρ ≤ 1 := by
    have := hle 0 (by simp); rw [dslope_same, hρ, norm_real] at this; exact (le_abs_self _).trans this
  obtain ⟨t, ht⟩ : ∃ t, t = ε ^ 2 / 4 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have h1 := (UnboundedCenterPick.harnack (h := fun z => 1 - dslope q 0 z + t) (by fun_prop) (fun z hz => by
    have h2 := (abs_re_le_norm _).trans (hle z hz)
    rw [abs_le] at h2
    simp only [add_re, sub_re, one_re, ofReal_re]; linarith) hb1 (v := 0) (by simp)).2
  have h2 : UnboundedCenterPick.φ 0 b = b := by simp [UnboundedCenterPick.φ]
  rw [h2, dslope_same, hρ] at h1
  have h3 : ‖(1 : ℂ) - ρ + t‖ = 1 - ρ + t := by
    rw [show (1 : ℂ) - ρ + t = ((1 - ρ + t : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [h3] at h1
  have h4 : (1 - ρ + t) * (2 / (1 - ‖b‖)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h5 : ‖1 - dslope q 0 b‖ ≤ ε := by
    have h6 : 1 - dslope q 0 b = (1 - dslope q 0 b + t) - (t : ℂ) := by ring
    rw [h6]; refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg ht0.le]
    have : t ≤ ε / 4 := by rw [ht]; nlinarith
    linarith
  have h7 := sub_smul_dslope q 0 b
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at h7
  have h8 : q b - b = -(b * (1 - dslope q 0 b)) := by rw [← h7]; ring
  rw [h8, norm_neg, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb1.le).trans h5

/-- The image of the internal disk `|b| < r` contains the disk of radius `r - ε` where `|q(b) - b| ≤ ε` on `|b| = r`. -/
lemma cover_q {q : ℂ → ℂ} (hd : DifferentiableOn ℂ q (ball 0 1)) (hi : InjOn q (ball 0 1)) (h0 : q 0 = 0) {r ε : ℝ} (hr0 : 0 < r) (hr : r < 1)
    (h : ∀ b : ℂ, ‖b‖ ≤ r → ‖q b - b‖ ≤ ε) {ζ : ℂ} (hζ : ‖ζ‖ < r - ε) : ∃ b : ℂ, ‖b‖ < r ∧ q b = ζ := by
  have hs : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  have hs' : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have h1 : ball (0 : ℂ) (r - ε) ⊆ q '' ball 0 r := by
    refine (convex_ball (0 : ℂ) (r - ε)).isPreconnected.subset_of_closure_inter_subset (isOpen_image isOpen_ball (hd.mono hs) (hi.mono hs))
      ⟨0, mem_ball_self ((norm_nonneg _).trans_lt hζ), 0, mem_ball_self hr0, h0⟩ ?_
    rintro x ⟨hx1, hx2⟩
    have h2 : closure (q '' ball 0 r) ⊆ q '' closedBall 0 r :=
      closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hd.continuousOn.mono hs')).isClosed
    obtain ⟨b, hb, rfl⟩ := h2 hx1
    rw [mem_closedBall_zero_iff] at hb
    refine ⟨b, mem_ball_zero_iff.2 (lt_of_le_of_ne hb fun hbr => ?_), rfl⟩
    rw [mem_ball_zero_iff] at hx2
    have h3 := h b hb
    have h4 := norm_sub_norm_le b (b - q b)
    rw [sub_sub_cancel, norm_sub_rev, hbr] at h4
    linarith
  obtain ⟨b, hb, hb'⟩ := h1 (mem_ball_zero_iff.2 hζ)
  exact ⟨b, mem_ball_zero_iff.1 hb, hb'⟩

/-- what is used about the conformal map `g_i : Ω → 𝔻`, `g_i(w_i) = 0`, where `B` is the inverse of the internal coordinate and `δ` bounds
`1 - (g_i ∘ B)'(0)` -/
structure GMap (Ω : Set ℂ) (w : ℂ) (B : ℂ → ℂ) (δ : ℝ) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g Ω
  maps : ∀ z ∈ Ω, ‖g z‖ < 1
  log : ∃ l : ℂ → ℂ, ContinuousOn l Ω ∧ ∀ z ∈ Ω, z - w = g z * exp (l z)
  close : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → δ ≤ ε ^ 2 / 4 → ∀ b : ℂ, ‖b‖ ≤ 1 - 2 * ε → ‖g (B b) - b‖ ≤ ε
  far : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → δ ≤ ε ^ 2 / 4 → ∀ z ∈ Ω, (∀ b : ℂ, ‖b‖ < 1 - 2 * ε → B b ≠ z) → 1 - 3 * ε ≤ ‖g z‖

/-- The map `g_i` from a Riemann map `ψ` of `Ω`. -/
theorem exists_gmap {Ω : Set ℂ} {ψ B : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψi : InjOn ψ (ball 0 1)) (hψΩ : ψ '' ball 0 1 = Ω)
    (hB : DifferentiableOn ℂ B (ball 0 1)) (hBi : InjOn B (ball 0 1)) (hBΩ : ∀ b : ℂ, ‖b‖ < 1 → B b ∈ Ω) (h0 : ψ 0 = B 0) {δ : ℝ}
    (hδ : Real.log (‖deriv ψ 0‖ / ‖deriv B 0‖) ≤ δ) : ∃ g, GMap Ω (B 0) B δ g := by
  have h00 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ha := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hψ hψi h00
  have hβ := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hB hBi h00
  obtain ⟨a, haa⟩ : ∃ a, a = deriv ψ 0 := ⟨_, rfl⟩
  obtain ⟨β, hββ⟩ : ∃ β, β = deriv B 0 := ⟨_, rfl⟩
  rw [← haa] at ha hδ; rw [← hββ] at hβ hδ
  have hna := norm_pos_iff.2 ha; have hnβ := norm_pos_iff.2 hβ
  have hna' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
  have hnβ' : (‖β‖ : ℂ) ≠ 0 := by exact_mod_cast hnβ.ne'
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = β * ‖a‖ / (‖β‖ * a) := ⟨_, rfl⟩
  have hκn : ‖κ‖ = 1 := by
    rw [hκ, norm_div, norm_mul, norm_mul, norm_real, norm_real, norm_norm, norm_norm]; field_simp
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hκn]; exact one_pos)
  have hκb : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → κ * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at *; rwa [norm_mul, hκn, one_mul]
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun z => ψ (κ * z) := ⟨_, rfl⟩
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by rw [hP]; exact hψ.comp (by fun_prop) hκb
  have hPi : InjOn P (ball 0 1) := fun x hx y hy hxy => by
    rw [hP] at hxy; exact mul_left_cancel₀ hκ0 (hψi (hκb x hx) (hκb y hy) hxy)
  have hPΩ : P '' ball 0 1 = Ω := by
    rw [← hψΩ]; ext z; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hP]; exact ⟨_, hκb x hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨κ⁻¹ * x, ?_, by rw [hP]; simp only; rw [mul_inv_cancel_left₀ hκ0]⟩
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hκn, inv_one, one_mul]; exact mem_ball_zero_iff.1 hx
  have hP0 : P 0 = B 0 := by rw [hP]; simp [h0]
  have hP1 : HasDerivAt P (κ * a) 0 := by
    have h1 : HasDerivAt ψ a (κ * 0) := by
      rw [mul_zero, haa]; exact (hψ.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have := h1.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul κ)
    rw [hP, show κ * a = a * (κ * 1) by ring]; exact this
  set g := Function.invFunOn P (ball 0 1) with hg
  have hgm : ∀ z ∈ Ω, g z ∈ ball (0 : ℂ) 1 ∧ P (g z) = z := fun z hz => by
    rw [← hPΩ] at hz; exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hgP : ∀ z ∈ ball (0 : ℂ) 1, g (P z) = z := fun z hz => hPi.leftInvOn_invFunOn hz
  have hgd : ∀ z ∈ Ω, HasDerivAt g (deriv P (g z))⁻¹ z := fun z hz => by
    have := TauCeti.hasDerivAt_invFunOn hPd isOpen_ball hPi (hgm z hz).1
    rwa [(hgm z hz).2] at this
  have hgdo : DifferentiableOn ℂ g Ω := fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt
  have hg0 : g (B 0) = 0 := by rw [← hP0]; exact hgP 0 h00
  -- the composition `q = g ∘ B`
  have hqd : DifferentiableOn ℂ (g ∘ B) (ball 0 1) := hgdo.comp hB fun z hz => hBΩ z (mem_ball_zero_iff.1 hz)
  have hqm : ∀ z : ℂ, ‖z‖ < 1 → ‖(g ∘ B) z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hgm _ (hBΩ z hz)).1
  have hqi : InjOn (g ∘ B) (ball 0 1) := fun x hx y hy hxy => hBi hx hy (by
    rw [← (hgm _ (hBΩ x (mem_ball_zero_iff.1 hx))).2, ← (hgm _ (hBΩ y (mem_ball_zero_iff.1 hy))).2]
    exact congrArg P hxy)
  have hq1 : deriv (g ∘ B) 0 = ((‖β‖ / ‖a‖ : ℝ) : ℂ) := by
    have h1 := hgd (B 0) (hBΩ 0 (by simp))
    rw [hg0, hP1.deriv] at h1
    have h2 : HasDerivAt B β 0 := by rw [hββ]; exact (hB.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    rw [(h1.comp (0 : ℂ) h2).deriv, hκ]; push_cast; field_simp
  have hq2 : 1 - ‖β‖ / ‖a‖ ≤ δ := by
    have h1 := Real.add_one_le_exp (-Real.log (‖a‖ / ‖β‖))
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    linarith
  have hclose : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → δ ≤ ε ^ 2 / 4 → ∀ b : ℂ, ‖b‖ ≤ 1 - 2 * ε → ‖g (B b) - b‖ ≤ ε :=
    fun ε h1 h2 h3 b hb => harnack_q hqd hqm hg0 hq1 h1 (by linarith) (hq2.trans h3) hb
  refine ⟨g, hgdo, fun z hz => mem_ball_zero_iff.1 (hgm z hz).1, ?_, hclose, fun ε h1 h2 h3 z hz hzb => ?_⟩
  · -- the logarithm of `(P(ζ) - w) / ζ`
    have hsd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 hPd
    have hs0 : ∀ z ∈ ball (0 : ℂ) 1, dslope P 0 z ≠ 0 := fun z hz h1 => by
      by_cases hz0 : z = 0
      · rw [hz0, dslope_same, hP1.deriv] at h1; exact (mul_ne_zero hκ0 ha) h1
      · have h2 := sub_smul_dslope P 0 z
        rw [h1, smul_zero] at h2
        exact hz0 (hPi hz h00 (sub_eq_zero.1 h2.symm))
    obtain ⟨l, -, hl1, hl2⟩ := KoebeQuarter.exists_log hsd hs0
    refine ⟨fun z => l (g z) + Complex.log (dslope P 0 0), ?_, fun z hz => ?_⟩
    · have h1 : ContinuousOn l (ball 0 1) := fun z hz => (hl1 z hz).continuousAt.continuousWithinAt
      exact (h1.comp hgdo.continuousOn fun z hz => (hgm z hz).1).add continuousOn_const
    · obtain ⟨h1, h2⟩ := hgm z hz
      rw [exp_add, Complex.exp_log (hs0 0 h00), hl2 _ h1, div_mul_cancel₀ _ (hs0 0 h00)]
      have := sub_smul_dslope P 0 (g z)
      rw [sub_zero, smul_eq_mul, h2, hP0] at this; exact this.symm
  · by_contra! hlt
    obtain ⟨b, hb, hb'⟩ := cover_q hqd hqi hg0 (r := 1 - 2 * ε) (ε := ε) (by linarith) (by linarith) (hclose ε h1 h2 h3) (ζ := g z) (by linarith)
    refine hzb b hb ?_
    rw [← (hgm _ (hBΩ b (by linarith))).2, ← (hgm z hz).2]; exact congrArg P hb'


end GeneralMultibrot.UnboundedShorten
