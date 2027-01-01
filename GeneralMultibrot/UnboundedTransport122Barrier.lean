/- True universal-cover nonclosed lift at a punctured basin center,
defect depth estimate and quantitative radial crossing barrier.
Adapted from pinned Kurik Transport122 §4–5, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedTransport122Defect
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedTransport122Defect
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts
namespace GeneralMultibrot.UnboundedTransport122Barrier
set_option maxHeartbeats 2000000

lemma no_closed_lift {W : Set ℂ} {ϖ : ℂ → ℂ} (B : Univ Wᶜ ϖ) {Φ U : ℂ → ℂ} (hΦc : ContinuousOn Φ (ball 0 1)) (hΦ0 : Φ 0 ∈ W)
    (hUd : DifferentiableOn ℂ U Lh) (hUm : MapsTo U Lh (ball 0 1)) (hUe : ∀ s ∈ Lh, ϖ (U s) = Φ (exp s)) {s₀ : ℂ} (hs₀ : s₀ ∈ Lh) :
    U (s₀ + 2 * π * I) ≠ U s₀ := by
  intro hcon
  have hPc : Convex ℝ Lh := convex_halfSpace_re_lt _
  have hPper : ∀ z ∈ Lh, z + 2 * π * I ∈ Lh := fun z hz => by
    change (z + 2 * π * I).re < 0
    have : (z + 2 * π * I).re = z.re := by simp
    rw [this]; exact hz
  have hper : ∀ z ∈ Lh, U (z + 2 * π * I) = U z := lift_eq hPc.isPreconnected
    (hUd.continuousOn.comp (by fun_prop) hPper) hUd.continuousOn
    (fun z hz=>B.inj_near (mem_ball_zero_iff.1 (hUm (hPper z hz))))
    (fun z hz => by rw [hUe _ (hPper _ hz), hUe _ hz, exp_add, exp_two_pi_mul_I, mul_one]) hs₀ hcon
  have hperN : ∀ (n : ℕ), ∀ z ∈ Lh, U (z + n * (2 * π * I)) = U z ∧ z + n * (2 * π * I) ∈ Lh := fun n => by
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      obtain ⟨a1, a2⟩ := ih z hz
      have e1 : z + (n + 1 : ℕ) * (2 * π * I) = z + n * (2 * π * I) + 2 * π * I := by push_cast; ring
      rw [e1, hper _ a2, a1]; exact ⟨rfl, hPper _ a2⟩
  have hexpeq : ∀ z ∈ Lh, ∀ z' ∈ Lh, exp z = exp z' → U z = U z' := fun z hz z' hz' h => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [hn]; push_cast; exact (hperN m z' hz').1
    · have : z' = z + m * (2 * π * I) := by rw [hn]; push_cast; ring
      rw [this]; exact ((hperN m z hz).1).symm
  have hlogP : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, log y ∈ Lh := fun y hy => by
    change (log y).re < 0
    rw [log_re]
    exact Real.log_neg (norm_pos_iff.2 hy.2) (mem_ball_zero_iff.1 hy.1)
  set Ψ : ℂ → ℂ := fun y => U (log y) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 1 \ {0}) := fun y hy => by
    have hy0 : y ≠ 0 := hy.2
    set Lg : ℂ → ℂ := fun x => log (x / y) + log y with hLg
    have hLy : Lg y = log y := by simp [hLg, div_self hy0]
    have hLd : DifferentiableAt ℂ Lg y := by
      refine DifferentiableAt.add_const _ (DifferentiableAt.clog (by fun_prop) ?_)
      rw [div_self hy0]; exact one_mem_slitPlane
    have hΦy : DifferentiableAt ℂ U (Lg y) := by rw [hLy]; exact hUd.differentiableAt (isOpen_Lh.mem_nhds (hlogP y hy))
    refine DifferentiableAt.differentiableWithinAt ((hΦy.comp y hLd).congr_of_eventuallyEq ?_)
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds hy, hLd.continuousAt.preimage_mem_nhds (by rw [hLy]; exact isOpen_Lh.mem_nhds (hlogP y hy))]
      with x hx hx'
    refine hexpeq _ (hlogP x hx) _ hx' ?_
    rw [exp_log hx.2, hLg, exp_add, exp_log hy0, exp_log (div_ne_zero hx.2 hy0), div_mul_cancel₀ _ hy0]
  have hΨD : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, Ψ y ∈ ball (0 : ℂ) 1 := fun y hy => hUm (hlogP y hy)
  have hΨπ : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, ϖ (Ψ y) = Φ y := fun y hy => by
    simp only [hΨ]; rw [hUe _ (hlogP y hy), exp_log hy.2]
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) one_pos) hΨd
    ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (mem_ball_zero_iff.1 (hΨD y hy)).le⟩
  set Ψ' := Function.update Ψ 0 (limUnder (𝓝[≠] 0) Ψ) with hΨ'
  have hΨ'ne : ∀ y, y ≠ 0 → Ψ' y = Ψ y := fun y hy => Function.update_of_ne hy _ _
  have hcw : ContinuousAt Ψ' 0 := hrem.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)
  have hpun : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ ball (0 : ℂ) 1 \ {0} := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00)] with y a b using ⟨b, a⟩
  have hw1 : ‖Ψ' 0‖ ≤ 1 := by
    refine le_of_tendsto (hcw.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [hpun] with y hy
    rw [hΨ'ne y hy.2]; exact (mem_ball_zero_iff.1 (hΨD y hy)).le
  have hle : ∀ y : ℂ, ‖y‖ < 1 → ‖Ψ' y‖ ≤ 1 := fun y hy => by
    by_cases h : y = 0
    · rw [h]; exact hw1
    · rw [hΨ'ne y h]; exact (mem_ball_zero_iff.1 (hΨD y ⟨mem_ball_zero_iff.2 hy, h⟩)).le
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hw2 : ‖Ψ' 0‖ < 1 := GeneralMultibrot.UnboundedCenterPick.lt_of_le hrem hle (v := 1 / 2) (mem_ball_zero_iff.1 hhalf) (by
    rw [hΨ'ne _ (by norm_num)]; exact mem_ball_zero_iff.1 (hΨD _ ⟨hhalf, by simp⟩)) (by simp)
  have hlim : Tendsto (fun y => ϖ (Ψ' y)) (𝓝[≠] 0) (𝓝 (ϖ (Ψ' 0))) :=
    (((B.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw2))).hasDerivAt).continuousAt.tendsto.comp hcw.tendsto).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun y => ϖ (Ψ' y)) (𝓝[≠] 0) (𝓝 (Φ 0)) := by
    refine Tendsto.congr' ?_ ((hΦc.continuousAt (isOpen_ball.mem_nhds h00)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hpun] with y hy
    rw [hΨ'ne y hy.2, hΨπ y hy]
  have h4 := tendsto_nhds_unique hlim hlim2
  exact B.maps (mem_ball_zero_iff.2 hw2) (by rw [h4]; exact hΦ0)

/-- along a vertical segment in `Re s ≤ -1` the defect changes at most by a factor `5/2` on each length `1/3` -/
lemma defect_chain {U : ℂ → ℂ} (hUd : DifferentiableOn ℂ U Lh) (hUm : MapsTo U Lh (ball 0 1)) {s : ℂ} (hs : s.re ≤ -1) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 3) (m : ℕ) : (2 / 5) ^ m * (1 - ‖U s‖) ≤ 1 - ‖U (s + m * (τ * I))‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    set t := s + m * (τ * I) with ht
    have htr : t.re = s.re := by simp [ht]
    have htL : t ∈ Lh := by change t.re < 0; linarith
    have hm : ∀ z ∈ ball (0 : ℂ) 1, t + z ∈ Lh := fun z hz => by
      have h2 := (abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).2
      change (t + z).re < 0; rw [add_re]; linarith
    have h2 := (defect_cmp (h := fun z => U (t + z)) (hUd.comp (by fun_prop) hm) (fun z hz => hUm (hm z hz)) (z := τ * I) (by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h0]; exact h1)).2
    simp only [add_zero] at h2
    have e1 : s + ((m + 1 : ℕ) : ℂ) * (τ * I) = t + τ * I := by rw [ht]; push_cast; ring
    rw [e1, pow_succ]; linarith

/-- "No point of `π(𝔻_{a/2})` has small internal modulus, since through such a point there is a nontrivial loop of bounded length." -/
lemma defect_deep {W : Set ℂ} {ϖ : ℂ → ℂ} (B : Univ Wᶜ ϖ) {Φ U : ℂ → ℂ} (hΦc : ContinuousOn Φ (ball 0 1)) (hΦ0 : Φ 0 ∈ W)
    (hUd : DifferentiableOn ℂ U Lh) (hUm : MapsTo U Lh (ball 0 1)) (hUe : ∀ s ∈ Lh, ϖ (U s) = Φ (exp s)) {ε : ℝ} (hε : 0 < ε)
    (hinj : InjOn ϖ (ball 0 (1 - ε))) {s : ℂ} (hs : s.re ≤ -1) : 1 - ‖U s‖ ≤ (5 / 2) ^ 19 * ε := by
  by_contra! hc
  have hsL : s ∈ Lh := by change s.re < 0; linarith
  have hπ := Real.pi_lt_d2
  have h1 := defect_chain hUd hUm hs (τ := 2 * π / 19) (by positivity) (by linarith) 19
  have e1 : s + ((19 : ℕ) : ℂ) * (((2 * π / 19 : ℝ) : ℂ) * I) = s + 2 * π * I := by push_cast; ring
  rw [e1] at h1
  have h2 : ε < (2 / 5) ^ 19 * (1 - ‖U s‖) := by
    calc ε = (2 / 5) ^ 19 * ((5 / 2) ^ 19 * ε) := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ < _ := by gcongr
  have h3 : ε < 1 - ‖U s‖ := by
    refine lt_of_le_of_lt ?_ hc
    exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have hs2 : s + 2 * π * I ∈ Lh := by change (s + 2 * π * I).re < 0; simp; linarith
  refine no_closed_lift B hΦc hΦ0 hUd hUm hUe hsL (hinj (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith)) ?_)
  rw [hUe _ hs2, hUe _ hsL, exp_add, exp_two_pi_mul_I, mul_one]

/-! ## 5. Lemma 12.2 for one basin -/

/-- the crossing estimate: `|g'(σ)| σ < 2 M √(1 - |g|)` keeps `√(1 - |g|)` above `β₀ / 2` -/
lemma barrier {g g' : ℝ → ℂ} {σ₀ β₀ M : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ < 1) (hβ₀ : 0 < β₀) (hM : 0 < M) (hl : M * (-Real.log σ₀) ≤ β₀ / 2)
    (hd : ∀ σ ∈ Icc σ₀ 1, HasDerivAt g (g' σ) σ) (hs : ‖g σ₀‖ ≤ 1 - β₀ ^ 2)
    (hb : ∀ σ ∈ Icc σ₀ 1, ∀ β : ℝ, β₀ / 2 ≤ β → 1 - ‖g σ‖ = β ^ 2 → ‖g' σ‖ * σ < 2 * β * M) : ‖g 1‖ ≤ 1 - (β₀ / 2) ^ 2 := by
  set β : ℝ → ℝ := fun σ => β₀ - M * (Real.log σ - Real.log σ₀) with hβ
  have hβl : ∀ σ ∈ Icc σ₀ 1, β₀ / 2 ≤ β σ := fun σ hσ => by
    have l1 : Real.log σ ≤ 0 := Real.log_nonpos (by linarith [hσ.1]) hσ.2
    have l2 : M * (Real.log σ - Real.log σ₀) ≤ M * (-Real.log σ₀) := by gcongr; linarith
    simp only [hβ]; linarith
  have hend := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := σ₀) (b := 1) (f := g)
    (f' := g') (B := fun σ => 1 - β σ ^ 2) (B' := fun σ => 2 * β σ * (M / σ))
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (hd σ ⟨hσ.1, hσ.2.le⟩).hasDerivWithinAt)
    (by simp only [hβ, sub_self, mul_zero, sub_zero]; exact hs)
    (fun σ hσ => by
      have h0 : σ ≠ 0 := by linarith [hσ.1]
      simp only [hβ]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h0)))
    (fun σ hσ => by
      have h0 : σ ≠ 0 := by linarith [hσ.1]
      have d1 : HasDerivAt β (-(M * σ⁻¹)) σ := by
        simpa using (((Real.hasDerivAt_log h0).sub_const (Real.log σ₀)).const_mul M).const_sub β₀
      have d2 := (d1.pow 2).const_sub 1
      refine (d2.congr_deriv ?_).hasDerivWithinAt
      simp; left; ring)
    (fun σ hσ he => by
      have hσ0 : 0 < σ := by linarith [hσ.1]
      have h2 := hb σ ⟨hσ.1, hσ.2.le⟩ (β σ) (hβl σ ⟨hσ.1, hσ.2.le⟩) (by rw [he]; ring)
      rw [← mul_div_assoc, lt_div_iff₀ hσ0]; exact h2) (x := 1) ⟨h1.le, le_rfl⟩
  refine hend.trans ?_
  have := hβl 1 ⟨h1.le, le_rfl⟩
  have : (β₀ / 2) ^ 2 ≤ β 1 ^ 2 := by gcongr
  linarith

lemma path_deriv {U : ℂ → ℂ} (hUd : DifferentiableOn ℂ U Lh) {σ θ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun σ : ℝ => U (-(σ : ℂ) + θ * I)) (-deriv U (-(σ : ℂ) + θ * I)) σ := by
  have hL : -(σ : ℂ) + θ * I ∈ Lh := by change (-(σ : ℂ) + θ * I).re < 0; simp; exact hσ
  have d1 : HasDerivAt (fun z : ℂ => -z + θ * I) (-1) (σ : ℂ) := (hasDerivAt_id' (σ : ℂ)).neg.add_const (θ * I)
  have d2 : HasDerivAt U (deriv U (-(σ : ℂ) + θ * I)) (-(σ : ℂ) + θ * I) := (hUd.differentiableAt (isOpen_Lh.mem_nhds hL)).hasDerivAt
  have d3 : HasDerivAt (fun z : ℂ => U (-z + θ * I)) (deriv U (-(σ : ℂ) + θ * I) * (-1)) (σ : ℂ) := HasDerivAt.comp (h₂ := U) (σ : ℂ) d2 d1
  rw [mul_neg_one] at d3
  exact d3.comp_ofReal


end GeneralMultibrot.UnboundedTransport122Barrier
