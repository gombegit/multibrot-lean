/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/OuterB.lean
Sections 1–3. Degree-independent analytic arc graph and its actual outer
Jordan boundary with perimeter bound. -/
module
public import GeneralMultibrot.UnboundedPLYLoopMetric
public import GeneralMultibrot.CanonicalWinding

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.UnboundedOuterBoundaryGraph
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.UnboundedCuspTheory (lam)
open GeneralMultibrot.UnboundedPLYLoopMetric (len)
set_option maxHeartbeats 4000000

/-- A regular piecewise smooth curve, with nonvanishing derivative on each piece. -/
def PwSmooth (J : ℝ → ℂ) : Prop := ContinuousOn J (Icc 0 1) ∧ ∃ T : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Disjoint (Ioo a b) (T : Set ℝ) →
  ContDiffOn ℝ 1 J (Icc a b) ∧ ∀ t ∈ Icc a b, derivWithin J (Icc a b) t ≠ 0

lemma PwSmooth.toLoopMetric {J:ℝ→ℂ} (h:PwSmooth J):UnboundedPLYLoopMetric.PwSmooth J:=by
  obtain ⟨hc,T,hT⟩:=h
  exact ⟨hc,T,fun a b ha hab hb hd=>(hT a b ha hab hb hd).1⟩

/-- Actual unbounded component of the complement of the closure of a bounded domain. -/
def outer (V : Set ℂ) : Set ℂ := {z | z ∈ (closure V)ᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn (closure V)ᶜ z)}

lemma sub_of_frontier {S O : Set ℂ} (hS : IsPreconnected S) (hO : IsOpen O) (hm : (S ∩ O).Nonempty) (hd : ∀ z ∈ S, z ∉ frontier O) : S ⊆ O :=
  hS.subset_left_of_subset_union hO isClosed_closure.isOpen_compl (disjoint_left.2 fun _ hz hz' => hz' (subset_closure hz))
    (fun z hz => by
      by_cases h : z ∈ O
      · exact Or.inl h
      · exact Or.inr fun hc => hd z hz ⟨hc, by rwa [hO.interior_eq]⟩) hm

/-- the outer region does not meet a bounded open set whose boundary lies in `V` -/
lemma outer_disjoint {V O : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hf : frontier O ⊆ V) : Disjoint (closure (outer V)) O := by
  rw [disjoint_comm, disjoint_left]
  intro z hz hzc
  obtain ⟨x, hx, hxo⟩ := mem_closure_iff.1 hzc O hO hz
  refine hxo.2 (hOb.subset ?_)
  exact sub_of_frontier isPreconnected_connectedComponentIn hO ⟨x, mem_connectedComponentIn hxo.1, hx⟩ fun v hv hvf =>
    connectedComponentIn_subset _ _ hv (subset_closure (hf hvf))


section PartJump

/-! ## 1. The winding number jumps by one across an arc -/

lemma wind_int {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {q : ℂ} (hq : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) :
    ∃ n : ℤ, wind J q = n := by
  obtain ⟨L, h1, h2⟩ := exists_log_path hJ hq
  have h3 := wind_eq h1 h2
  have h4 : exp (L 1) = exp (L 0) := by rw [h2 1 (by simp), h2 0 (by simp), h01]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h4
  refine ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (h3.symm.trans ?_)⟩
  rw [hn]; ring

/-- the difference quotient of a holomorphic function is jointly continuous -/
lemma dslope_cont {Q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hQ : DifferentiableOn ℂ Q O) {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) :
    ContinuousAt (fun z : ℂ × ℂ => dslope Q z.1 z.2) (x, y) := by
  rcases eq_or_ne y x with rfl | hne
  · have hs := (hQ.analyticAt (hO.mem_nhds hy)).hasStrictDerivAt
    have hdc : ContinuousAt (deriv Q) y := (hQ.analyticAt (hO.mem_nhds hy)).deriv.continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := hs.hasStrictFDerivAt.isLittleO.def (half_pos hε)
    have h2 := (hdc.comp (f := Prod.fst) (x := (y, y)) continuousAt_fst).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [h1, h2] with z h1 h2
    simp only [dslope_same]
    rcases eq_or_ne z.2 z.1 with h | h
    · rw [h, dslope_same]; exact h2
    · rw [dslope_of_ne _ h, slope_def_field, dist_eq_norm]
      have h3 : z.1 - z.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      have h3' : z.2 - z.1 ≠ 0 := sub_ne_zero.2 h
      have h4 : (Q z.2 - Q z.1) / (z.2 - z.1) - deriv Q y = (Q z.1 - Q z.2 - (z.1 - z.2) • deriv Q y) / (z.1 - z.2) := by
        rw [smul_eq_mul]; field_simp; ring
      have h1 : ‖Q z.1 - Q z.2 - (z.1 - z.2) • deriv Q y‖ ≤ ε / 2 * ‖z.1 - z.2‖ := by simpa using h1
      rw [h4, norm_div]
      refine lt_of_le_of_lt (div_le_of_le_mul₀ (norm_nonneg _) (half_pos hε).le h1) (half_lt_self hε)
  · have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 (x, y), z.2 ≠ z.1 := by
      have : IsOpen {z : ℂ × ℂ | z.2 ≠ z.1} := isOpen_ne_fun continuous_snd continuous_fst
      exact this.mem_nhds hne
    have hc : ContinuousAt (fun z : ℂ × ℂ => (Q z.2 - Q z.1) / (z.2 - z.1)) (x, y) := by
      refine ContinuousAt.div₀ (ContinuousAt.sub ?_ ?_) (by fun_prop) (sub_ne_zero.2 hne)
      · exact ContinuousAt.comp (f := Prod.snd) (x := (x, y)) (hQ.continuousOn.continuousAt (hO.mem_nhds hy)) continuousAt_snd
      · exact ContinuousAt.comp (f := Prod.fst) (x := (x, y)) (hQ.continuousOn.continuousAt (hO.mem_nhds hx)) continuousAt_fst
    refine hc.congr (h1.mono fun z hz => ?_)
    simp only
    rw [dslope_of_ne _ hz, slope_def_field]

lemma dslope_ne {Q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hQ : DifferentiableOn ℂ Q O) (hi : InjOn Q O) {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) :
    dslope Q x y ≠ 0 := by
  rcases eq_or_ne y x with rfl | hne
  · rw [dslope_same]; exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hO hQ hi hy
  · rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun h => hne (hi hy hx h)) (sub_ne_zero.2 hne)

lemma log_small {r : ℂ} (h : ‖r - 1‖ ≤ 1 / 100) : ‖log r‖ ≤ 1 / 50 ∧ r ∈ slitPlane := by
  have h1 := norm_log_one_add_half_le_self (z := r - 1) (by linarith)
  rw [add_sub_cancel] at h1
  refine ⟨by linarith, ?_⟩
  have := mem_slitPlane_of_norm_lt_one (z := r - 1) (by linarith)
  rwa [add_sub_cancel] at this

/-- two logarithms of a function that is near `1` on an interval -/
lemma incr_small {Λ r : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hΛ : ContinuousOn Λ (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (he : ∀ t ∈ Icc a b, exp (Λ t) = r t) (h1 : ∀ t ∈ Icc a b, ‖r t - 1‖ ≤ 1 / 100) : ‖Λ b - Λ a‖ ≤ 1 / 25 := by
  have hs := fun t ht => log_small (h1 t ht)
  have h2 : ContinuousOn (fun t => log (r t)) (Icc a b) := hr.clog fun t ht => (hs t ht).2
  have h3 := log_unique isPreconnected_Icc hΛ h2 (fun t ht => by rw [he t ht, exp_log (slitPlane_ne_zero (hs t ht).2)])
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith [(hs a (left_mem_Icc.2 hab)).1, (hs b (right_mem_Icc.2 hab)).1]

/-- the argument along a segment of the imaginary axis -/
lemma exp_arctan {η y : ℝ} (hη : 0 < η) : exp ((π - 2 * Real.arctan (y / η) : ℝ) * I) = (y * I - η) / (y * I + η) := by
  set T := Real.arctan (y / η) with hT
  have hc := Real.cos_arctan_pos (y / η)
  have hs : Real.sin T * η = y * Real.cos T := by
    have := Real.tan_arctan (y / η)
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hη.ne'] at this
    exact this
  have hne : (y * I + η : ℂ) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; exact hη.ne' this
  rw [eq_div_iff hne, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_two_mul', Real.sin_two_mul]
  have hq := Real.sin_sq_add_cos_sq T
  have hcne : Real.cos T ≠ 0 := hc.ne'
  have hy : y = Real.sin T * η / Real.cos T := by rw [eq_div_iff hcne]; exact hs.symm
  have g1 : -(Real.cos T ^ 2 - Real.sin T ^ 2) * η - 2 * Real.sin T * Real.cos T * y = -η := by rw [hy]; field_simp; linear_combination -hq
  have g2 : -(Real.cos T ^ 2 - Real.sin T ^ 2) * y + 2 * Real.sin T * Real.cos T * η = y := by
    rw [hy]; field_simp; linear_combination Real.sin T * hq
  have g1' := congrArg (fun x : ℝ => (x : ℂ)) g1
  have g2' := congrArg (fun x : ℝ => (x : ℂ)) g2
  push_cast at g1' g2' ⊢
  linear_combination g1' + I * g2' + 2 * sin (T : ℂ) * cos (T : ℂ) * y * I_sq

theorem jump {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {Q : ℂ → ℂ} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ')
    (hQ : DifferentiableOn ℂ Q (ball 0 δ')) (hQi : InjOn Q (ball 0 δ')) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (h1 : t₂ ≤ 1)
    {y : ℝ → ℝ} (hy : ContinuousOn y (Icc t₁ t₂)) (hy1 : y t₁ = -δ) (hy2 : y t₂ = δ) (hyb : ∀ t ∈ Icc t₁ t₂, |y t| ≤ δ)
    (hJy : ∀ t ∈ Icc t₁ t₂, J t = Q (y t * I)) (hoff : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo t₁ t₂ → J t ≠ Q 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ Q η ∧ J t ≠ Q (-η)) ∧ wind J (Q (-η)) - wind J (Q η) = 1 := by
  have hOo : IsOpen (ball (0 : ℂ) δ') := isOpen_ball
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) δ' := mem_ball_self (by linarith)
  have hsub : Icc t₁ t₂ ⊆ Icc 0 1 := Icc_subset_Icc h0 h1
  have hQ0 : ContinuousAt Q 0 := hQ.continuousOn.continuousAt (hOo.mem_nhds h00)
  -- the rest of the curve is far from `Q 0`
  obtain ⟨d, hd, hfar⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo t₁ t₂ → d ≤ ‖J t - Q 0‖ := by
    have hK : IsCompact (Icc (0 : ℝ) 1 \ Ioo t₁ t₂) := isCompact_Icc.diff isOpen_Ioo
    obtain ⟨t, ht, hm⟩ := hK.exists_isMinOn ⟨0, by simp, fun h => by linarith [h.1]⟩
      ((hJ.mono sdiff_subset).sub (continuousOn_const (c := Q 0))).norm
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hoff t ht.1 ht.2)), fun s hs hs' => hm ⟨hs, hs'⟩⟩
  have hc0 : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝 0) (𝓝 0) := by simpa using continuous_ofReal.tendsto 0
  have hcn : Tendsto (fun η : ℝ => (-η : ℂ)) (𝓝 0) (𝓝 0) := by have := hc0.neg; rwa [neg_zero] at this
  have e1 : ∀ᶠ η : ℝ in 𝓝 0, ‖Q η - Q 0‖ < d / 1000 := by
    have := (hQ0.tendsto.comp hc0).eventually (Metric.ball_mem_nhds _ (show 0 < d / 1000 by positivity))
    simpa [dist_eq_norm] using this
  have e2 : ∀ᶠ η : ℝ in 𝓝 0, ‖Q (-η) - Q 0‖ < d / 1000 := by
    have := (hQ0.tendsto.comp hcn).eventually (Metric.ball_mem_nhds _ (show 0 < d / 1000 by positivity))
    simpa [dist_eq_norm] using this
  have e3 : ∀ᶠ η : ℝ in 𝓝 0, |η| < δ' := by
    have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0 : ℝ)| < δ' by rw [abs_zero]; linarith)); exact this
  -- the quotient on the arc
  have hyO : ∀ s ∈ Icc (-δ) δ, (s * I : ℂ) ∈ ball (0 : ℂ) δ' := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real]
    exact (abs_le.2 hs).trans_lt hδ'
  have e4 : ∀ᶠ η : ℝ in 𝓝 0, ∀ s ∈ Icc (-δ) δ, ‖dslope Q (s * I) η / dslope Q (s * I) (-η) - 1‖ < 1 / 100 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have g1 : ContinuousAt (fun z : ℝ × ℝ => dslope Q (z.2 * I) z.1) (0, s) := by
      have := dslope_cont hOo hQ (hyO s hs) h00
      exact ContinuousAt.comp_of_eq (f := fun z : ℝ × ℝ => ((z.2 * I : ℂ), (z.1 : ℂ))) this (by fun_prop) (by simp)
    have g2 : ContinuousAt (fun z : ℝ × ℝ => dslope Q (z.2 * I) (-z.1)) (0, s) := by
      have := dslope_cont hOo hQ (hyO s hs) h00
      exact ContinuousAt.comp_of_eq (f := fun z : ℝ × ℝ => ((z.2 * I : ℂ), (-z.1 : ℂ))) this (by fun_prop) (by simp)
    have hne := dslope_ne hOo hQ hQi (hyO s hs) h00
    have g3 := (g1.div₀ g2 (by simpa using hne)).sub (continuousAt_const (y := (1 : ℂ)))
    have g4 := g3.norm.tendsto
    have e0 : ‖dslope Q (s * I) ((0 : ℝ) : ℂ) / dslope Q (s * I) (-((0 : ℝ) : ℂ)) - 1‖ = 0 := by rw [ofReal_zero, neg_zero, div_self hne]; simp
    have g5 : Tendsto (fun z : ℝ × ℝ => ‖dslope Q (z.2 * I) z.1 / dslope Q (z.2 * I) (-z.1) - 1‖) (𝓝 (0, s)) (𝓝 0) :=
      g4.trans (le_of_eq (congrArg 𝓝 e0))
    exact g5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  have e5 : ∀ᶠ η : ℝ in 𝓝[>] 0, π / 2 - 1 / 100 < Real.arctan (δ / η) := by
    have h2 : Tendsto (fun η : ℝ => δ / η) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
    have h3 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
    exact h3.eventually (lt_mem_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3, nhdsWithin_le_nhds e4, e5, self_mem_nhdsWithin]
    with η e1 e2 e3 e4 e5 hη
  have hη : 0 < η := hη
  have hηO : (η : ℂ) ∈ ball (0 : ℂ) δ' := by rw [mem_ball_zero_iff, norm_real]; exact e3
  have hηO' : (-η : ℂ) ∈ ball (0 : ℂ) δ' := by rw [mem_ball_zero_iff, norm_neg, norm_real]; exact e3
  have hyI : ∀ t ∈ Icc t₁ t₂, y t ∈ Icc (-δ) δ := fun t ht => abs_le.1 (hyb t ht)
  have hoff2 : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ Q η ∧ J t ≠ Q (-η) := fun t ht => by
    by_cases h : t ∈ Ioo t₁ t₂
    · have ht' := Ioo_subset_Icc_self h
      rw [hJy t ht']
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg re (hQi (hyO _ (hyI t ht')) hηO h); simp at this; exact hη.ne this
      · have := congrArg re (hQi (hyO _ (hyI t ht')) hηO' h); simp at this; exact hη.ne' this
    · have h2 := hfar t ht h
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;> rw [h3] at h2 <;> linarith
  refine ⟨hoff2, ?_⟩
  obtain ⟨L, l1, l2⟩ := exists_log_path hJ fun t ht => (hoff2 t ht).1
  obtain ⟨L', l1', l2'⟩ := exists_log_path hJ fun t ht => (hoff2 t ht).2
  have w1 := wind_eq l1 l2
  have w2 := wind_eq l1' l2'
  obtain ⟨m, hm⟩ := wind_int hJ h01 fun t ht => (hoff2 t ht).1
  obtain ⟨m', hm'⟩ := wind_int hJ h01 fun t ht => (hoff2 t ht).2
  set Λ : ℝ → ℂ := fun t => L t - L' t with hΛ
  set r : ℝ → ℂ := fun t => (J t - Q η) / (J t - Q (-η)) with hr
  have hΛc : ContinuousOn Λ (Icc 0 1) := l1.sub l1'
  have hrc : ContinuousOn r (Icc 0 1) := (hJ.sub continuousOn_const).div₀ (hJ.sub continuousOn_const) fun t ht => sub_ne_zero.2 (hoff2 t ht).2
  have hΛe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Λ t) = r t := fun t ht => by simp only [hΛ, hr]; rw [exp_sub, l2 t ht, l2' t ht]
  have hrs : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo t₁ t₂ → ‖r t - 1‖ ≤ 1 / 100 := fun t ht h => by
    have h2 := hfar t ht h
    have h3 : r t - 1 = (Q (-η) - Q η) / (J t - Q (-η)) := by
      have := sub_ne_zero.2 (hoff2 t ht).2
      simp only [hr]; field_simp; ring
    have h4 : ‖Q (-η) - Q η‖ ≤ d / 500 := by
      have : Q (-η) - Q η = (Q (-η) - Q 0) - (Q η - Q 0) := by ring
      rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
    have h5 : d / 2 ≤ ‖J t - Q (-η)‖ := by
      have : J t - Q 0 = (J t - Q (-η)) + (Q (-η) - Q 0) := by ring
      rw [this] at h2; have := norm_add_le (J t - Q (-η)) (Q (-η) - Q 0); linarith
    rw [h3, norm_div, div_le_iff₀ (by linarith)]; linarith
  have i1 := incr_small h0 (hΛc.mono (Icc_subset_Icc le_rfl (by linarith))) (hrc.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun t ht => hΛe t ⟨ht.1, by linarith [ht.2]⟩) fun t ht => hrs t ⟨ht.1, by linarith [ht.2]⟩ fun h => by linarith [h.1, ht.2]
  have i3 := incr_small h1 (hΛc.mono (Icc_subset_Icc (by linarith) le_rfl)) (hrc.mono (Icc_subset_Icc (by linarith) le_rfl))
    (fun t ht => hΛe t ⟨by linarith [ht.1], ht.2⟩) fun t ht => hrs t ⟨by linarith [ht.1], ht.2⟩ fun h => by linarith [h.2, ht.1]
  -- the arc
  set k : ℝ → ℂ := fun t => dslope Q (y t * I) η / dslope Q (y t * I) (-η) with hk
  have hrk : ∀ t ∈ Icc t₁ t₂, r t = exp ((π - 2 * Real.arctan (y t / η) : ℝ) * I) * k t := fun t ht => by
    rw [exp_arctan hη]
    have hyt := hyO _ (hyI t ht)
    have n1 : (η : ℂ) ≠ y t * I := fun h => by have := congrArg re h; simp at this; exact hη.ne' this
    have n2 : (-η : ℂ) ≠ y t * I := fun h => by have := congrArg re h; simp at this; exact hη.ne' this
    have n3 := sub_ne_zero.2 (hoff2 t (hsub ht)).2
    rw [hJy t ht] at n3
    simp only [hr, hk]
    rw [dslope_of_ne _ n1, dslope_of_ne _ n2, slope_def_field, slope_def_field, hJy t ht]
    have n1' := sub_ne_zero.2 n1
    have n2' := sub_ne_zero.2 n2
    have n4 : (y t * I + η : ℂ) ≠ 0 := fun h => n2' (by linear_combination -h)
    have n5 : Q (-η) - Q (y t * I) ≠ 0 := fun h => n3 (by linear_combination -h)
    field_simp
    ring
  have hAc : ContinuousOn (fun t => ((π - 2 * Real.arctan (y t / η) : ℝ) * I : ℂ)) (Icc t₁ t₂) := by
    refine (continuous_ofReal.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul ?_))).mul continuousOn_const
    exact Real.continuous_arctan.comp_continuousOn (hy.div_const η)
  have hkc : ContinuousOn k (Icc t₁ t₂) := by
    have : ContinuousOn (fun t => r t / exp ((π - 2 * Real.arctan (y t / η) : ℝ) * I)) (Icc t₁ t₂) :=
      (hrc.mono hsub).div₀ hAc.cexp fun t _ => exp_ne_zero _
    refine this.congr fun t ht => ?_
    simp only []; rw [hrk t ht, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have i2 := incr_small (Λ := fun t => Λ t - (π - 2 * Real.arctan (y t / η) : ℝ) * I) h12.le ((hΛc.mono hsub).sub hAc) hkc
    (fun t ht => by rw [exp_sub, hΛe t (hsub ht), hrk t ht, mul_div_cancel_left₀ _ (exp_ne_zero _)]) fun t ht => (e4 _ (hyI t ht)).le
  simp only [hy1, hy2, neg_div, Real.arctan_neg] at i2
  have htot : ‖(Λ 1 - Λ 0) + 2 * π * I‖ < 1 := by
    have h2 : (Λ 1 - Λ 0) + 2 * π * I = (Λ 1 - Λ t₂) + ((Λ t₂ - (π - 2 * Real.arctan (δ / η) : ℝ) * I) - (Λ t₁ - (π - 2 * -Real.arctan (δ / η) : ℝ) * I))
        + (Λ t₁ - Λ 0) + ((4 * (π / 2 - Real.arctan (δ / η)) : ℝ) : ℂ) * I := by push_cast; ring
    have h3 : ‖((4 * (π / 2 - Real.arctan (δ / η)) : ℝ) : ℂ) * I‖ ≤ 1 / 25 := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith [Real.arctan_lt_pi_div_two (δ / η)])]
      linarith
    rw [h2]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) ?_
    linarith
  have h2 : (Λ 1 - Λ 0) + 2 * π * I = ((2 * π * (m - m' + 1 : ℤ) : ℝ) : ℂ) * I := by
    simp only [hΛ]
    push_cast; rw [← hm, ← hm']; linear_combination w1 - w2
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at htot
  have h3 : |((m - m' + 1 : ℤ) : ℝ)| < 1 := by
    have := Real.pi_gt_three
    have h5 := abs_nonneg ((m - m' + 1 : ℤ) : ℝ)
    nlinarith
  have h4 : m - m' + 1 = 0 := by
    have : |m - m' + 1| < 1 := by exact_mod_cast h3
    rwa [Int.abs_lt_one_iff] at this
  rw [hm, hm']
  have : (m' : ℂ) - m = ((m' - m : ℤ) : ℂ) := by push_cast; ring
  rw [this, show m' - m = 1 by omega]; simp

/-- the outside of a disk is connected -/
lemma far_conn {R : ℝ} (hR : 0 < R) : IsConnected {z : ℂ | R < ‖z‖} := by
  have : {z : ℂ | R < ‖z‖} = exp '' {z | Real.log R < z.re} := by
    ext z; constructor
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
      exact ⟨log z, by rw [mem_ofPred_eq, log_re]; exact Real.log_lt_log hR (show R < ‖z‖ from hz), exp_log hz0⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, norm_exp]; exact (Real.log_lt_iff_lt_exp hR).1 hw
  rw [this]
  have h1 : IsConnected {z : ℂ | Real.log R < z.re} :=
    ⟨⟨(Real.log R + 1 : ℝ), show Real.log R < ((Real.log R + 1 : ℝ) : ℂ).re by rw [ofReal_re]; linarith⟩, (convex_halfSpace_re_gt _).isPreconnected⟩
  exact h1.image _ continuous_exp.continuousOn

lemma wind_far {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {R : ℝ} (hR : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    wind J z = 0 := by
  have hz0 : z ≠ 0 := fun h => by
    have := hR 0 (by simp); rw [h, norm_zero] at hz; linarith [norm_nonneg (J 0)]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - J t / z ∈ slitPlane := fun t ht => by
    have h1 : ‖-(J t / z)‖ < 1 := by rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hz0)]; linarith [hR t ht]
    have := mem_slitPlane_of_norm_lt_one h1; rwa [← sub_eq_add_neg] at this
  have h1 : ContinuousOn (fun t => log (-z) + log (1 - J t / z)) (Icc 0 1) :=
    continuousOn_const.add ((continuousOn_const.sub (hJ.div_const z)).clog hs)
  have h2 := wind_eq h1 (q := z) (J := J) fun t ht => by
    rw [exp_add, exp_log (neg_ne_zero.2 hz0), exp_log (slitPlane_ne_zero (hs t ht))]; field_simp; ring
  simp only [h01, sub_self] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left two_pi_I_ne_zero

end PartJump

section PartGraph

/-! ## 2. The outer boundary of a domain that is bounded by finitely many analytic closed curves -/

/-- the parameter `θ` of the curve `i` belongs to a multiple point of the curves `θ ↦ q i (θ i)` -/
def Dbl {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) (θ : ℝ) : Prop :=
  ∃ (j : ι) (θ' : ℝ), q i (θ * I) = q j (θ' * I) ∧ ¬ (i = j ∧ ∃ n : ℤ, θ' = θ + n * (2 * π))

/-- Finitely many closed curves `θ ↦ q i (θ i)` of period `2π`, where `q i` is holomorphic and locally injective near the imaginary axis, with
finitely many multiple points, and a bounded domain `V` whose boundary lies on the curves and that contains the points `q i z`, `Re z < 0`. -/
structure Sys {ι : Type*} (q : ι → ℂ → ℂ) (ε : ℝ) (V : Set ℂ) : Prop where
  pos : 0 < ε
  diff : ∀ i, DifferentiableOn ℂ (q i) {z | z.re < ε}
  dne : ∀ i z, z.re < ε → deriv (q i) z ≠ 0
  inn : ∀ i z, z.re < 0 → q i z ∈ V
  op : IsOpen V
  conn : IsPreconnected V
  bdd : Bornology.IsBounded V
  front : ∀ z ∈ frontier V, ∃ i, ∃ θ : ℝ, z = q i (θ * I)
  per : ∀ i (θ : ℝ), q i ((θ + 2 * π : ℝ) * I) = q i (θ * I)
  fin : ∀ i, {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ Dbl q i θ}.Finite

/-- a square about `θ i` -/
def Bx (θ δ : ℝ) : Set ℂ := {z | |z.re| < δ ∧ |z.im - θ| < δ}

lemma Bx_open (θ δ : ℝ) : IsOpen (Bx θ δ) := by
  have h1 : IsOpen {z : ℂ | |z.re| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {z : ℂ | |z.im - θ| < δ} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

lemma Bx_mono {θ δ δ' : ℝ} (h : δ ≤ δ') : Bx θ δ ⊆ Bx θ δ' := fun _ hz => ⟨hz.1.trans_le h, hz.2.trans_le h⟩

lemma axis_mem {θ θ' δ : ℝ} : (θ' * I : ℂ) ∈ Bx θ δ ↔ 0 < δ ∧ |θ' - θ| < δ := by simp [Bx]

lemma Bx_convex (θ δ : ℝ) : Convex ℝ (Bx θ δ) := by
  have : Bx θ δ = re ⁻¹' Ioo (-δ) δ ∩ im ⁻¹' Ioo (θ - δ) (θ + δ) := by
    ext z; simp only [Bx, abs_lt, mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} (H : Sys q ε V)
include H

omit H in
lemma isO : IsOpen {z : ℂ | z.re < ε} := isOpen_lt continuous_re continuous_const

lemma strict (i : ι) {z : ℂ} (hz : z.re < ε) : HasStrictDerivAt (q i) (deriv (q i) z) z :=
  ((H.diff i).analyticAt (isO.mem_nhds hz)).hasStrictDerivAt

lemma ax (θ : ℝ) : (θ * I : ℂ).re < ε := by simpa using H.pos

lemma cont (i : ι) {z : ℂ} (hz : z.re < ε) : ContinuousAt (q i) z := (H.strict i hz).hasDerivAt.continuousAt

lemma c_cont (i : ι) : Continuous fun θ : ℝ => q i (θ * I) := continuous_iff_continuousAt.2 fun θ =>
  ContinuousAt.comp (f := fun θ : ℝ => (θ * I : ℂ)) (H.cont i (H.ax θ)) (by fun_prop)

omit H in
lemma Bx_re {θ δ : ℝ} (hδ : δ ≤ ε) {z : ℂ} (hz : z ∈ Bx θ δ) : z.re < ε := (le_abs_self _).trans_lt (hz.1.trans_le hδ)

lemma box_open (i : ι) {S : Set ℂ} (hS : IsOpen S) (hSε : ∀ z ∈ S, z.re < ε) : IsOpen (q i '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [← (H.strict i (hSε z hz)).map_nhds_eq (H.dne i z (hSε z hz))]
  exact image_mem_map (hS.mem_nhds hz)

lemma exists_box {θ : ℝ} {U : Set ℂ} (hU : U ∈ 𝓝 (θ * I : ℂ)) : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ Bx θ δ ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min (r / 2) ε, lt_min (half_pos hr) H.pos, min_le_right _ _, fun z hz => h ?_⟩
  rw [mem_ball, dist_eq_norm]
  have h1 := Complex.norm_le_abs_re_add_abs_im (z - θ * I)
  have h2 := hz.1.trans_le (min_le_left _ _)
  have h3 := hz.2.trans_le (min_le_left _ _)
  simp at h1; linarith

lemma box_inj (i : ι) (θ : ℝ) : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ InjOn (q i) (Bx θ δ) := by
  have h1 := ((H.strict i (H.ax θ)).hasStrictFDerivAt_equiv (H.dne i _ (H.ax θ))).eventually_left_inverse
  obtain ⟨δ, h2, h3, h4⟩ := H.exists_box h1
  exact ⟨δ, h2, h3, fun x hx y hy hxy => by rw [← h4 hx, ← h4 hy, hxy]⟩

/-- small squares are mapped off a closed set that does not contain the point -/
lemma box_avoid (i : ι) (θ : ℝ) {A : Set ℂ} (hA : IsClosed A) (h : q i (θ * I) ∉ A) : ∃ δ, 0 < δ ∧ ∀ z ∈ Bx θ δ, q i z ∉ A := by
  obtain ⟨δ, h1, -, h2⟩ := H.exists_box ((H.cont i (H.ax θ)).preimage_mem_nhds (hA.isOpen_compl.mem_nhds h))
  exact ⟨δ, h1, fun z hz => h2 hz⟩

lemma per_int (i : ι) (n : ℤ) (θ : ℝ) : q i ((θ + n * (2 * π) : ℝ) * I) = q i (θ * I) := by
  induction n using Int.induction_on generalizing θ with
  | zero => simp
  | succ n ih => rw [← ih θ, ← H.per i (θ + (n : ℤ) * (2 * π))]; congr 3; push_cast; ring
  | pred n ih => rw [← ih θ, ← H.per i]; congr 3; push_cast; ring

/-- parameters in `[0, 2π)` -/
lemma repr (i : ι) (θ : ℝ) : ∃ θ' ∈ Ico (0 : ℝ) (2 * π), q i (θ * I) = q i (θ' * I) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
  rw [zsmul_eq_mul, zero_add] at hn
  exact ⟨_, hn, (H.per_int i n θ).symm⟩

/-! ### The outer component -/

lemma c_mem (i : ι) (θ : ℝ) : q i (θ * I) ∈ closure V := by
  have h1 : Tendsto (fun x : ℝ => q i (x + θ * I)) (𝓝[<] 0) (𝓝 (q i (θ * I))) := by
    have h2 : Tendsto (fun x : ℝ => (x + θ * I : ℂ)) (𝓝 0) (𝓝 (θ * I)) := by
      have := (show Continuous fun x : ℝ => (x + θ * I : ℂ) by fun_prop).tendsto 0; simpa using this
    exact (H.cont i (H.ax θ)).tendsto.comp (h2.mono_left nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact H.inn i _ (by simpa using hx)

end Sys

lemma far_unbdd {R : ℝ} {S : Set ℂ} (h : {z : ℂ | R < ‖z‖} ⊆ S) : ¬ Bornology.IsBounded S := fun hb => by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have h1 := hM ((|R| + |M| + 1 : ℝ) : ℂ) (h (by
    rw [mem_ofPred_eq, norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self R, abs_nonneg M]))
  rw [norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_abs_self M, abs_nonneg R]

/-- the outer region of a bounded set is a component of the complement -/
lemma outer_spec {V : Set ℂ} (hb : Bornology.IsBounded V) : IsOpen (outer V) ∧ IsConnected (outer V) ∧ ¬ Bornology.IsBounded (outer V) ∧
    Disjoint (closure V) (outer V) ∧ frontier (outer V) ⊆ closure V := by
  obtain ⟨R, hR0, hR⟩ := hb.closure.exists_pos_norm_le
  have hfar : {z : ℂ | R < ‖z‖} ⊆ (closure V)ᶜ := fun z hz h => absurd (hR z h) (not_le.2 hz)
  obtain ⟨x₀, hx₀⟩ := (far_conn hR0).1
  have hAo : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  have hfO : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn (closure V)ᶜ x₀ := (far_conn hR0).2.subset_connectedComponentIn hx₀ hfar
  have he : outer V = connectedComponentIn (closure V)ᶜ x₀ := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have : ∃ y ∈ connectedComponentIn (closure V)ᶜ z, R < ‖y‖ := by
        by_contra! h; exact h2 (isBounded_iff_forall_norm_le.2 ⟨R, h⟩)
      obtain ⟨y, hy, hyR⟩ := this
      rw [connectedComponentIn_eq (hfO hyR), ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn h1
    · intro hz
      refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
      rw [← connectedComponentIn_eq hz]; exact far_unbdd hfO
  have hop : IsOpen (outer V) := by rw [he]; exact hAo.connectedComponentIn
  refine ⟨hop, ?_, by rw [he]; exact far_unbdd hfO, disjoint_left.2 fun z hz hz' => hz'.1 hz, fun z hz => ?_⟩
  · rw [he]; exact ⟨⟨x₀, hfO hx₀⟩, isPreconnected_connectedComponentIn⟩
  · by_contra h
    have h1 : z ∉ outer V := by rw [frontier, hop.interior_eq] at hz; exact hz.2
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ (hAo.connectedComponentIn (x := z)) (mem_connectedComponentIn h)
    apply h1
    rw [he] at hy' ⊢
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn h

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} (H : Sys q ε V)
include H

lemma oo : IsOpen (outer V) := (outer_spec H.bdd).1

lemma L_not {z : ℂ} (hz : z ∈ frontier (outer V)) : z ∉ outer V := by rw [frontier, H.oo.interior_eq] at hz; exact hz.2

lemma L_of {z : ℂ} (h1 : z ∈ closure (outer V)) (h2 : z ∉ outer V) : z ∈ frontier (outer V) := by
  rw [frontier, H.oo.interior_eq]; exact ⟨h1, h2⟩

lemma c_not (i : ι) (θ : ℝ) : q i (θ * I) ∉ outer V := disjoint_left.1 (outer_spec H.bdd).2.2.2.1 (H.c_mem i θ)

lemma V_not {z : ℂ} (hz : z ∈ V) : z ∉ closure (outer V) :=
  disjoint_left.1 ((disjoint_left.2 fun _ h h' => disjoint_left.1 (outer_spec H.bdd).2.2.2.1 (subset_closure h) h').closure_right H.op) hz

lemma L_K {z : ℂ} (hz : z ∈ frontier (outer V)) : ∃ i, ∃ θ ∈ Ico (0 : ℝ) (2 * π), z = q i (θ * I) := by
  obtain ⟨i, θ, rfl⟩ := H.front z (by
    rw [frontier, H.op.interior_eq]; exact ⟨(outer_spec H.bdd).2.2.2.2 hz, fun h => H.V_not h (frontier_subset_closure hz)⟩)
  obtain ⟨θ', h1, h2⟩ := H.repr i θ
  exact ⟨i, θ', h1, h2⟩

lemma meet {i : ι} {θ δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (hL : q i (θ * I) ∈ frontier (outer V)) : ∃ z ∈ Bx θ δ, q i z ∈ outer V := by
  obtain ⟨_, ⟨z, hz, rfl⟩, ho⟩ := mem_closure_iff.1 (frontier_subset_closure hL) _
    (H.box_open i (Bx_open θ δ) fun z hz => Bx_re hδε hz) ⟨_, axis_mem.2 ⟨hδ, by simpa using hδ⟩, rfl⟩
  exact ⟨z, hz, ho⟩

/-- if the curves meet a small square only in the axis, the outer side of the square lies in the outer region -/
lemma side_out {i : ι} {θ δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hK : ∀ z ∈ Bx θ δ, q i z ∈ frontier (outer V) → z.re = 0) (hL : q i (θ * I) ∈ frontier (outer V)) :
    ∀ z ∈ Bx θ δ, 0 < z.re → q i z ∈ outer V := by
  have hmem : (θ * I : ℂ) ∈ Bx θ δ := axis_mem.2 ⟨hδ, by simpa using hδ⟩
  have hre := fun z (hz : z ∈ Bx θ δ) => Bx_re hδε hz
  obtain ⟨z₀, hz₀, ho⟩ := H.meet hδ hδε hL
  have hz₀re : 0 < z₀.re := by
    rcases lt_trichotomy z₀.re 0 with h | h | h
    · exact absurd (subset_closure ho) (H.V_not (H.inn i _ h))
    · have : z₀ = (z₀.im : ℂ) * I := Complex.ext (by simp [h]) (by simp)
      rw [this] at ho; exact absurd ho (H.c_not i _)
    · exact h
  have hc : IsPreconnected (q i '' (Bx θ δ ∩ {z | 0 < z.re})) :=
    ((Bx_convex θ δ).inter (convex_halfSpace_re_gt 0)).isPreconnected.image _ fun z hz => (H.cont i (hre z hz.1)).continuousWithinAt
  have := sub_of_frontier hc H.oo ⟨_, ⟨z₀, ⟨hz₀, hz₀re⟩, rfl⟩, ho⟩ (by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ hf
    exact (ne_of_gt hz') (hK z hz hf))
  exact fun z hz hz' => this ⟨z, ⟨hz, hz'⟩, rfl⟩

/-- at a point of the outer boundary there are points of the outer boundary off a given side of the curve -/
lemma slit {i : ι} {θ δ s : ℝ} (hs : s = 1 ∨ s = -1) (hδ : 0 < δ) (hδε : δ ≤ ε) (hL : q i (θ * I) ∈ frontier (outer V)) :
    ∃ z ∈ Bx θ δ, q i z ∈ frontier (outer V) ∧ ¬ (z.re = 0 ∧ 0 ≤ s * (z.im - θ)) := by
  by_contra! hcon
  have hmem : (θ * I : ℂ) ∈ Bx θ δ := axis_mem.2 ⟨hδ, by simpa using hδ⟩
  have hre := fun z (hz : z ∈ Bx θ δ) => Bx_re hδε hz
  obtain ⟨z₀, hz₀, ho⟩ := H.meet hδ hδε hL
  set A := Bx θ δ ∩ {z | z.re < 0} with hA
  set B := Bx θ δ ∩ {z | 0 < z.re} with hB
  set D := Bx θ δ ∩ {z | s * (z.im - θ) < 0} with hD
  have cA : IsPreconnected A := ((Bx_convex θ δ).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have cB : IsPreconnected B := ((Bx_convex θ δ).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have cD : IsPreconnected D := by
    refine ((Bx_convex θ δ).inter ?_).isPreconnected
    rcases hs with rfl | rfl
    · convert convex_halfSpace_im_lt θ using 1; ext z; simp
    · convert convex_halfSpace_im_gt θ using 1; ext z; simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpt : ∀ x : ℝ, |x| < δ → (⟨x, θ - s * (δ / 2)⟩ : ℂ) ∈ Bx θ δ ∩ {z | s * (z.im - θ) < 0} := fun x hx => by
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · simp only [sub_sub_cancel_left, abs_neg, abs_mul, hsa, one_mul]; rw [abs_of_pos (by linarith)]; linarith
    · simp only [mem_ofPred_eq, sub_sub_cancel_left]; nlinarith
  have hd2 : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have cAD : IsPreconnected (A ∪ D) := cA.union ⟨-(δ / 2), θ - s * (δ / 2)⟩ ⟨(hpt _ (by rwa [abs_neg])).1, by simpa using hδ⟩ (hpt _ (by rwa [abs_neg])) cD
  have cW : IsPreconnected (A ∪ D ∪ B) := cAD.union ⟨δ / 2, θ - s * (δ / 2)⟩ (Or.inr (hpt _ hd2)) ⟨(hpt _ hd2).1, by simpa using hδ⟩ cB
  have hWB : A ∪ D ∪ B ⊆ Bx θ δ := union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have hcW := cW.image (q i) fun z hz => (H.cont i (hre z (hWB hz))).continuousWithinAt
  have hz₀W : z₀ ∈ A ∪ D ∪ B := by
    rcases lt_trichotomy z₀.re 0 with h | h | h
    · exact Or.inl (Or.inl ⟨hz₀, h⟩)
    · have : z₀ = (z₀.im : ℂ) * I := Complex.ext (by simp [h]) (by simp)
      rw [this] at ho; exact absurd ho (H.c_not i _)
    · exact Or.inr ⟨hz₀, h⟩
  have h1 := sub_of_frontier hcW H.oo ⟨_, ⟨z₀, hz₀W, rfl⟩, ho⟩ (by
    rintro _ ⟨z, hz, rfl⟩ hf
    obtain ⟨h1, h2⟩ := hcon z (hWB hz) hf
    rcases hz with (hz | hz) | hz
    · exact hz.2.ne h1
    · exact absurd h2 (not_le.2 hz.2)
    · exact (ne_of_gt hz.2) h1)
  have h2 : (⟨-(δ / 2), θ - s * (δ / 2)⟩ : ℂ) ∈ A := ⟨(hpt _ (by rwa [abs_neg])).1, by simpa using hδ⟩
  exact H.V_not (H.inn i _ h2.2) (subset_closure (h1 ⟨_, Or.inl (Or.inl h2), rfl⟩))

end Sys

end PartGraph

section PartWalk

/-- the parameters of the multiple points, with `0` and `2π` -/
noncomputable def T₀ {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) : Set ℝ := {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ Dbl q i θ} ∪ {0, 2 * π}

/-- the vertices: with the midpoints -/
noncomputable def T₁ {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) : Set ℝ := T₀ q i ∪ image2 (fun a b => (a + b) / 2) (T₀ q i) (T₀ q i)

/-- the interval `[a, b]` is an edge of the curve `i` -/
structure IsE {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) (a b : ℝ) : Prop where
  ha : a ∈ T₁ q i
  hb : b ∈ T₁ q i
  lt : a < b
  no : ∀ θ ∈ Ioo a b, θ ∉ T₁ q i

lemma Dbl.symm' {ι : Type*} {q : ι → ℂ → ℂ} {i j : ι} {θ θ' : ℝ} (h : q i (θ * I) = q j (θ' * I))
    (h' : ¬ (i = j ∧ ∃ n : ℤ, θ' = θ + n * (2 * π))) : Dbl q i θ ∧ Dbl q j θ' :=
  ⟨⟨j, θ', h, h'⟩, i, θ, h.symm, fun ⟨e, n, hn⟩ => h' ⟨e.symm, -n, by rw [hn]; push_cast; ring⟩⟩

lemma T₀_sub {ι : Type*} {q : ι → ℂ → ℂ} {i : ι} {θ : ℝ} (h : θ ∈ T₀ q i) : θ ∈ Icc 0 (2 * π) := by
  have := Real.two_pi_pos
  rcases h with h | h | h
  · exact h.1
  · rw [h]; exact ⟨le_rfl, this.le⟩
  · rw [h]; exact ⟨this.le, le_rfl⟩

lemma T₁_sub {ι : Type*} {q : ι → ℂ → ℂ} {i : ι} {θ : ℝ} (h : θ ∈ T₁ q i) : θ ∈ Icc 0 (2 * π) := by
  rcases h with h | ⟨a, ha, b, hb, rfl⟩
  · exact T₀_sub h
  · have h1 := T₀_sub ha; have h2 := T₀_sub hb
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

namespace IsE
variable {ι : Type*} {q : ι → ℂ → ℂ} {i j : ι} {a b a' b' : ℝ}

lemma sub (h : IsE q i a b) : Icc a b ⊆ Icc 0 (2 * π) := Icc_subset_Icc (T₁_sub h.ha).1 (T₁_sub h.hb).2

lemma congr (h : IsE q i a b) {θ θ' : ℝ} (hθ : θ ∈ Icc a b) (hθ' : θ' ∈ Icc a b) {n : ℤ} (hn : θ' = θ + n * (2 * π)) :
    θ' = θ ∨ (a = 0 ∧ b = 2 * π) := by
  have h1 := h.sub hθ; have h2 := h.sub hθ'
  have h3 := h.sub (left_mem_Icc.2 h.lt.le); have h4 := h.sub (right_mem_Icc.2 h.lt.le)
  have hp := Real.two_pi_pos
  have a1 : (-2 : ℝ) < n := by by_contra! hc; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have a2 : (n : ℝ) < 2 := by by_contra! hc; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have b1 : -2 < n := by exact_mod_cast a1
  have b2 : n < 2 := by exact_mod_cast a2
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · right; push_cast at hn
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h1.1, h1.2, h2.1, h2.2, h3.1, h4.2]
  · left; simpa using hn
  · right; push_cast at hn
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h1.1, h1.2, h2.1, h2.2, h3.1, h4.2]

lemma not_both (h : IsE q i a b) (ha : a ∈ T₀ q i) (hb : b ∈ T₀ q i) : False :=
  h.no ((a + b) / 2) ⟨by linarith [h.lt], by linarith [h.lt]⟩ (Or.inr ⟨a, ha, b, hb, rfl⟩)

lemma inj (h : IsE q i a b) : InjOn (fun θ : ℝ => q i (θ * I)) (Icc a b) := by
  have key : ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, θ < θ' → q i (θ * I) ≠ q i (θ' * I) := fun θ hθ θ' hθ' hlt he => by
    by_cases hc : i = i ∧ ∃ n : ℤ, θ' = θ + n * (2 * π)
    · obtain ⟨-, n, hn⟩ := hc
      rcases h.congr hθ hθ' hn with h1 | ⟨h1, h2⟩
      · exact hlt.ne' h1
      · exact h.not_both (Or.inr (by simp [h1])) (Or.inr (by simp [h2]))
    · obtain ⟨d1, d2⟩ := Dbl.symm' he hc
      have e1 : θ ∈ T₀ q i := Or.inl ⟨h.sub hθ, d1⟩
      have e2 : θ' ∈ T₀ q i := Or.inl ⟨h.sub hθ', d2⟩
      have f1 : θ = a := by
        by_contra hne; exact h.no θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne), hlt.trans_le hθ'.2⟩ (Or.inl e1)
      have f2 : θ' = b := by
        by_contra hne; exact h.no θ' ⟨hθ.1.trans_lt hlt, lt_of_le_of_ne hθ'.2 hne⟩ (Or.inl e2)
      exact h.not_both (f1 ▸ e1) (f2 ▸ e2)
  intro θ hθ θ' hθ' he
  rcases lt_trichotomy θ θ' with h1 | h1 | h1
  · exact absurd he (key θ hθ θ' hθ' h1)
  · exact h1
  · exact absurd he.symm (key θ' hθ' θ hθ h1)

lemma simple (h : IsE q i a b) {θ : ℝ} (hθ : θ ∈ Ioo a b) : ¬ Dbl q i θ := fun hd =>
  h.no θ hθ (Or.inl (Or.inl ⟨h.sub (Ioo_subset_Icc_self hθ), hd⟩))

/-- an interior point of an edge lies on no other curve or edge -/
lemma param (h : IsE q i a b) {θ θ' : ℝ} (hθ : θ ∈ Ioo a b) (hθ' : θ' ∈ Icc 0 (2 * π)) (he : q i (θ * I) = q j (θ' * I)) : i = j ∧ θ' = θ := by
  by_contra hcon
  refine h.simple hθ ⟨j, θ', he, fun ⟨h1, n, hn⟩ => hcon ⟨h1, ?_⟩⟩
  have h3 := T₁_sub h.ha; have h4 := T₁_sub h.hb
  have hp := Real.two_pi_pos
  have a1 : (-1 : ℝ) < n := by by_contra! hc; nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h3.1, h4.2]
  have a2 : (n : ℝ) < 1 := by by_contra! hc; nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h3.1, h4.2]
  have b1 : -1 < n := by exact_mod_cast a1
  have b2 : n < 1 := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simpa using hn

lemma eq (h : IsE q i a b) (h' : IsE q j a' b') {θ θ' : ℝ} (hθ : θ ∈ Ioo a b) (hθ' : θ' ∈ Icc a' b') (he : q i (θ * I) = q j (θ' * I)) :
    i = j ∧ a = a' ∧ b = b' ∧ θ' = θ := by
  obtain ⟨rfl, rfl⟩ := h.param hθ (h'.sub hθ') he
  have h1 : a' < θ' := lt_of_le_of_ne hθ'.1 fun e => h.no θ' hθ (e ▸ h'.ha)
  have h2 : θ' < b' := lt_of_le_of_ne hθ'.2 fun e => h.no θ' hθ (e ▸ h'.hb)
  refine ⟨rfl, ?_, ?_, rfl⟩
  · rcases lt_trichotomy a a' with h3 | h3 | h3
    · exact absurd h'.ha (h.no a' ⟨h3, h1.trans hθ.2⟩)
    · exact h3
    · exact absurd h.ha (h'.no a ⟨h3, hθ.1.trans h2⟩)
  · rcases lt_trichotomy b b' with h3 | h3 | h3
    · exact absurd h.hb (h'.no b ⟨h1.trans hθ.2, h3⟩)
    · exact h3
    · exact absurd h'.hb (h.no b' ⟨hθ.1.trans h2, h3⟩)

end IsE

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} (H : Sys q ε V)
include H

lemma T₀_fin (i : ι) : (T₀ q i).Finite := (H.fin i).union (by simp)
lemma T₁_fin (i : ι) : (T₁ q i).Finite := (H.T₀_fin i).union ((H.T₀_fin i).image2 _ (H.T₀_fin i))

/-- each point of `[0, 2π]` lies in an edge -/
lemma exists_edge (i : ι) {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * π)) : ∃ a b, IsE q i a b ∧ θ ∈ Ico a b := by
  have hf := H.T₁_fin i
  have h0 : (0 : ℝ) ∈ T₁ q i := Or.inl (Or.inr (by simp))
  have h1 : (2 * π : ℝ) ∈ T₁ q i := Or.inl (Or.inr (by simp))
  obtain ⟨a, ⟨ha, ha'⟩, hamax⟩ := (hf.subset (inter_subset_left (t := Iic θ))).exists_maximal ⟨0, h0, hθ.1⟩
  obtain ⟨b, ⟨hb, hb'⟩, hbmin⟩ := (hf.subset (inter_subset_left (t := Ioi θ))).exists_minimal ⟨_, h1, hθ.2⟩
  have ha' : a ≤ θ := ha'
  have hb' : θ < b := hb'
  refine ⟨a, b, ⟨ha, hb, ha'.trans_lt hb', fun x hx hxT => ?_⟩, ha', hb'⟩
  rcases le_or_gt x θ with h | h
  · exact absurd (hamax ⟨hxT, h⟩ hx.1.le) (not_le.2 hx.1)
  · exact absurd (hbmin ⟨hxT, h⟩ hx.2.le) (not_le.2 hx.2)

/-- near an interior point of an edge the curves consist of the edge -/
lemma iso [Finite ι] {i : ι} {a b θ : ℝ} (h : IsE q i a b) (hθ : θ ∈ Ioo a b) : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ InjOn (q i) (Bx θ δ) ∧
    ∀ z ∈ Bx θ δ, ∀ (j : ι) (θ' : ℝ), q i z = q j (θ' * I) → z.re = 0 := by
  obtain ⟨δ₀, h1, h2, h3⟩ := H.box_inj i θ
  set A : Set ℂ := (⋃ j : ι, (fun x : ℝ => q j (x * I)) '' {x | x ∈ Icc 0 (2 * π) ∧ ¬ (j = i ∧ |x - θ| < δ₀)}) with hA
  have hAc : IsClosed A := by
    refine isClosed_iUnion_of_finite fun j => (IsCompact.image ?_ (H.c_cont j)).isClosed
    have : {x : ℝ | x ∈ Icc 0 (2 * π) ∧ ¬ (j = i ∧ |x - θ| < δ₀)} = Icc 0 (2 * π) ∩ {x | ¬ (j = i ∧ |x - θ| < δ₀)} := rfl
    rw [this]
    refine isCompact_Icc.inter_right ?_
    by_cases hj : j = i
    · simp only [hj, true_and, not_lt]; exact isClosed_le continuous_const (by fun_prop)
    · simp [hj]
  have hvA : q i (θ * I) ∉ A := fun hm => by
    obtain ⟨j, x, ⟨hx, hx'⟩, he⟩ := mem_iUnion.1 hm
    obtain ⟨h4, h5⟩ := h.param hθ hx he.symm
    exact hx' ⟨h4.symm, by rw [h5]; simpa using h1⟩
  obtain ⟨δ₁, h4, h5⟩ := H.box_avoid i θ hAc hvA
  refine ⟨min δ₀ δ₁, lt_min h1 h4, (min_le_left _ _).trans h2, h3.mono (Bx_mono (min_le_left _ _)), fun z hz j θ' he => ?_⟩
  obtain ⟨x, hx, hx'⟩ := H.repr j θ'
  have h6 := h5 z (Bx_mono (min_le_right _ _) hz)
  have h7 : j = i ∧ |x - θ| < δ₀ := by
    by_contra hcon
    exact h6 (mem_iUnion.2 ⟨j, x, ⟨Ico_subset_Icc_self hx, hcon⟩, by simp only []; rw [← hx', he]⟩)
  obtain ⟨rfl, h8⟩ := h7
  have := h3 (Bx_mono (min_le_left _ _) hz) (axis_mem.2 ⟨h1, h8⟩) (he.trans hx')
  rw [this]; simp

/-- an edge that meets the outer boundary in an interior point lies in it -/
lemma edge_sub [Finite ι] {i : ι} {a b θ : ℝ} (h : IsE q i a b) (hθ : θ ∈ Ioo a b) (hL : q i (θ * I) ∈ frontier (outer V)) :
    ∀ x ∈ Icc a b, q i (x * I) ∈ frontier (outer V) := by
  set c : ℝ → ℂ := fun x => q i (x * I) with hc
  have hcc : Continuous c := H.c_cont i
  have hcl : IsClosed (c ⁻¹' frontier (outer V)) := isClosed_frontier.preimage hcc
  have hop : ∀ x ∈ Ioo a b, c x ∈ frontier (outer V) → ∀ᶠ y in 𝓝 x, c y ∈ frontier (outer V) := fun x hx hxL => by
    obtain ⟨δ, h1, h2, h3, h4⟩ := H.iso h hx
    have hs := H.side_out h1 h2 (fun z hz hz' => by
      obtain ⟨j, θ', -, h5⟩ := H.L_K hz'; exact h4 z hz j θ' h5) hxL
    filter_upwards [Metric.ball_mem_nhds x h1] with y hy
    rw [mem_ball, Real.dist_eq] at hy
    refine H.L_of ?_ (H.c_not i y)
    have h6 : Tendsto (fun t : ℝ => q i (t + y * I)) (𝓝[>] 0) (𝓝 (c y)) := by
      have h7 : Tendsto (fun t : ℝ => (t + y * I : ℂ)) (𝓝 0) (𝓝 (y * I)) := by
        have := (show Continuous fun t : ℝ => (t + y * I : ℂ) by fun_prop).tendsto 0; simpa using this
      exact (H.cont i (H.ax y)).tendsto.comp (h7.mono_left nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto h6 ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    refine hs _ ⟨?_, ?_⟩ ?_
    · simpa [abs_of_pos ht.1] using ht.2
    · simpa using hy
    · simpa using ht.1
  have hO : IsOpen (Ioo a b ∩ c ⁻¹' frontier (outer V)) := isOpen_iff_mem_nhds.2 fun x hx =>
    inter_mem (isOpen_Ioo.mem_nhds hx.1) (hop x hx.1 hx.2)
  have hsub : Ioo a b ⊆ c ⁻¹' frontier (outer V) := by
    have := isPreconnected_Ioo.subset_left_of_subset_union (s := Ioo a b) hO hcl.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' hx.2) (fun x hx => by
        by_cases hx' : c x ∈ frontier (outer V)
        · exact Or.inl ⟨hx, hx'⟩
        · exact Or.inr hx') ⟨θ, hθ, hθ, hL⟩
    exact fun x hx => (this hx).2
  have := closure_minimal hsub hcl
  rwa [closure_Ioo h.lt.ne] at this

/-! ### The walk -/

/-- a directed edge in the outer boundary -/
def IsD (V : Set ℂ) (q : ι → ℂ → ℂ) (i : ι) (x y : ℝ) : Prop :=
  (IsE q i x y ∨ IsE q i y x) ∧ ∀ θ ∈ uIcc x y, q i (θ * I) ∈ frontier (outer V)

omit H in
lemma IsD.symm {i : ι} {x y : ℝ} (h : IsD V q i x y) : IsD V q i y x := ⟨h.1.symm, by rw [uIcc_comm]; exact h.2⟩

/-- the vertices are finite in number -/
lemma vert_fin [Finite ι] : {v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)}.Finite := by
  have : {v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)} = ⋃ i, (fun θ : ℝ => q i (θ * I)) '' T₁ q i := by
    ext v; simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    exact exists_congr fun i => exists_congr fun θ => and_congr_right fun _ => eq_comm
  rw [this]; exact finite_iUnion fun i => (H.T₁_fin i).image _

/-- at a vertex on the outer boundary there is an edge in the outer boundary off a given side of a curve -/
lemma next₀ [Finite ι] {i : ι} {θ s : ℝ} (hs : s = 1 ∨ s = -1) (hL : q i (θ * I) ∈ frontier (outer V)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (j : ι) (a b x : ℝ), IsE q j a b ∧ x ∈ Ioo a b ∧ q i (θ * I) ∈ (fun x : ℝ => q j (x * I)) '' Icc a b ∧
      (∀ x ∈ Icc a b, q j (x * I) ∈ frontier (outer V)) ∧ ∃ z ∈ Bx θ δ₀, q i z = q j (x * I) ∧ ¬ (z.re = 0 ∧ 0 ≤ s * (z.im - θ)) := by
  set v := q i (θ * I) with hv
  -- the vertices and edges that do not contain `v`
  set A : Set ℂ := ({v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)} \ {v}) ∪
    ⋃ j : ι, ⋃ e ∈ {e : ℝ × ℝ | IsE q j e.1 e.2 ∧ v ∉ (fun x : ℝ => q j (x * I)) '' Icc e.1 e.2}, (fun x : ℝ => q j (x * I)) '' Icc e.1 e.2 with hA
  have hAc : IsClosed A := by
    refine (H.vert_fin.subset sdiff_subset).isClosed.union (isClosed_iUnion_of_finite fun j => Set.Finite.isClosed_biUnion ?_ fun e _ =>
      (isCompact_Icc.image (H.c_cont j)).isClosed)
    exact ((H.T₁_fin j).prod (H.T₁_fin j)).subset fun e he => ⟨he.1.ha, he.1.hb⟩
  have hvA : v ∉ A := by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨e, he, h⟩ := mem_iUnion₂.1 h
      exact he.2 h
  obtain ⟨δ₁, h4, h5⟩ := H.box_avoid i θ hAc hvA
  obtain ⟨δ₂, h6, h7, h8⟩ := H.box_inj i θ
  obtain ⟨z, hz, hzL, hzs⟩ := H.slit (δ := min (min δ₀ δ₁) δ₂) hs (lt_min (lt_min hδ₀ h4) h6) ((min_le_right _ _).trans h7) hL
  have hz0 := Bx_mono ((min_le_left _ _).trans (min_le_left _ _)) hz
  have hz1 := h5 z (Bx_mono ((min_le_left _ _).trans (min_le_right _ _)) hz)
  obtain ⟨j, x, hx, hzx⟩ := H.L_K hzL
  obtain ⟨a, b, hE, hab⟩ := H.exists_edge j hx
  have hzv : q i z ≠ v := fun h => hzs (by
    rw [h8 (Bx_mono (min_le_right _ _) hz) (axis_mem.2 ⟨h6, by simpa using h6⟩) h]; simp)
  have hxa : a < x := lt_of_le_of_ne hab.1 fun e => hz1 (Or.inl ⟨⟨j, x, e ▸ hE.ha, hzx⟩, hzv⟩)
  have hve : v ∈ (fun x : ℝ => q j (x * I)) '' Icc a b := by
    by_contra hcon
    exact hz1 (Or.inr (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨(a, b), ⟨hE, hcon⟩, x, Ico_subset_Icc_self hab, hzx.symm⟩⟩))
  exact ⟨j, a, b, x, hE, ⟨hxa, hab.2⟩, hve, H.edge_sub hE ⟨hxa, hab.2⟩ (hzx ▸ hzL), z, hz0, hzx, hzs⟩

/-- there is a directed edge in the outer boundary -/
lemma exists_d [Finite ι] [Nonempty ι] : ∃ i x y, IsD V q i x y := by
  obtain ⟨-, h2, h3, h4, -⟩ := outer_spec H.bdd
  have hne : (frontier (outer V)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨h2.1, fun h => ?_⟩
    rw [h, disjoint_univ, closure_empty_iff] at h4
    have := H.inn (Classical.arbitrary ι) (-1) (by simp)
    rw [h4] at this; exact this
  obtain ⟨v, hv⟩ := hne
  obtain ⟨i, θ, -, rfl⟩ := H.L_K hv
  obtain ⟨j, a, b, x, hE, -, -, h5, -⟩ := H.next₀ (s := 1) (Or.inl rfl) hv one_pos
  exact ⟨j, a, b, Or.inl hE, by rwa [uIcc_of_le hE.lt.le]⟩

/-- **the walk goes on**: at the end of a directed edge there is another one -/
lemma next [Finite ι] {i : ι} {x y : ℝ} (h : IsD V q i x y) : ∃ j x' y', IsD V q j x' y' ∧ q j (x' * I) = q i (y * I) ∧ ¬ (j = i ∧ x' = y ∧ y' = x) := by
  have hxy : x ≠ y := by rcases h.1 with h | h; exacts [h.lt.ne, h.lt.ne']
  obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t ∈ uIcc x y, 0 ≤ s * (t - y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨-1, Or.inr rfl, fun t ht => by rw [uIcc_of_le h.le] at ht; linarith [ht.2]⟩
    · exact ⟨1, Or.inl rfl, fun t ht => by rw [uIcc_of_ge h.le] at ht; linarith [ht.1]⟩
  have hyL := h.2 y right_mem_uIcc
  obtain ⟨δ₀, h1, h2, h3⟩ := H.box_inj i y
  -- the far part of the edge
  have hinj : InjOn (fun θ : ℝ => q i (θ * I)) (uIcc x y) := by
    rcases h.1 with h | h
    · rw [uIcc_of_le h.lt.le]; exact h.inj
    · rw [uIcc_of_ge h.lt.le]; exact h.inj
  set A : Set ℂ := (fun θ : ℝ => q i (θ * I)) '' (uIcc x y ∩ {t | δ₀ ≤ |t - y|}) with hA
  have hAc : IsClosed A := ((isCompact_uIcc.inter_right (isClosed_le continuous_const (by fun_prop))).image (H.c_cont i)).isClosed
  have hvA : q i (y * I) ∉ A := by
    rintro ⟨t, ⟨ht, ht'⟩, he⟩
    have ht' : δ₀ ≤ |t - y| := ht'
    rw [hinj ht right_mem_uIcc he, sub_self, abs_zero] at ht'
    linarith
  obtain ⟨δ₁, h4, h5⟩ := H.box_avoid i y hAc hvA
  obtain ⟨j, a, b, t, hE, ht, ⟨x', hx', hxv⟩, hsub, z, hz, hzt, hzs⟩ := H.next₀ hs hyL (lt_min h1 h4)
  have hx'ab : x' = a ∨ x' = b := by
    by_contra! hcon
    have h6 : x' ∈ Ioo a b := ⟨lt_of_le_of_ne hx'.1 hcon.1.symm, lt_of_le_of_ne hx'.2 hcon.2⟩
    have hyT : y ∈ T₁ q i := by rcases h.1 with h | h; exacts [h.hb, h.ha]
    obtain ⟨rfl, rfl⟩ := hE.param h6 (T₁_sub hyT) hxv
    exact hE.no _ h6 hyT
  have hcase : ∃ y', IsD V q j x' y' ∧ t ∈ uIcc x' y' := by
    rcases hx'ab with rfl | rfl
    · exact ⟨b, ⟨Or.inl hE, by rwa [uIcc_of_le hE.lt.le]⟩, by rw [uIcc_of_le hE.lt.le]; exact Ioo_subset_Icc_self ht⟩
    · exact ⟨a, ⟨Or.inr hE, by rwa [uIcc_of_ge hE.lt.le]⟩, by rw [uIcc_of_ge hE.lt.le]; exact Ioo_subset_Icc_self ht⟩
  obtain ⟨y', hD, hty⟩ := hcase
  refine ⟨j, x', y', hD, hxv, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rw [uIcc_comm] at hty
  have h6 : |t - x'| < δ₀ := by
    by_contra! hcon
    exact h5 z (Bx_mono (min_le_right _ _) hz) ⟨t, ⟨hty, hcon⟩, hzt.symm⟩
  have h7 := h3 (Bx_mono (min_le_left _ _) hz) (axis_mem.2 ⟨h1, h6⟩) hzt
  exact hzs ⟨by rw [h7]; simp, by rw [h7]; simpa using hside t hty⟩
omit H in
lemma IsD.vert {i : ι} {x y : ℝ} (h : IsD V q i x y) : x ∈ T₁ q i ∧ y ∈ T₁ q i := by
  rcases h.1 with h | h; exacts [⟨h.ha, h.hb⟩, ⟨h.hb, h.ha⟩]

omit H in
lemma IsD.ne {i : ι} {x y : ℝ} (h : IsD V q i x y) : q i (x * I) ≠ q i (y * I) := by
  rcases h.1 with h | h
  · exact fun e => h.lt.ne (h.inj (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) e)
  · exact fun e => h.lt.ne' (h.inj (right_mem_Icc.2 h.lt.le) (left_mem_Icc.2 h.lt.le) e)

/-- A closed walk without repetition in the outer boundary -/
structure Walk (V : Set ℂ) (q : ι → ℂ → ℂ) (N : ℕ) (i : ℕ → ι) (x y : ℕ → ℝ) : Prop where
  N_pos : 0 < N
  d : ∀ k, IsD V q (i k) (x k) (y k)
  step : ∀ k, q (i (k + 1)) (x (k + 1) * I) = q (i k) (y k * I)
  turn : ∀ k, ¬ (i (k + 1) = i k ∧ x (k + 1) = y k ∧ y (k + 1) = x k)
  closed : q (i N) (x N * I) = q (i 0) (x 0 * I)
  inj : InjOn (fun k => q (i k) (x k * I)) (Iio N)

theorem exists_walk [Finite ι] [Nonempty ι] : ∃ (N : ℕ) (i : ℕ → ι) (x y : ℕ → ℝ), Walk V q N i x y := by
  classical
  let D := {d : ι × ℝ × ℝ // IsD V q d.1 d.2.1 d.2.2}
  have hstep : ∀ d : D, ∃ d' : D, q d'.1.1 (d'.1.2.1 * I) = q d.1.1 (d.1.2.2 * I) ∧
      ¬ (d'.1.1 = d.1.1 ∧ d'.1.2.1 = d.1.2.2 ∧ d'.1.2.2 = d.1.2.1) := fun d => by
    obtain ⟨j, x', y', h1, h2, h3⟩ := H.next d.2
    exact ⟨⟨(j, x', y'), h1⟩, h2, h3⟩
  choose f hf hf' using hstep
  obtain ⟨i₀, x₀, y₀, h₀⟩ := H.exists_d
  let d : ℕ → D := fun k => f^[k] ⟨(i₀, x₀, y₀), h₀⟩
  have hd : ∀ k, d (k + 1) = f (d k) := fun k => Function.iterate_succ_apply' _ _ _
  let v : ℕ → ℂ := fun k => q (d k).1.1 ((d k).1.2.1 * I)
  have hrep : ∃ n, ∃ m < n, v m = v n := by
    obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := v) (t := {v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)})
      (fun k => ⟨_, _, (d k).2.vert.1, rfl⟩) H.vert_fin
    exact ⟨n, m, hmn, he⟩
  obtain ⟨m, hm, he⟩ := Nat.find_spec hrep
  set n := Nat.find hrep with hn
  have hmin : ∀ k < n, ∀ l < k, v l ≠ v k := fun k hk l hl h => Nat.find_min hrep hk ⟨l, hl, h⟩
  refine ⟨n - m, fun k => (d (m + k)).1.1, fun k => (d (m + k)).1.2.1, fun k => (d (m + k)).1.2.2, by omega, fun k => (d (m + k)).2,
    fun k => ?_, fun k => ?_, ?_, fun k hk l hl hkl => ?_⟩
  · have := hf (d (m + k)); rw [← hd] at this; exact this
  · have := hf' (d (m + k)); rw [← hd] at this; exact this
  · have h1 : v (m + (n - m)) = v (m + 0) := by rw [show m + (n - m) = n by omega, add_zero]; exact he.symm
    exact h1
  · have hk : k < n - m := hk
    have hl : l < n - m := hl
    have hkl : v (m + k) = v (m + l) := hkl
    rcases lt_trichotomy k l with h | h | h
    · exact absurd hkl (hmin _ (by omega) _ (by omega))
    · exact h
    · exact absurd hkl.symm (hmin _ (by omega) _ (by omega))

end Sys

end PartWalk

section PartLoop

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} {N : ℕ} {i : ℕ → ι} {x y : ℕ → ℝ}

/-- the path of a walk, one unit of time for each edge -/
noncomputable def Γ (q : ι → ℂ → ℂ) (i : ℕ → ι) (x y : ℕ → ℝ) (u : ℝ) : ℂ := q (i ⌊u⌋₊) ((x ⌊u⌋₊ + (u - ⌊u⌋₊) * (y ⌊u⌋₊ - x ⌊u⌋₊) : ℝ) * I)

namespace Walk
variable (W : Walk V q N i x y)
include W

lemma Γ_eq {k : ℕ} {u : ℝ} (h1 : (k : ℝ) ≤ u) (h2 : u ≤ k + 1) : Γ q i x y u = q (i k) ((x k + (u - k) * (y k - x k) : ℝ) * I) := by
  rcases eq_or_lt_of_le h2 with h | h
  · have : ⌊u⌋₊ = k + 1 := by rw [h, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]; exact Nat.floor_natCast _
    rw [Γ, this, h]
    have e1 : x (k + 1) + ((k : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * (y (k + 1) - x (k + 1)) = x (k + 1) := by push_cast; ring
    have e2 : x k + ((k : ℝ) + 1 - k) * (y k - x k) = y k := by ring
    rw [e1, e2]; exact W.step k
  · have : ⌊u⌋₊ = k := (Nat.floor_eq_iff (k.cast_nonneg.trans h1)).2 ⟨h1, h⟩
    rw [Γ, this]

omit W in
lemma seg_mem {a b s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + s * (b - a) ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith [hs.1, hs.2]
  · rw [uIcc_of_ge h]; constructor <;> nlinarith [hs.1, hs.2]

omit W in
/-- the edge of a directed edge, as an interval -/
lemma _root_.GeneralMultibrot.UnboundedOuterBoundaryGraph.Sys.IsD.edge {j : ι} {a b : ℝ} (h : IsD V q j a b) : ∃ a' b', IsE q j a' b' ∧ uIcc a b = Icc a' b' ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, a + s * (b - a) ∈ Ioo a' b') ∧ ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) := by
  rcases h.1 with h | h
  · exact ⟨a, b, h, uIcc_of_le h.lt.le, fun s hs => by have := h.lt; constructor <;> nlinarith [hs.1, hs.2], Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨b, a, h, uIcc_of_ge h.lt.le, fun s hs => by have := h.lt; constructor <;> nlinarith [hs.1, hs.2], Or.inr ⟨rfl, rfl⟩⟩

/-- different steps of the walk use different edges -/
lemma distinct {k l : ℕ} (hkl : k < l) (hl : l < N) (h : i k = i l) (h' : (x k = x l ∧ y k = y l) ∨ (x k = y l ∧ y k = x l)) : False := by
  rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hkl.ne (W.inj (hkl.trans hl) hl (by simp only []; rw [h, h1]))
  · have h3 : q (i (k + 1)) (x (k + 1) * I) = q (i l) (x l * I) := by rw [W.step, h, h2]
    have h4 : k + 1 = l := W.inj (show k + 1 < N by omega) hl h3
    subst h4
    exact W.turn k ⟨h.symm, h2.symm, h1.symm⟩

lemma Γ_mem {u : ℝ} (hu : 0 ≤ u) : Γ q i x y u ∈ frontier (outer V) := by
  rw [W.Γ_eq (Nat.floor_le hu) (Nat.lt_floor_add_one u).le]
  exact (W.d _).2 _ (seg_mem ⟨by linarith [Nat.floor_le hu], by linarith [Nat.lt_floor_add_one u]⟩)

/-- an interior point of an edge is passed once -/
lemma Γ_once {k : ℕ} (hk : k < N) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) N) (h : Γ q i x y (k + s) = Γ q i x y u) : u = k + s := by
  obtain ⟨l, hl, hl1, hl2⟩ : ∃ l < N, (l : ℝ) ≤ u ∧ u ≤ l + 1 := by
    rcases eq_or_lt_of_le hu.2 with h | h
    · have := W.N_pos
      refine ⟨N - 1, by omega, ?_, ?_⟩ <;> rw [h, Nat.cast_sub (by omega)] <;> push_cast <;> linarith
    · exact ⟨⌊u⌋₊, (Nat.floor_lt hu.1).2 h, Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩
  rw [W.Γ_eq (k := k) (by linarith [hs.1]) (by linarith [hs.2]), W.Γ_eq hl1 hl2, add_sub_cancel_left] at h
  obtain ⟨a, b, hE, -, hE2, hE3⟩ := (W.d k).edge
  obtain ⟨a', b', hE', hE1', -, hE3'⟩ := (W.d l).edge
  have hm := seg_mem (a := x l) (b := y l) (s := u - l) ⟨by linarith, by linarith⟩
  rw [hE1'] at hm
  obtain ⟨e1, e2, e3, e4⟩ := hE.eq hE' (hE2 s hs) hm h
  have hkl : k = l := by
    have h5 : (x k = x l ∧ y k = y l) ∨ (x k = y l ∧ y k = x l) := by
      rcases hE3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hE3' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    rcases lt_trichotomy k l with h6 | h6 | h6
    · exact (W.distinct h6 hl e1 h5).elim
    · exact h6
    · refine (W.distinct h6 hk e1.symm ?_).elim
      rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
  subst hkl
  have hne : y k - x k ≠ 0 := fun h => (W.d k).ne (by rw [show y k = x k by linarith])
  have : u - k = s := mul_right_cancel₀ hne (by linarith)
  linarith

lemma Γ_inj : InjOn (Γ q i x y) (Ico 0 N) := by
  intro u hu u' hu' h
  have hf := Nat.floor_le hu.1
  have hf' := Nat.floor_le hu'.1
  have hg := Nat.lt_floor_add_one u
  have hg' := Nat.lt_floor_add_one u'
  have hN : ⌊u⌋₊ < N := (Nat.floor_lt hu.1).2 hu.2
  have hN' : ⌊u'⌋₊ < N := (Nat.floor_lt hu'.1).2 hu'.2
  rcases eq_or_lt_of_le hf with h1 | h1
  · rcases eq_or_lt_of_le hf' with h2 | h2
    · have h3 : ∀ k : ℕ, Γ q i x y k = q (i k) (x k * I) := fun k => by rw [W.Γ_eq (k := k) le_rfl (by linarith)]; simp
      rw [← h1, ← h2, h3, h3] at h
      rw [← h1, ← h2, W.inj hN hN' h]
    · have := W.Γ_once hN' (s := u' - ⌊u'⌋₊) ⟨by linarith, by linarith⟩ (Ico_subset_Icc_self hu) (by rw [add_sub_cancel]; exact h.symm)
      linarith
  · have := W.Γ_once hN (s := u - ⌊u⌋₊) ⟨by linarith, by linarith⟩ (Ico_subset_Icc_self hu') (by rw [add_sub_cancel]; exact h)
    linarith

/-- the loop -/
noncomputable def _root_.GeneralMultibrot.UnboundedOuterBoundaryGraph.Sys.Jw (q : ι → ℂ → ℂ) (N : ℕ) (i : ℕ → ι) (x y : ℕ → ℝ) (t : ℝ) : ℂ := Γ q i x y (N * t)

lemma Np : (0 : ℝ) < N := by exact_mod_cast W.N_pos

lemma J_closed : Jw q N i x y 0 = Jw q N i x y 1 := by
  have h3 : ∀ k : ℕ, Γ q i x y k = q (i k) (x k * I) := fun k => by rw [W.Γ_eq (k := k) le_rfl (by linarith)]; simp
  rw [Jw, Jw, mul_zero, mul_one, h3, W.closed, ← h3 0, Nat.cast_zero]

lemma J_inj : InjOn (Jw q N i x y) (Ico 0 1) := fun s hs t ht h => by
  have hN := W.Np
  refine mul_left_cancel₀ hN.ne' (W.Γ_inj ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h)

omit W in
/-- the path on an edge -/
lemma J_piece (H : Sys q ε V) (k : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I))
    (deriv (q (i k)) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) * ((N * (y k - x k) : ℝ) * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => x k + (N * t - k) * (y k - x k)) (N * (y k - x k)) t := by
    have := ((((hasDerivAt_id' t).const_mul (N : ℝ)).sub_const (k : ℝ)).mul_const (y k - x k)).const_add (x k)
    simpa using this
  exact (H.strict (i k) (H.ax _)).hasDerivAt.comp t (h1.ofReal_comp.mul_const I)

omit W in
lemma J_smooth (H : Sys q ε V) (k : ℕ) : ContDiff ℝ 1 (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (J_piece (i := i) (x := x) (y := y) (N := N) H k t).differentiableAt, ?_⟩
  have : deriv (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I)) = fun t : ℝ =>
      deriv (q (i k)) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) * ((N * (y k - x k) : ℝ) * I) := funext fun t => (J_piece (i := i) (x := x) (y := y) (N := N) H k t).deriv
  rw [this]
  refine Continuous.mul (continuous_iff_continuousAt.2 fun t => ?_) continuous_const
  exact ContinuousAt.comp (f := fun t : ℝ => ((x k + (N * t - k) * (y k - x k) : ℝ) * I : ℂ))
    ((H.diff (i k)).analyticAt (isO.mem_nhds (H.ax _))).deriv.continuousAt (by fun_prop)

lemma J_eq {k : ℕ} {t : ℝ} (ht : t ∈ Icc (k / N : ℝ) ((k + 1) / N)) :
    Jw q N i x y t = q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) := by
  have hN := W.Np
  exact W.Γ_eq (by have := (div_le_iff₀ hN).1 ht.1; linarith) (by have := (le_div_iff₀ hN).1 ht.2; linarith)

lemma J_pw (H : Sys q ε V) : PwSmooth (Jw q N i x y) := by
  have hN := W.Np
  have hcont : ∀ k : ℕ, ContinuousOn (Jw q N i x y) (Icc 0 (k / N : ℝ)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Icc (0 : ℝ) ((k + 1 : ℕ) / N) = Icc 0 (k / N : ℝ) ∪ Icc (k / N : ℝ) ((k + 1) / N) := by
        rw [Icc_union_Icc_eq_Icc (by positivity) (by gcongr; linarith)]; push_cast; rfl
      rw [h1]
      exact ih.union_of_isClosed ((J_smooth (i := i) (x := x) (y := y) (N := N) H k).continuous.continuousOn.congr fun t ht => W.J_eq ht) isClosed_Icc isClosed_Icc
  refine ⟨by have := hcont N; rwa [div_self hN.ne'] at this, (Finset.range (N + 1)).image fun k : ℕ => ((k : ℝ) / N : ℝ), fun a b ha hab hb hd => ?_⟩
  set k := ⌊(N : ℝ) * a⌋₊ with hk
  have h1 : (k : ℝ) ≤ N * a := Nat.floor_le (by positivity)
  have h2 : N * a < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N := by
    have : (k : ℝ) < N := by nlinarith
    exact_mod_cast this
  have h3 : b ≤ (k + 1) / N := by
    by_contra! hcon
    have g1 : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Ioo a b := ⟨by rw [lt_div_iff₀ hN]; push_cast; linarith, by push_cast; exact hcon⟩
    exact disjoint_left.1 hd g1 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 (by omega), rfl⟩))
  have hsub : Icc a b ⊆ Icc (k / N : ℝ) ((k + 1) / N) := Icc_subset_Icc (by rw [div_le_iff₀ hN]; linarith) h3
  have heq : EqOn (Jw q N i x y) (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I)) (Icc a b) := fun t ht => W.J_eq (hsub ht)
  refine ⟨(J_smooth (i := i) (x := x) (y := y) (N := N) H k).contDiffOn.congr heq, fun t ht => ?_⟩
  rw [derivWithin_congr heq (heq ht), (J_piece (i := i) (x := x) (y := y) (N := N) H k t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have hne : y k - x k ≠ 0 := fun h => (W.d k).ne (by rw [show y k = x k by linarith])
  refine mul_ne_zero (H.dne _ _ (H.ax _)) (mul_ne_zero ?_ I_ne_zero)
  exact_mod_cast mul_ne_zero hN.ne' hne

end Walk
end Sys

/-- disjoint pieces of the parameter circles -/
lemma sum_vol {κ ι : Type*} [Fintype κ] [Fintype ι] (i : κ → ι) (S : κ → Set ℝ) (hm : ∀ k, MeasurableSet (S k)) (hs : ∀ k, S k ⊆ Icc 0 (2 * π))
    (hd : ∀ k l, k ≠ l → i k = i l → Disjoint (S k) (S l)) : ∑ k, volume (S k) ≤ Fintype.card ι * ENNReal.ofReal (2 * π) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ i]
  calc _ ≤ ∑ _j : ι, ENNReal.ofReal (2 * π) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (Finset.univ.filter fun k => i k = j : Set κ).PairwiseDisjoint S := fun k hk l hl hkl => hd k l hkl (by
          rw [(Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2, (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).2])
        rw [← measure_biUnion_finset h1 fun k _ => hm k]
        refine (measure_mono (μ := volume) (iUnion₂_subset fun k _ => hs k)).trans ?_
        rw [Real.volume_Icc, sub_zero]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} {N : ℕ} {i : ℕ → ι} {x y : ℕ → ℝ}
namespace Walk
variable (W : Walk V q N i x y)
include W

lemma J_front {t : ℝ} (ht : 0 ≤ t) : Jw q N i x y t ∈ frontier (outer V) := W.Γ_mem (mul_nonneg W.Np.le ht)

lemma wind_out (H : Sys q ε V) {z : ℂ} (hz : z ∈ outer V) : wind (Jw q N i x y) z = 0 := by
  have hJc := (W.J_pw H).1
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hJc).isBounded.exists_norm_le
  obtain ⟨-, h2, h3, -⟩ := outer_spec H.bdd
  obtain ⟨z', hz', hR'⟩ : ∃ z' ∈ outer V, R < ‖z'‖ := by
    by_contra! h; exact h3 (isBounded_iff_forall_norm_le.2 ⟨R, h⟩)
  rw [wind_const hJc W.J_closed h2.2 (fun p hp t ht h => H.L_not (W.J_front ht.1) (h ▸ hp)) hz hz']
  exact wind_far hJc W.J_closed (fun t ht => hR _ ⟨t, ht, rfl⟩) hR'

lemma wind_in [Finite ι] (H : Sys q ε V) {z : ℂ} (hz : z ∈ V) : wind (Jw q N i x y) z = 1 ∨ wind (Jw q N i x y) z = -1 := by
  have hJc := (W.J_pw H).1
  have hN := W.Np
  have hVc : ∀ z' ∈ V, wind (Jw q N i x y) z = wind (Jw q N i x y) z' := fun z' hz' =>
    wind_const hJc W.J_closed H.conn (fun p hp t ht h => H.V_not hp (h ▸ frontier_subset_closure (W.J_front ht.1))) hz hz'
  obtain ⟨a, b, hE, -, hE2, -⟩ := (W.d 0).edge
  have hκ : y 0 - x 0 ≠ 0 := fun h => (W.d 0).ne (by rw [show y 0 = x 0 by linarith])
  set κ := y 0 - x 0 with hκd
  set θ := x 0 + 1 / 2 * κ with hθ
  have hθE : θ ∈ Ioo a b := hE2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 : (1 / 2 : ℝ) ≤ N := by have : (1 : ℝ) ≤ N := by exact_mod_cast W.N_pos
                                  linarith
  have hΓθ : Γ q i x y ((0 : ℕ) + 1 / 2) = q (i 0) (θ * I) := by
    rw [W.Γ_eq (k := 0) (by norm_num) (by norm_num)]; congr 3; push_cast; ring
  have hθL : q (i 0) (θ * I) ∈ frontier (outer V) := by rw [← hΓθ]; exact W.Γ_mem (by norm_num)
  obtain ⟨δ, h3, h4, h5, h6⟩ := H.iso hE hθE
  have hso := H.side_out h3 h4 (fun z hz hz' => by
    obtain ⟨j, θ', -, h7⟩ := H.L_K hz'; exact h6 z hz j θ' h7) hθL
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |κ| = κ := by
    rcases lt_or_gt_of_ne hκ with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hκ0 : 0 < |κ| := abs_pos.2 hκ
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : (σ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hσn]; norm_num)
  set δ₁ := min (δ / 2) (|κ| / 4) with hδ₁
  have hδ0 : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδl : δ₁ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hδκ : δ₁ / |κ| ≤ 1 / 4 := by rw [div_le_iff₀ hκ0]; linarith [min_le_right (δ / 2) (|κ| / 4)]
  have hδκ0 : 0 < δ₁ / |κ| := by positivity
  set φ : ℂ → ℂ := fun ζ => θ * I + σ * ζ with hφ
  have hφB : MapsTo φ (ball 0 δ) (Bx θ δ) := fun ζ hζ => by
    have h7 : ‖(σ : ℂ) * ζ‖ < δ := by rw [norm_mul, hσn, one_mul]; exact mem_ball_zero_iff.1 hζ
    constructor
    · refine lt_of_le_of_lt (le_of_eq ?_) ((abs_re_le_norm _).trans_lt h7); congr 1; simp [hφ]
    · refine lt_of_le_of_lt (le_of_eq ?_) ((abs_im_le_norm _).trans_lt h7); congr 1; simp [hφ]
  have hj := jump (J := Jw q N i x y) hJc W.J_closed (Q := fun ζ => q (i 0) (φ ζ)) (δ := δ₁) (δ' := δ) hδ0 hδl
    ((H.diff (i 0)).comp (by fun_prop) fun ζ hζ => Bx_re h4 (hφB hζ))
    (fun ζ hζ ζ' hζ' h => by have := h5 (hφB hζ) (hφB hζ') h; simpa [hφ, hσ0] using this)
    (t₁ := (1 / 2 - δ₁ / |κ|) / N) (t₂ := (1 / 2 + δ₁ / |κ|) / N) (div_nonneg (by linarith) hN.le) (by gcongr; linarith)
    (by rw [div_le_one hN]; have : (1 : ℝ) ≤ N := by exact_mod_cast W.N_pos
        linarith)
    (y := fun t => |κ| * (N * t - 1 / 2)) (by fun_prop) (by field_simp; ring) (by field_simp; ring)
    (fun t ht => by
      have a1 := (div_le_iff₀ hN).1 ht.1
      have a2 := (le_div_iff₀ hN).1 ht.2
      have a3 : δ₁ = |κ| * (δ₁ / |κ|) := by field_simp
      rw [abs_mul, abs_abs, a3]
      exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) hκ0.le)
    (fun t ht => by
      have a1 := (div_le_iff₀ hN).1 ht.1
      have a2 := (le_div_iff₀ hN).1 ht.2
      rw [W.J_eq (k := 0) ⟨by rw [Nat.cast_zero, zero_div]; by_contra! h; nlinarith, by rw [le_div_iff₀ hN]; push_cast; linarith⟩]
      simp only [hφ]
      congr 1
      have a3 : x 0 + (N * t - ((0 : ℕ) : ℝ)) * κ = θ + σ * (|κ| * (N * t - 1 / 2)) := by
        rw [← mul_assoc, hσκ, hθ]; push_cast; ring
      rw [a3]; push_cast; ring)
    (fun t ht hto h => hto (by
      have h7 := W.Γ_once (k := 0) W.N_pos (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (u := N * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        (by rw [hΓθ]; simpa [hφ, Jw] using h.symm)
      push_cast at h7
      constructor
      · rw [div_lt_iff₀ hN]; linarith
      · rw [lt_div_iff₀ hN]; linarith))
  obtain ⟨η, ⟨-, h7⟩, h8, h9⟩ := (hj.and (Ioo_mem_nhdsGT h3)).exists
  have hη : ∀ s : ℝ, |s| = 1 → φ ((s * η : ℝ) : ℂ) ∈ Bx θ δ ∧ (φ ((s * η : ℝ) : ℂ)).re = σ * (s * η) := fun s hs =>
    ⟨hφB (by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos h8]; exact h9), by simp [hφ]⟩
  obtain ⟨p1, p2⟩ := hη 1 (by simp)
  obtain ⟨m1, m2⟩ := hη (-1) (by simp)
  rw [one_mul] at p1 p2
  rw [neg_one_mul, ofReal_neg] at m1 m2
  rcases hσ with rfl | rfl
  · have e1 := W.wind_out H (hso _ p1 (by rw [p2]; linarith))
    rw [hVc _ (H.inn (i 0) _ (by rw [m2]; linarith : (φ (-(η : ℂ))).re < 0))]
    left; rw [← h7, e1, sub_zero]
  · have e1 := W.wind_out H (hso _ m1 (by rw [m2]; linarith))
    rw [hVc _ (H.inn (i 0) _ (by rw [p2]; linarith : (φ (η : ℂ)).re < 0))]
    right; rw [← h7, e1]; ring

lemma length [Fintype ι] (H : Sys q ε V) {X : Set ℂ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlam : ∀ j, ∀ θ : ℝ, lam X (q j (θ * I)) * ‖deriv (q j) (θ * I)‖ = ℓ) :
    len X (Jw q N i x y) ≤ ENNReal.ofReal (Fintype.card ι * (2 * π * ℓ)) := by
  classical
  have hN := W.Np
  have hπ := Real.pi_pos
  choose a b hE hE1 hE2 hE3 using fun k => (W.d k).edge
  have hab : ∀ k, |y k - x k| = b k - a k := fun k => by
    have := (hE k).lt
    rcases hE3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, abs_of_pos (by linarith)]
    · rw [h1, h2, abs_of_neg (by linarith)]; ring
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ k : Fin N, Icc ((k : ℕ) / N : ℝ) (((k : ℕ) + 1) / N) := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · have hN1 : 0 < N := W.N_pos
      refine mem_iUnion.2 ⟨⟨N - 1, by omega⟩, ?_⟩
      have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [this]
      constructor
      · rw [div_le_iff₀ hN]; rw [h]; linarith
      · rw [le_div_iff₀ hN]; rw [h]; linarith
    · have h1 : 0 ≤ N * t := mul_nonneg hN.le ht.1
      refine mem_iUnion.2 ⟨⟨⌊N * t⌋₊, (Nat.floor_lt h1).2 (by nlinarith)⟩, ?_⟩
      constructor
      · rw [div_le_iff₀ hN]; simp only []; linarith [Nat.floor_le h1]
      · rw [le_div_iff₀ hN]; simp only []; linarith [Nat.lt_floor_add_one (N * t)]
  have hpiece : ∀ k : ℕ, ∫⁻ t in Icc (k / N : ℝ) ((k + 1) / N), ENNReal.ofReal (lam X (Jw q N i x y t) * ‖deriv (Jw q N i x y) t‖) =
      ENNReal.ofReal ℓ * volume (Ioo (a k) (b k)) := fun k => by
    rw [setLIntegral_congr Ioo_ae_eq_Icc.symm, setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (ℓ * (N * |y k - x k|))) measurableSet_Ioo
      fun t ht => ?_, setLIntegral_const, Real.volume_Ioo, Real.volume_Ioo, hab, ← ENNReal.ofReal_mul (by have := (hE k).lt; positivity),
      ← ENNReal.ofReal_mul hℓ]
    · congr 1; field_simp; ring
    · have h1 : Jw q N i x y =ᶠ[𝓝 t] fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht using W.J_eq (Ioo_subset_Icc_self ht)
      simp only []
      rw [h1.deriv_eq, (J_piece (i := i) (x := x) (y := y) (N := N) H k t).deriv, W.J_eq (Ioo_subset_Icc_self ht), norm_mul, ← mul_assoc, hlam]
      congr 2
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hN]
  have hdis : ∀ k < N, ∀ l < N, k ≠ l → i k = i l → Disjoint (Ioo (a k) (b k)) (Ioo (a l) (b l)) := fun k hk l hl hkl hi => by
    have key : ∀ k l, k < l → l < N → i k = i l → Disjoint (Ioo (a k) (b k)) (Ioo (a l) (b l)) := fun k l hkl hl hi => by
      rw [disjoint_left]
      intro θ h1 h2
      obtain ⟨-, e1, e2, -⟩ := (hE k).eq (hE l) h1 (Ioo_subset_Icc_self h2) (by rw [hi])
      refine W.distinct hkl hl hi ?_
      rcases hE3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hE3 l with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key k l h hl hi
    · exact (key l k h hk hi.symm).symm
  have hsum : ∑ k : Fin N, volume (Ioo (a k) (b k)) ≤ Fintype.card ι * ENNReal.ofReal (2 * π) := by
    exact sum_vol (fun k : Fin N => i k) (fun k => Ioo (a k) (b k)) (fun _ => measurableSet_Ioo) (fun k => Ioo_subset_Icc_self.trans (hE k).sub)
      fun k l hkl hi => hdis k k.2 l l.2 (fun h => hkl (Fin.ext h)) hi
  calc len X (Jw q N i x y) ≤ ∑ k : Fin N, ENNReal.ofReal ℓ * volume (Ioo (a k) (b k)) := by
        rw [len]
        refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun k _ => (hpiece k).le
    _ ≤ ENNReal.ofReal ℓ * (Fintype.card ι * ENNReal.ofReal (2 * π)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hℓ]; congr 1; ring

end Walk

/-- **The outer boundary.** -/
theorem exists_loop [Fintype ι] [Nonempty ι] (H : Sys q ε V) : ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ frontier (outer V)) ∧ (∀ z ∈ V, wind J z = 1 ∨ wind J z = -1) ∧
    ∀ (X : Set ℂ) (ℓ : ℝ), 0 ≤ ℓ → (∀ j, ∀ θ : ℝ, lam X (q j (θ * I)) * ‖deriv (q j) (θ * I)‖ = ℓ) →
      len X J ≤ ENNReal.ofReal (Fintype.card ι * (2 * π * ℓ)) := by
  obtain ⟨N, i, x, y, W⟩ := H.exists_walk
  exact ⟨_, W.J_pw H, W.J_closed, W.J_inj, fun t ht => W.J_front ht.1, fun z hz => W.wind_in H hz, fun X ℓ h1 h2 => W.length H h1 h2⟩

end Sys

end PartLoop

end GeneralMultibrot.UnboundedOuterBoundaryGraph
