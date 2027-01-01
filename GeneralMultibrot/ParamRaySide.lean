/- Degree-free adaptation from Kaarel Kurik, mandelbrot-mlc (Apache-2.0),
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296;
ParamRays.lean §Side: exact first-hit sides for holomorphic embeddings. -/
module
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.PlaneCrossing
public import GeneralMultibrot.ActualLogRayAnalytic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
set_option maxHeartbeats 2400000

/-! ## The side of a curve: an elementary substitute for transversal crossings

`V` is holomorphic and injective near the real segment `[g₀, g₁]`; a horizontal segment starts on the left of the curve `V [g₀, g₁]`, which
goes upwards across it. Near the first hit the horizontal segment is on the side `Im L > 0` of the curve. (The paper: Section 17.6 uses a
regular value of a Green function and counts transversal crossings with signs.) -/

namespace GeneralMultibrot.ParamRays.Side

lemma exists_lift {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {F : Y → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) (x₀ : Y) : ∃ q : Y → ℂ, Continuous q ∧ ∀ x, exp (q x) = F x := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨F, hF⟩ : C(Y, ℂ))
    (a₀ := x₀) (e₀ := log (F x₀)) (exp_log (h0 _)) (fun x => h0 x)
  exact ⟨L, L.continuous, fun x => congrFun hL x⟩

/-- `w/|w|` -/
noncomputable def un (w : ℂ) : ℂ := w / ‖w‖

lemma un_exp (z : ℂ) : exp (z.im * I) = un (exp z) := by
  have h : exp z = exp z.re * exp (z.im * I) := by rw [← exp_add, re_add_im]
  have h2 : (exp z.re : ℂ) ≠ 0 := exp_ne_zero _
  rw [un, norm_exp, ofReal_exp, eq_div_iff h2, h]; ring

lemma un_arg {w : ℂ} (h : w ≠ 0) : exp (arg w * I) = un w := by
  have := un_exp (log w)
  rwa [log_im, exp_log h] at this

lemma un_ne {w : ℂ} (h : w ≠ 0) : un w ≠ 0 := div_ne_zero h (by exact_mod_cast (norm_pos_iff.2 h).ne')

lemma un_conj {w : ℂ} (h : w ≠ 0) : un w * un (conj w) = 1 := by
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h).ne'
  rw [un, un, norm_conj, div_mul_div_comm, mul_conj, normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero h1 h1)]
  push_cast; ring

lemma un_mul (a b : ℂ) : un (a * b) = un a * un b := by rw [un, un, un, norm_mul]; push_cast; exact mul_div_mul_comm _ _ _ _

lemma un_pos {r : ℝ} (h : 0 < r) : un r = 1 := by
  rw [un, norm_real, Real.norm_of_nonneg h.le]; exact div_self (by exact_mod_cast h.ne')

lemma un_neg {r : ℝ} (h : r < 0) : un r = -1 := by
  rw [un, norm_real, Real.norm_of_nonpos h.le]; push_cast; rw [div_neg, div_self (by exact_mod_cast h.ne)]

/-- a continuous argument of a constant is constant -/
lemma const_arg {S : Set ℝ} (hS : IsPreconnected S) {N : ℝ → ℝ} (hN : ContinuousOn N S) {c : ℂ}
    (h : ∀ x ∈ S, exp (N x * I) = c) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : N a = N b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ N a < N b := fun a ha b hb hlt => by
    have h1 : exp (N b * I) = exp (N a * I) := (h b hb).trans (h a ha).symm
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : N b = N a + k * (2 * π) := by
      have h3 : ((N b : ℝ) : ℂ) * I = ((N a + k * (2 * π) : ℝ) : ℂ) * I := by rw [hk]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero h3
    have hpi := Real.pi_pos
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := by by_contra! h0; nlinarith
      exact_mod_cast this
    obtain ⟨x, hx, hxN⟩ := hS.intermediate_value ha hb hN (show N a + π ∈ Icc (N a) (N b) from ⟨by linarith, by nlinarith⟩)
    have h4 := h x hx
    rw [hxN, ← h a ha, ofReal_add, add_mul, exp_add, exp_pi_mul_I] at h4
    have h5 := exp_ne_zero (N a * I)
    have h6 : (2 : ℂ) * exp (N a * I) = 0 := by linear_combination -h4
    simp [h5] at h6
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- divided differences of an injective function -/
lemma divdiff {V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hV : DifferentiableOn ℂ V U) (hi : InjOn V U) {g₀ g₁ η : ℝ} (hg : g₀ ≤ g₁)
    (hη : 0 ≤ η) (hR : Icc g₀ g₁ ×ℂ Icc (-η) η ⊆ U) : ∃ q : ℝ × ℂ → ℂ, Continuous q ∧ ∀ s ∈ Icc g₀ g₁, ∀ L ∈ Icc g₀ g₁ ×ℂ Icc (-η) η,
      V s - V L = (s - L) * exp (q (s, L)) := by
  classical
  set R := Icc g₀ g₁ ×ℂ Icc (-η) η with hRd
  set Q : ℂ × ℂ → ℂ := fun x => if x.1 = x.2 then deriv V x.1 else (V x.1 - V x.2) / (x.1 - x.2) with hQ
  have hQc : ∀ a ∈ U, ∀ b ∈ U, ContinuousAt Q (a, b) := fun a ha b hb => by
    have ca : ContinuousAt V a := (hV.differentiableAt (hU.mem_nhds ha)).continuousAt
    have cb : ContinuousAt V b := (hV.differentiableAt (hU.mem_nhds hb)).continuousAt
    rcases eq_or_ne a b with rfl | hab
    · have h1 := (hV.analyticAt (hU.mem_nhds ha)).hasStrictDerivAt
      have h2 : ContinuousAt (deriv V) a := (hV.analyticAt (hU.mem_nhds ha)).deriv.continuousAt
      have h3 : ContinuousAt (fun x : ℂ × ℂ => deriv V x.1) (a, a) := ContinuousAt.comp (g := deriv V) h2 continuousAt_fst
      have h4 := h1.isLittleO
      rw [Metric.continuousAt_iff']
      intro ε hε
      have e0 : Q (a, a) = deriv V a := by simp only [hQ, ite_true]
      filter_upwards [Metric.continuousAt_iff'.1 h3 ε hε, h4.def (half_pos hε)] with x h5 h6
      rw [e0]
      by_cases hx : x.1 = x.2
      · simp only [hQ, hx, ite_true] at h5 ⊢; exact h5
      · have hx' : x.1 - x.2 ≠ 0 := sub_ne_zero.2 hx
        have e1 : Q x - deriv V a = (V x.1 - V x.2 - (x.1 - x.2) • deriv V a) / (x.1 - x.2) := by
          simp only [hQ, hx, ite_false, smul_eq_mul]; field_simp
        rw [dist_eq_norm, e1, norm_div, div_lt_iff₀ (norm_pos_iff.2 hx')]
        have := norm_pos_iff.2 hx'
        rw [ContinuousLinearMap.toSpanSingleton_apply] at h6
        nlinarith
    · have h1 : ContinuousAt (fun x : ℂ × ℂ => (V x.1 - V x.2) / (x.1 - x.2)) (a, b) :=
        ((ContinuousAt.comp (g := V) (f := fun x : ℂ × ℂ => x.1) ca continuousAt_fst).sub
          (ContinuousAt.comp (g := V) (f := fun x : ℂ × ℂ => x.2) cb continuousAt_snd)).div (by fun_prop) (sub_ne_zero.2 hab)
      refine h1.congr ?_
      have h2 : ∀ᶠ x : ℂ × ℂ in 𝓝 (a, b), x.1 ≠ x.2 := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hab
      filter_upwards [h2] with x hx
      simp only [hQ, hx, ite_false]
  have hQ0 : ∀ a ∈ U, ∀ b ∈ U, Q (a, b) ≠ 0 := fun a ha b hb => by
    by_cases hab : a = b
    · simp only [hQ, hab, ite_true]; exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hU hV hi hb
    · simp only [hQ, hab, ite_false]
      exact div_ne_zero (sub_ne_zero.2 fun h => hab (hi ha hb h)) (sub_ne_zero.2 hab)
  have hcl : ∀ z, GeneralMultibrot.PlaneCrossing.clamp g₀ g₁ (-η) η z ∈ R := fun z => GeneralMultibrot.PlaneCrossing.clamp_mem hg (by linarith) z
  have hcc := GeneralMultibrot.PlaneCrossing.continuous_clamp g₀ g₁ (-η) η
  obtain ⟨q, hq, hqe⟩ := exists_lift (Y := ℝ × ℂ) (F := fun x => Q (GeneralMultibrot.PlaneCrossing.clamp g₀ g₁ (-η) η x.1, GeneralMultibrot.PlaneCrossing.clamp g₀ g₁ (-η) η x.2))
    (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Q)
      (f := fun x : ℝ × ℂ => (GeneralMultibrot.PlaneCrossing.clamp g₀ g₁ (-η) η x.1, GeneralMultibrot.PlaneCrossing.clamp g₀ g₁ (-η) η x.2)) (hQc _ (hR (hcl _)) _ (hR (hcl _)))
      (by fun_prop)) (fun x => hQ0 _ (hR (hcl _)) _ (hR (hcl _))) (0, 0)
  refine ⟨q, hq, fun s hs L hL => ?_⟩
  have hsR : (s : ℂ) ∈ R := ⟨by simpa using hs, by simpa using hη⟩
  rw [hqe]
  simp only
  rw [GeneralMultibrot.PlaneCrossing.clamp_of_mem hsR, GeneralMultibrot.PlaneCrossing.clamp_of_mem hL]
  by_cases h : (s : ℂ) = L
  · rw [h]; ring
  · simp only [hQ, h, ite_false]; rw [mul_div_cancel₀ _ (sub_ne_zero.2 h)]

lemma arg_cont : ContinuousOn arg {w | 0 ≤ w.im ∧ w ≠ 0} := by
  rintro w ⟨h1, h2⟩
  by_cases h : w ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have h3 : w.re < 0 := h.1.lt_of_ne fun h4 => h2 (Complex.ext h4 h.2)
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero h3 h.2).mono fun z hz => hz.1

lemma arg_lim_neg {g G : ℝ} (h : g < G) : Tendsto (fun L : ℂ => arg (g - L)) (𝓝[{L | L.im < 0}] (G : ℂ)) (𝓝 π) := by
  have h1 : ((g : ℂ) - G).re < 0 := by simpa using h
  have h2 : ((g : ℂ) - G).im = 0 := by simp
  have h3 := (continuousWithinAt_arg_of_re_neg_of_im_zero h1 h2).tendsto
  rw [arg_eq_pi_iff.2 ⟨h1, h2⟩] at h3
  refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun L : ℂ => (g : ℂ) - L).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with L hL
  have : L.im < 0 := hL
  show 0 ≤ ((g : ℂ) - L).im
  simp; linarith

lemma arg_lim_pos {g G : ℝ} (h : g < G) : Tendsto (fun L : ℂ => arg (g - L)) (𝓝[{L | 0 < L.im}] (G : ℂ)) (𝓝 (-π)) := by
  have h1 : ((g : ℂ) - G).re < 0 := by simpa using h
  have h2 : ((g : ℂ) - G).im = 0 := by simp
  refine (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h1 h2).comp
    (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun L : ℂ => (g : ℂ) - L).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with L hL
  have : 0 < L.im := hL
  show ((g : ℂ) - L).im < 0
  simp; linarith

lemma arg_lim_zero {g G : ℝ} (h : G < g) : Tendsto (fun L : ℂ => arg (g - L)) (𝓝 (G : ℂ)) (𝓝 0) := by
  have h1 : (g : ℂ) - G ∈ slitPlane := Or.inl (by simpa using h)
  have h2 : arg ((g : ℂ) - G) = 0 := by rw [← ofReal_sub]; exact arg_ofReal_of_nonneg (by linarith)
  have h3 := (continuousAt_arg h1).tendsto
  rw [h2] at h3
  exact h3.comp ((by fun_prop : Continuous fun L : ℂ => (g : ℂ) - L).tendsto _)

/-- the difference of the arguments of `P₁ - z`, in `[0, π]`, and of `P₂ - z`, in `[-π, 0]` -/
noncomputable def AA (P₁ P₂ z : ℂ) : ℝ := arg (P₁ - z) + arg (conj (P₂ - z))

lemma AA_un {P₁ P₂ z : ℂ} (h1 : P₁ - z ≠ 0) (h2 : P₂ - z ≠ 0) : exp (AA P₁ P₂ z * I) * un (P₂ - z) = un (P₁ - z) := by
  have h3 : conj (P₂ - z) ≠ 0 := (map_ne_zero _).2 h2
  rw [AA, ofReal_add, add_mul, exp_add, un_arg h1, un_arg h3]
  linear_combination un (P₁ - z) * un_conj h2

lemma AA_cont (P₁ P₂ : ℂ) : ContinuousOn (AA P₁ P₂) {z | P₂.im ≤ z.im ∧ z.im ≤ P₁.im ∧ P₁ - z ≠ 0 ∧ P₂ - z ≠ 0} := by
  have h1 : ContinuousOn (fun z => arg (P₁ - z)) {z | P₂.im ≤ z.im ∧ z.im ≤ P₁.im ∧ P₁ - z ≠ 0 ∧ P₂ - z ≠ 0} :=
    arg_cont.comp (by fun_prop) fun z hz => ⟨by rw [sub_im]; linarith [hz.2.1], hz.2.2.1⟩
  have h2 : ContinuousOn (fun z => arg (conj (P₂ - z))) {z | P₂.im ≤ z.im ∧ z.im ≤ P₁.im ∧ P₁ - z ≠ 0 ∧ P₂ - z ≠ 0} :=
    arg_cont.comp (continuous_conj.comp (by fun_prop)).continuousOn fun z hz =>
      ⟨by rw [conj_im, sub_im]; linarith [hz.1], (map_ne_zero _).2 hz.2.2.2⟩
  exact h1.add h2

/-- two continuous logarithms have the same variation -/
lemma var_uniq {g₀ g₁ : ℝ} (hg : g₀ ≤ g₁) {l l' : ℝ → ℂ} (h : ContinuousOn l (Icc g₀ g₁)) (h' : ContinuousOn l' (Icc g₀ g₁))
    (he : ∀ s ∈ Icc g₀ g₁, exp (l s) = exp (l' s)) : (l g₁).im - (l g₀).im = (l' g₁).im - (l' g₀).im := by
  have := const_arg (S := Icc g₀ g₁) isPreconnected_Icc (N := fun s => (l s - l' s).im) (c := 1)
    (continuous_im.comp_continuousOn (h.sub h')) (fun s hs => by
      rw [un_exp, exp_sub, he s hs, div_self (exp_ne_zero _)]; simp [un]) (left_mem_Icc.2 hg) (right_mem_Icc.2 hg)
  simp only [sub_im] at this
  linarith

/-- **Constancy of the variation** along a horizontal segment that misses the curve. -/
lemma var_const {γ : ℝ → ℂ} {g₀ g₁ y : ℝ} (hg : g₀ ≤ g₁) (hγ : ContinuousOn γ (Icc g₀ g₁)) (h0 : (γ g₀).im < y) (h1 : y < (γ g₁).im)
    {a b : ℝ} (hab : a ≤ b) (hne : ∀ x ∈ Icc a b, ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I) {la lb : ℝ → ℂ}
    (ha : ContinuousOn la (Icc g₀ g₁)) (hb : ContinuousOn lb (Icc g₀ g₁)) (hae : ∀ s ∈ Icc g₀ g₁, exp (la s) = γ s - (a + y * I))
    (hbe : ∀ s ∈ Icc g₀ g₁, exp (lb s) = γ s - (b + y * I)) :
    (la g₁).im - (la g₀).im - AA (γ g₁) (γ g₀) (a + y * I) = (lb g₁).im - (lb g₀).im - AA (γ g₁) (γ g₀) (b + y * I) := by
  have hF : Continuous fun x : ℝ × ℝ => γ (projIcc g₀ g₁ hg x.1) - ((projIcc a b hab x.2 : ℝ) + y * I) := by
    have h2 : Continuous fun x : ℝ => γ (projIcc g₀ g₁ hg x) :=
      (continuousOn_iff_continuous_domRestrict.1 hγ).comp continuous_projIcc
    have h3 : Continuous fun x : ℝ => ((projIcc a b hab x : ℝ) : ℂ) := continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
    exact (h2.comp continuous_fst).sub ((h3.comp continuous_snd).add continuous_const)
  obtain ⟨q, hq, hqe⟩ := exists_lift hF (fun x => sub_ne_zero.2 (hne _ (projIcc a b hab x.2).2 _ (projIcc g₀ g₁ hg x.1).2)) (0, 0)
  have hqe' : ∀ s ∈ Icc g₀ g₁, ∀ x ∈ Icc a b, exp (q (s, x)) = γ s - (x + y * I) := fun s hs x hx => by
    rw [hqe]; simp only [projIcc_of_mem hg hs, projIcc_of_mem hab hx]
  have m0 := left_mem_Icc.2 hg
  have m1 := right_mem_Icc.2 hg
  have hac : ContinuousOn (fun x : ℝ => AA (γ g₁) (γ g₀) (x + y * I)) (Icc a b) := by
    refine (AA_cont _ _).comp (by fun_prop) fun x hx => ?_
    have : ((x : ℂ) + y * I).im = y := by simp
    refine ⟨by rw [this]; exact h0.le, by rw [this]; exact h1.le, sub_ne_zero.2 (hne x hx _ m1), sub_ne_zero.2 (hne x hx _ m0)⟩
  have h2 := const_arg (S := Icc a b) isPreconnected_Icc (N := fun x => (q (g₁, x)).im - (q (g₀, x)).im - AA (γ g₁) (γ g₀) (x + y * I)) (c := 1)
    (((continuous_im.comp (hq.comp (by fun_prop))).sub (continuous_im.comp (hq.comp (by fun_prop)))).continuousOn.sub hac) (fun x hx => by
      have n1 := sub_ne_zero.2 (hne x hx _ m1)
      have n0 := sub_ne_zero.2 (hne x hx _ m0)
      push_cast
      rw [sub_mul, sub_mul, exp_sub, exp_sub, un_exp, un_exp, hqe' _ m1 x hx, hqe' _ m0 x hx, div_div,
        mul_comm (un _), AA_un n1 n0, div_self (un_ne n1)]) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have h3 := var_uniq hg ha (l' := fun s => q (s, a)) (by fun_prop) (fun s hs => by rw [hae s hs, hqe' s hs a (left_mem_Icc.2 hab)])
  have h4 := var_uniq hg hb (l' := fun s => q (s, b)) (by fun_prop) (fun s hs => by rw [hbe s hs, hqe' s hs b (right_mem_Icc.2 hab)])
  rw [h3, h4]; exact h2

lemma inv_at {V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hV : DifferentiableOn ℂ V U) (hi : InjOn V U) {a : ℂ} (ha : a ∈ U) :
    ContinuousAt (Function.invFunOn V U) (V a) ∧ ∀ᶠ z in 𝓝 (V a), Function.invFunOn V U z ∈ U ∧ V (Function.invFunOn V U z) = z := by
  have h1 := (hV.analyticAt (hU.mem_nhds ha)).hasStrictDerivAt
  have h2 := h1.map_nhds_eq (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hU hV hi ha)
  have h3 : ∀ w ∈ U, Function.invFunOn V U (V w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  constructor
  · rw [ContinuousAt, h3 a ha, ← h2, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hU.mem_nhds ha] with w hw using (h3 w hw).symm
  · rw [← h2, eventually_map]
    filter_upwards [hU.mem_nhds ha] with w hw
    rw [h3 w hw]; exact ⟨hw, rfl⟩

/-- **The side of the first hit.** The horizontal segment at height `y` starts at `xp`, on the left of the curve `V [g₀, g₁]`, and ends at
`xq`, on its right; the curve goes from below the height `y` to above. Arbitrarily close to its first hit `x₁` with the curve, before it,
the segment contains points `V L` with `Im L > 0`. -/
theorem first_hit {V : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hV : DifferentiableOn ℂ V U) (hi : InjOn V U) {g₀ g₁ : ℝ} (hg : g₀ < g₁)
    (hJ : ∀ s ∈ Icc g₀ g₁, (s : ℂ) ∈ U) {y xp xq : ℝ} (hlo : ∀ s ∈ Icc g₀ g₁, (V g₀).im ≤ (V s).im)
    (hhi : ∀ s ∈ Icc g₀ g₁, (V s).im ≤ (V g₁).im) (h0 : (V g₀).im < y) (h1 : y < (V g₁).im)
    (hp : ∀ s ∈ Icc g₀ g₁, 0 < ((V s).re - xp) + ((V s).im - y)) (hq : ∀ s ∈ Icc g₀ g₁, 0 < (xq - (V s).re) + ((V s).im - y)) :
    ∃ x₁ ∈ Ioo xp xq, ∃ G ∈ Ioo g₀ g₁, V G = x₁ + y * I ∧ (∀ x ∈ Ico xp x₁, ∀ s ∈ Icc g₀ g₁, V s ≠ x + y * I) ∧
      ∀ ε > 0, ∃ x ∈ Ico xp x₁, ∃ L : ℂ, ‖L - G‖ < ε ∧ 0 < L.im ∧ V L = x + y * I := by
  have hpi := Real.pi_pos
  set γ : ℝ → ℂ := fun s => V s with hγd
  have m0 := left_mem_Icc.2 hg.le
  have m1 := right_mem_Icc.2 hg.le
  have hγ : ContinuousOn γ (Icc g₀ g₁) := fun s hs =>
    (ContinuousAt.comp (g := V) (f := fun s : ℝ => (s : ℂ)) (hV.differentiableAt (hU.mem_nhds (hJ s hs))).continuousAt
      continuous_ofReal.continuousAt).continuousWithinAt
  have hzim : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun x => by simp
  have hzre : ∀ x : ℝ, ((x : ℂ) + y * I).re = x := fun x => by simp
  -- the hits
  set K : Set ℝ := re '' (γ '' {s ∈ Icc g₀ g₁ | (γ s).im = y}) with hK
  have hKc : IsCompact K := by
    refine IsCompact.image (IsCompact.image_of_continuousOn ?_ (hγ.mono fun s hs => hs.1)) continuous_re
    refine isCompact_Icc.of_isClosed_subset ?_ fun s hs => hs.1
    exact (continuous_im.comp_continuousOn hγ).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := y))
  have hKiff : ∀ x, x ∈ K ↔ ∃ s ∈ Icc g₀ g₁, γ s = x + y * I := fun x => by
    constructor
    · rintro ⟨-, ⟨s, ⟨hs, h⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, by conv_lhs => rw [← re_add_im (γ s), h]⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨γ s, ⟨s, ⟨hs, by rw [h, hzim]⟩, rfl⟩, by rw [h, hzre]⟩
  have hKn : K.Nonempty := by
    obtain ⟨s, hs, h⟩ := intermediate_value_Icc hg.le (continuous_im.comp_continuousOn hγ) ⟨h0.le, h1.le⟩
    exact ⟨_, _, ⟨s, ⟨hs, h⟩, rfl⟩, rfl⟩
  have hKI : ∀ x ∈ K, x ∈ Ioo xp xq := fun x hx => by
    obtain ⟨s, hs, h⟩ := (hKiff x).1 hx
    have e1 := hp s hs
    have e2 := hq s hs
    change 0 < ((γ s).re - _) + ((γ s).im - _) at e1
    change 0 < (_ - (γ s).re) + ((γ s).im - _) at e2
    rw [h, hzim, hzre] at e1 e2
    constructor <;> linarith
  have hhit : ∀ x ∈ K, ∃ G ∈ Ioo g₀ g₁, γ G = x + y * I := fun x hx => by
    obtain ⟨s, hs, h⟩ := (hKiff x).1 hx
    have e : (γ s).im = y := by rw [h, hzim]
    refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, h⟩
    · rintro rfl; exact h0.ne e
    · rintro rfl; exact h1.ne' e
  set x₁ := sInf K
  set x₂ := sSup K
  have hx₁ : x₁ ∈ K := hKc.sInf_mem hKn
  have hx₂ : x₂ ∈ K := hKc.sSup_mem hKn
  have b1 : ∀ x < x₁, ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I := fun x hx s hs h =>
    absurd (csInf_le hKc.bddBelow ((hKiff x).2 ⟨s, hs, h⟩)) (not_le.2 hx)
  have b2 : ∀ x, x₂ < x → ∀ s ∈ Icc g₀ g₁, γ s ≠ x + y * I := fun x hx s hs h =>
    absurd (le_csSup hKc.bddAbove ((hKiff x).2 ⟨s, hs, h⟩)) (not_le.2 hx)
  obtain ⟨G₁, hG₁, hγ₁⟩ := hhit x₁ hx₁
  obtain ⟨G₂, hG₂, hγ₂⟩ := hhit x₂ hx₂
  refine ⟨x₁, hKI _ hx₁, G₁, hG₁, hγ₁, fun x hx => b1 x hx.2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hcon⟩ := hcon
  -- a rectangle
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, Icc g₀ g₁ ×ℂ Icc (-η) η ⊆ U := by
    have hS : IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc g₀ g₁) := isCompact_Icc.image continuous_ofReal
    obtain ⟨η, hη, h⟩ := hS.exists_cthickening_subset_open hU (image_subset_iff.2 fun s hs => hJ s hs)
    refine ⟨η, hη, fun z hz => h (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz.1) ?_)⟩
    have e : z - (z.re : ℂ) = z.im * I := by linear_combination -(re_add_im z)
    rw [dist_eq_norm, e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
    exact hz.2
  obtain ⟨q, hqc, hqe⟩ := divdiff hU hV hi hg.le hη.le hηU
  have hreal : ∀ s ∈ Icc g₀ g₁, (s : ℂ) ∈ Icc g₀ g₁ ×ℂ Icc (-η) η := fun s hs => ⟨by simpa using hs, by simpa using hη.le⟩
  -- the constant along the curve
  set B : ℂ → ℝ := fun L => (q (g₁, L)).im - (q (g₀, L)).im - AA (γ g₁) (γ g₀) (V L) with hB
  have hE : B G₁ = B G₂ := by
    refine const_arg (S := Ioo g₀ g₁) isPreconnected_Ioo (N := fun G : ℝ => B G) (c := -1) ?_ (fun G hG => ?_) hG₁ hG₂
    · have h2 : ContinuousOn (fun G : ℝ => AA (γ g₁) (γ g₀) (γ G)) (Ioo g₀ g₁) :=
        (AA_cont _ _).comp (hγ.mono Ioo_subset_Icc_self) fun G hG => by
          have hG' := Ioo_subset_Icc_self hG
          refine ⟨hlo G hG', hhi G hG', sub_ne_zero.2 fun h => hG.2.ne' ?_, sub_ne_zero.2 fun h => hG.1.ne ?_⟩
          · exact_mod_cast hi (hJ _ m1) (hJ _ hG') h
          · exact_mod_cast hi (hJ _ m0) (hJ _ hG') h
      exact ((continuous_im.comp (hqc.comp (by fun_prop))).sub (continuous_im.comp (hqc.comp (by fun_prop)))).continuousOn.sub h2
    · have hG' := Ioo_subset_Icc_self hG
      have n1 : γ g₁ - V G ≠ 0 := sub_ne_zero.2 fun h => hG.2.ne' (by exact_mod_cast hi (hJ _ m1) (hJ _ hG') h)
      have n0 : γ g₀ - V G ≠ 0 := sub_ne_zero.2 fun h => hG.1.ne (by exact_mod_cast hi (hJ _ m0) (hJ _ hG') h)
      have k1 : un (γ g₁ - V G) = exp ((q (g₁, G)).im * I) := by
        rw [un_exp]
        show un (V g₁ - V G) = _
        rw [hqe _ m1 _ (hreal G hG'), un_mul, ← ofReal_sub, un_pos (sub_pos.2 hG.2), one_mul]
      have k0 : un (γ g₀ - V G) = -exp ((q (g₀, G)).im * I) := by
        rw [un_exp]
        show un (V g₀ - V G) = _
        rw [hqe _ m0 _ (hreal G hG'), un_mul, ← ofReal_sub, un_neg (sub_neg.2 hG.1), neg_one_mul]
      have k := AA_un n1 n0
      rw [k1, k0] at k
      simp only [hB]
      push_cast
      rw [sub_mul, sub_mul, exp_sub, exp_sub, ← k]
      have := exp_ne_zero ((q (g₀, G)).im * I)
      have := exp_ne_zero (AA (γ g₁) (γ g₀) (V G) * I)
      field_simp
  -- the left and the right end
  have hEp : ∀ l : ℝ → ℂ, ContinuousOn l (Icc g₀ g₁) → ∀ x ∈ Ico xp x₁, (∀ s ∈ Icc g₀ g₁, exp (l s) = γ s - (x + y * I)) →
      (l g₁).im - (l g₀).im - AA (γ g₁) (γ g₀) (x + y * I) = 0 := fun l hl x hx hle => by
    have hs : ∀ s ∈ Icc g₀ g₁, γ s - (xp + y * I) ∈ slitPlane := fun s hs => by
      have e1 := hp s hs
      change 0 < ((γ s).re - _) + ((γ s).im - _) at e1
      rw [mem_slitPlane_iff, sub_re, sub_im, hzre, hzim]
      by_cases h : (γ s).im - y = 0
      · left; linarith
      · exact Or.inr h
    rw [← var_const (la := fun s => log (γ s - (xp + y * I))) hg.le hγ h0 h1 hx.1 (fun x' hx' => b1 x' (hx'.2.trans_lt hx.2))
      ((hγ.sub continuousOn_const).clog hs) hl (fun s hs' => exp_log (slitPlane_ne_zero (hs s hs'))) hle]
    have e2 : arg (conj (γ g₀ - (xp + y * I))) = -arg (γ g₀ - (xp + y * I)) := by
      rw [arg_conj, ite_eq_right]
      intro h
      have := (arg_eq_pi_iff.1 h).2
      rw [sub_im, hzim] at this; linarith
    rw [AA, e2, log_im, log_im]; ring
  have hEq : ∀ l : ℝ → ℂ, ContinuousOn l (Icc g₀ g₁) → ∀ x ∈ Ioc x₂ xq, (∀ s ∈ Icc g₀ g₁, exp (l s) = γ s - (x + y * I)) →
      (l g₁).im - (l g₀).im - AA (γ g₁) (γ g₀) (x + y * I) = -(2 * π) := fun l hl x hx hle => by
    have hs : ∀ s ∈ Icc g₀ g₁, -(γ s - (xq + y * I)) ∈ slitPlane := fun s hs => by
      have e1 := hq s hs
      change 0 < (_ - (γ s).re) + ((γ s).im - _) at e1
      rw [mem_slitPlane_iff, neg_re, neg_im, sub_re, sub_im, hzre, hzim]
      by_cases h : (γ s).im - y = 0
      · left; linarith
      · exact Or.inr (neg_ne_zero.2 h)
    rw [var_const (lb := fun s => log (-(γ s - (xq + y * I))) + π * I) hg.le hγ h0 h1 hx.2 (fun x' hx' => b2 x' (hx.1.trans_le hx'.1))
      hl (((hγ.sub continuousOn_const).neg.clog hs).add continuousOn_const) hle (fun s hs' => by
        rw [exp_add, exp_log (slitPlane_ne_zero (hs s hs')), exp_pi_mul_I]; ring)]
    have i0 : (γ g₀ - (xq + y * I)).im < 0 := by rw [sub_im, hzim]; exact sub_neg.2 h0
    have i1 : 0 < (γ g₁ - (xq + y * I)).im := by rw [sub_im, hzim]; exact sub_pos.2 h1
    have e2 : arg (conj (γ g₀ - (xq + y * I))) = -arg (γ g₀ - (xq + y * I)) := by
      rw [arg_conj, ite_eq_right]
      intro h
      exact i0.ne (arg_eq_pi_iff.1 h).2
    rw [AA, e2, add_im, add_im, log_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos i1, arg_neg_eq_arg_add_pi_of_im_neg i0]; ring
  -- near a hit
  set W := Function.invFunOn V U
  have near : ∀ (x' G : ℝ) (_ : G ∈ Ioo g₀ g₁) (_ : γ G = x' + y * I) (l : Filter ℝ) (_ : l ≤ 𝓝 x'),
      Tendsto (fun x : ℝ => W (x + y * I)) l (𝓝 (G : ℂ)) ∧ Tendsto (fun x : ℝ => B (W (x + y * I))) l (𝓝 (B G)) ∧
        ∀ᶠ x : ℝ in l, V (W (x + y * I)) = x + y * I ∧ W (x + y * I) ∈ Icc g₀ g₁ ×ℂ Icc (-η) η := fun x' G hG hγG l hl => by
    have hG' := Ioo_subset_Icc_self hG
    obtain ⟨c1, c2⟩ := inv_at hU hV hi (hJ G hG')
    have c3 : W (V G) = G := hi.leftInvOn_invFunOn (hJ G hG')
    have c4 : V G = x' + y * I := hγG
    have t1 : Tendsto (fun x : ℝ => (x : ℂ) + y * I) l (𝓝 (V G)) := by
      rw [c4]; exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).tendsto x').mono_left hl
    have t2 : Tendsto (fun x : ℝ => W (x + y * I)) l (𝓝 (G : ℂ)) := by
      have := c1.tendsto.comp t1
      change Tendsto _ l (𝓝 (W (V G))) at this
      rw [c3] at this; exact this
    refine ⟨t2, ?_, ?_⟩
    · have hBc : ContinuousAt B G := by
        have k1 : ContinuousAt (fun L : ℂ => AA (γ g₁) (γ g₀) (V L)) G := by
          have h3 : ContinuousAt (AA (γ g₁) (γ g₀)) (V G) := by
            refine (AA_cont _ _).continuousAt (mem_of_superset ((isOpen_Ioo.preimage continuous_im).mem_nhds
              (show (V G).im ∈ Ioo (γ g₀).im (γ g₁).im from by rw [c4, hzim]; exact ⟨h0, h1⟩)) fun z hz => ?_)
            refine ⟨hz.1.le, hz.2.le, sub_ne_zero.2 fun h => ?_, sub_ne_zero.2 fun h => ?_⟩
            · exact hz.2.ne' (congrArg im h)
            · exact hz.1.ne (congrArg im h)
          exact ContinuousAt.comp (g := AA (γ g₁) (γ g₀)) h3 (hV.differentiableAt (hU.mem_nhds (hJ G hG'))).continuousAt
        exact (((continuous_im.comp (hqc.comp (by fun_prop))).sub (continuous_im.comp (hqc.comp (by fun_prop)))).continuousAt).sub k1
      exact hBc.tendsto.comp t2
    · have k1 : Icc g₀ g₁ ×ℂ Icc (-η) η ∈ 𝓝 (G : ℂ) :=
        inter_mem (continuous_re.continuousAt.preimage_mem_nhds (by simpa using Icc_mem_nhds hG.1 hG.2))
          (continuous_im.continuousAt.preimage_mem_nhds (by simpa using Icc_mem_nhds (neg_lt_zero.2 hη) hη))
      filter_upwards [t1.eventually c2, t2 k1] with x k2 k3 using ⟨k2.2, k3⟩
  have value : ∀ x : ℝ, ∀ L : ℂ, V L = x + y * I → L ∈ Icc g₀ g₁ ×ℂ Icc (-η) η → L.im ≠ 0 →
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc g₀ g₁) ∧ (∀ s ∈ Icc g₀ g₁, exp (l s) = γ s - (x + y * I)) ∧
        (l g₁).im - (l g₀).im - AA (γ g₁) (γ g₀) (x + y * I) = B L + (arg (g₁ - L) - arg (g₀ - L)) := fun x L hL hLR hLi => by
    have hs : ∀ s : ℝ, (s : ℂ) - L ∈ slitPlane := fun s => Or.inr (by simpa using hLi)
    refine ⟨fun s => q (s, L) + log (s - L), ?_, fun s hs' => ?_, ?_⟩
    · exact Continuous.continuousOn ((hqc.comp (by fun_prop)).add (Continuous.clog (by fun_prop) hs))
    · rw [exp_add, exp_log (slitPlane_ne_zero (hs s)), mul_comm, ← hqe s hs' L hLR, hL]
    · simp only [hB, add_im, log_im]; rw [hL]; ring
  -- the first hit
  have f1 : B G₁ - π = 0 := by
    obtain ⟨t1, t2, t3⟩ := near x₁ G₁ hG₁ hγ₁ (𝓝[<] x₁) nhdsWithin_le_nhds
    have k0 : ∀ᶠ x : ℝ in 𝓝[<] x₁, x ∈ Ico xp x₁ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (hKI _ hx₁).1)] with x k1 k2 using ⟨k2.le, k1⟩
    have k1 : ∀ᶠ x : ℝ in 𝓝[<] x₁, (W (x + y * I)).im < 0 := by
      filter_upwards [k0, t3, t1 (ball_mem_nhds _ hε)] with x k2 k3 k4
      refine lt_of_le_of_ne (not_lt.1 fun k5 => hcon x k2 _ (by simpa [dist_eq_norm] using k4) k5 k3.1) fun k5 => ?_
      have k6 : W (x + y * I) = ((W (x + y * I)).re : ℂ) := Complex.ext rfl (by simpa using k5)
      refine b1 x k2.2 _ k3.2.1 ?_
      show V _ = _
      rw [← k6, k3.1]
    have t4 : Tendsto (fun x : ℝ => W (x + y * I)) (𝓝[<] x₁) (𝓝[{L | L.im < 0}] (G₁ : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨t1, k1⟩
    have t5 := t2.add (((arg_lim_zero hG₁.2).comp t1).sub ((arg_lim_neg hG₁.1).comp t4))
    have t6 := tendsto_nhds_unique (t5.congr' (f₂ := fun _ => (0 : ℝ)) (by
      filter_upwards [k0, k1, t3] with x k2 k3 k4
      obtain ⟨l, l1, l2, l3⟩ := value x _ k4.1 k4.2 k3.ne
      rw [hEp l l1 x k2 l2] at l3
      exact l3.symm)) tendsto_const_nhds
    linarith
  -- the last hit
  have f2 : B G₂ - π = -(2 * π) ∨ B G₂ + π = -(2 * π) := by
    have k0 : ∀ᶠ x : ℝ in 𝓝[>] x₂, x ∈ Ioc x₂ xq := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (hKI _ hx₂).2)] with x k1 k2 using ⟨k1, k2.le⟩
    by_cases hf : ∃ᶠ x : ℝ in 𝓝[>] x₂, 0 < (W (x + y * I)).im
    · right
      set l := 𝓝[>] x₂ ⊓ 𝓟 {x : ℝ | 0 < (W (x + y * I)).im}
      have : l.NeBot := frequently_mem_iff_neBot.1 hf
      obtain ⟨t1, t2, t3⟩ := near x₂ G₂ hG₂ hγ₂ l (inf_le_left.trans nhdsWithin_le_nhds)
      have k1 : ∀ᶠ x : ℝ in l, 0 < (W (x + y * I)).im := mem_inf_of_right (mem_principal_self _)
      have t4 : Tendsto (fun x : ℝ => W (x + y * I)) l (𝓝[{L | 0 < L.im}] (G₂ : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨t1, k1⟩
      have t5 := t2.add (((arg_lim_zero hG₂.2).comp t1).sub ((arg_lim_pos hG₂.1).comp t4))
      have t6 := tendsto_nhds_unique (t5.congr' (f₂ := fun _ => -(2 * π)) (by
        filter_upwards [k0.filter_mono inf_le_left, k1, t3] with x k2 k3 k4
        obtain ⟨l, l1, l2, l3⟩ := value x _ k4.1 k4.2 k3.ne'
        rw [hEq l l1 x k2 l2] at l3
        exact l3.symm)) tendsto_const_nhds
      linarith
    · left
      obtain ⟨t1, t2, t3⟩ := near x₂ G₂ hG₂ hγ₂ (𝓝[>] x₂) nhdsWithin_le_nhds
      have k1 : ∀ᶠ x : ℝ in 𝓝[>] x₂, (W (x + y * I)).im < 0 := by
        filter_upwards [k0, t3, not_frequently.1 hf] with x k2 k3 k4
        refine lt_of_le_of_ne (not_lt.1 k4) fun k5 => ?_
        have k6 : W (x + y * I) = ((W (x + y * I)).re : ℂ) := Complex.ext rfl (by simpa using k5)
        refine b2 x k2.1 _ k3.2.1 ?_
        show V _ = _
        rw [← k6, k3.1]
      have t4 : Tendsto (fun x : ℝ => W (x + y * I)) (𝓝[>] x₂) (𝓝[{L | L.im < 0}] (G₂ : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨t1, k1⟩
      have t5 := t2.add (((arg_lim_zero hG₂.2).comp t1).sub ((arg_lim_neg hG₂.1).comp t4))
      have t6 := tendsto_nhds_unique (t5.congr' (f₂ := fun _ => -(2 * π)) (by
        filter_upwards [k0, k1, t3] with x k2 k3 k4
        obtain ⟨l, l1, l2, l3⟩ := value x _ k4.1 k4.2 k3.ne
        rw [hEq l l1 x k2 l2] at l3
        exact l3.symm)) tendsto_const_nhds
      linarith
  rw [hE] at f1
  rcases f2 with f2 | f2 <;> linarith

end GeneralMultibrot.ParamRays.Side
