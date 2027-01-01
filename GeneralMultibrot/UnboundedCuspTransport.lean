/-
Private GeneralMultibrot research development.
General-degree port of source Cusps.lean sections G--J (Kurik,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0).
Actual d-th power covering replaces the quadratic map at every
degree-sensitive step. Cusp cost and holomorphic transport
proofs are the source arguments, not extra hypotheses.
-/
module
public import GeneralMultibrot.UnboundedCuspTheory
public import GeneralMultibrot.UnboundedCuspOrbitGeometry

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering

class CuspDegree where
  d : ℕ
  hd : 2≤d

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
abbrev P (c : ℂ) : ℂ→ℂ := criticalIter Deg.d c

section PartG

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 8. Inverses of maps close to rotations -/

/-- A right inverse with values in `U` of an injective holomorphic function is holomorphic. -/
lemma differentiableOn_of_rightInverse {f T : ℂ → ℂ} {U W : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hW : IsOpen W) (hT : MapsTo T W U) (hfT : ∀ x ∈ W, f (T x) = x) : DifferentiableOn ℂ T W := by
  intro x hx
  have h1 := hT hx
  have h2 := ProperExterior.deriv_ne_zero_of_injOn hU hf hinj h1
  have hs := (hf.analyticAt (hU.mem_nhds h1)).hasStrictDerivAt
  have hl := (hs.hasStrictFDerivAt_equiv h2).eventually_left_inverse.self_of_nhds
  have hr := (hs.hasStrictFDerivAt_equiv h2).eventually_right_inverse
  have hd := (hs.to_localInverse h2).hasDerivAt
  change hs.localInverse f _ _ h2 (f (T x)) = T x at hl
  change ∀ᶠ y in 𝓝 (f (T x)), f (hs.localInverse f _ _ h2 y) = y at hr
  rw [hfT x hx] at hl hr hd
  refine (hd.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h3 : ∀ᶠ y in 𝓝 x, hs.localInverse f _ _ h2 y ∈ U :=
    hd.continuousAt.eventually (by rw [hl]; exact hU.mem_nhds h1)
  filter_upwards [hr, h3, hW.mem_nhds hx] with y hy hyU hyW
  exact hinj (hT hyW) hyU (by rw [hy, hfT y hyW])

lemma lipschitz_of_deriv {g : ℂ → ℂ} {ρ G : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hG : ∀ t ∈ ball (0 : ℂ) ρ, ‖deriv g t‖ ≤ G) {t s : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) (hs : s ∈ ball (0 : ℂ) ρ) :
    ‖g t - g s‖ ≤ G * ‖t - s‖ :=
  (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => hg.differentiableAt (isOpen_ball.mem_nhds hx)) hG hs ht

/-- `t ↦ t exp (-g t)` is injective where `g` is nearly constant. -/
lemma inj_mul_exp {g : ℂ → ℂ} {ρ G κ η : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖g t - κ‖ ≤ η ∧ ‖deriv g t‖ ≤ G) (hη : η ≤ 1 / 8) (hG : ρ * G ≤ 1 / 8) :
    InjOn (fun t => t * Complex.exp (-g t)) (ball 0 ρ) := by
  intro t ht s hs h
  simp only at h
  have h1 : t = s * Complex.exp (g t - g s) := by
    rw [sub_eq_add_neg, Complex.exp_add, mul_left_comm, ← h, mul_left_comm, ← Complex.exp_add]; simp
  have h2 := lipschitz_of_deriv hg (fun t ht => (hb t ht).2) ht hs
  have h3 : ‖g t - g s‖ ≤ 1 := by
    have := norm_sub_le (g t - κ) (g s - κ)
    rw [sub_sub_sub_cancel_right] at this
    linarith [(hb t ht).1, (hb s hs).1]
  have h4 : ‖t - s‖ ≤ ‖s‖ * (2 * (G * ‖t - s‖)) := by
    have h5 : t - s = s * (Complex.exp (g t - g s) - 1) := by rw [mul_sub, ← h1, mul_one]
    calc ‖t - s‖ = ‖s‖ * ‖Complex.exp (g t - g s) - 1‖ := by rw [← norm_mul, ← h5]
      _ ≤ _ := by gcongr; exact (Complex.norm_exp_sub_one_le h3).trans (by gcongr)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hb t ht).2
  have h6 := mem_ball_zero_iff.1 hs
  have h7 : ‖s‖ * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_right h6.le hG0).trans hG
  have h8 : ‖t - s‖ ≤ 1 / 4 * ‖t - s‖ := by nlinarith [norm_nonneg (t - s)]
  have h9 : ‖t - s‖ = 0 := by linarith [norm_nonneg (t - s)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h9)

/-- The inverse of `t ↦ t exp (-g t)` (in place of Rouché's theorem). -/
lemma exists_inv_mul_exp {g : ℂ → ℂ} {ρ G κ η : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖g t - κ‖ ≤ η ∧ ‖deriv g t‖ ≤ G) (hη : η ≤ 1 / 8) (hG : ρ * G ≤ 1 / 8) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (ρ * Real.exp (-(κ + η)))) ∧
      MapsTo T (ball 0 (ρ * Real.exp (-(κ + η)))) (ball 0 ρ) ∧
      ∀ x ∈ ball (0 : ℂ) (ρ * Real.exp (-(κ + η))), T x * Complex.exp (-g (T x)) = x := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hb 0 (mem_ball_self hρ)).2
  have hex : ∀ x ∈ ball (0 : ℂ) (ρ * Real.exp (-(κ + η))), ∃ t ∈ ball (0 : ℂ) ρ, t * Complex.exp (-g t) = x := by
    intro x hx
    set r := ‖x‖ * Real.exp (κ + η) with hr
    have hrρ : r < ρ := by
      have := mem_ball_zero_iff.1 hx
      calc r < ρ * Real.exp (-(κ + η)) * Real.exp (κ + η) := by rw [hr]; gcongr
        _ = ρ := by rw [mul_assoc, ← Real.exp_add]; simp
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
    set F : ℂ → ℂ := fun t => x * Complex.exp (g t) with hF
    have hFn : ∀ t ∈ ball (0 : ℂ) ρ, ‖F t‖ ≤ r := fun t ht => by
      rw [hF, norm_mul, Complex.norm_exp, hr]
      gcongr
      have := (Complex.re_le_norm (g t - κ)).trans (hb t ht).1
      simp at this; linarith
    have hm : MapsTo F (closedBall 0 r) (closedBall 0 r) := fun t ht => by
      simpa using hFn t (hsub ht)
    have hc : ContractingWith (1 / 2) (hm.restrict F (closedBall 0 r) (closedBall 0 r)) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun t s => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [MapsTo.val_restrict_apply]
      have ht := hsub t.2; have hs := hsub s.2
      have h2 := lipschitz_of_deriv hg (fun t ht => (hb t ht).2) ht hs
      have h3 : ‖g t - g s‖ ≤ 1 := by
        have := norm_sub_le (g t - κ) (g s - κ)
        rw [sub_sub_sub_cancel_right] at this
        linarith [(hb t ht).1, (hb s hs).1]
      have h5 : F t - F s = F s * (Complex.exp (g t - g s) - 1) := by
        simp only [hF]; rw [Complex.exp_sub]; field_simp
      rw [h5, norm_mul]
      calc _ ≤ ρ * (2 * (G * ‖(t : ℂ) - s‖)) := by
            gcongr
            · exact (hFn s hs).trans hrρ.le
            · exact (Complex.norm_exp_sub_one_le h3).trans (by gcongr)
        _ = 2 * (ρ * G) * ‖(t : ℂ) - s‖ := by ring
        _ ≤ 1 / 2 * ‖(t : ℂ) - s‖ := by gcongr; linarith
        _ = _ := by simp
    obtain ⟨t, ht, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
      (mem_closedBall_self (by positivity : 0 ≤ r)) (edist_ne_top _ _)
    refine ⟨t, hsub ht, ?_⟩
    have : x * Complex.exp (g t) = t := hfix
    calc _ = x * Complex.exp (g t) * Complex.exp (-g t) := by rw [this]
      _ = x := by rw [mul_assoc, ← Complex.exp_add]; simp
  choose! T hT1 hT2 using hex
  refine ⟨T, ?_, hT1, hT2⟩
  exact differentiableOn_of_rightInverse (f := fun t => t * Complex.exp (-g t)) isOpen_ball
    (differentiableOn_id.mul hg.neg.cexp) (inj_mul_exp hg hb hη hG) isOpen_ball hT1 hT2

/-! ## 9. The covering step `P ∘ π = π ∘ rotation`, for `P z = z ^ 2 + c` -/

/-- Actual degree-d preimage of a puncture set. -/
def pre (c : ℂ) (F : Set ℂ) : Set ℂ := (fun z => z ^ Deg.d + c) ⁻¹' F

lemma pre_finite (c : ℂ) {F : Set ℂ} (hF : F.Finite) : (pre c F).Finite := by
  have h : pre c F = ⋃ w ∈ F, {z | criticalIter Deg.d c z = w} := by
    ext z
    simp [pre,criticalIter]
  rw [h]
  refine hF.biUnion fun w _ => ?_
  by_cases hw : w=c
  · subst w
    have he : {z : ℂ|criticalIter Deg.d c z=c}={0} := by
      ext z
      simp [criticalIter,pow_eq_zero_iff (by have := Deg.hd;omega : Deg.d≠0)]
    rw [he]
    exact finite_singleton _
  · have hf : Finite {z : ℂ // criticalIter Deg.d c z=w} :=
      Nat.finite_of_card_ne_zero (by rw [criticalIter_fiber_natCard Deg.d (by have := Deg.hd;omega) c w hw];have := Deg.hd;omega)
    letI := hf
    exact Set.toFinite _

lemma cov_power (c : ℂ) {F : Set ℂ} (hc : c ∈ F) :
    Cov (fun z => z ^ Deg.d + c) univ Fᶜ := by
  refine ⟨isOpen_univ, by fun_prop, ?_⟩
  have h1 := criticalIter_isCoveringMapOn Deg.d (by have := Deg.hd;omega) c
  have h3 : IsCoveringMapOn (fun z => z ^ Deg.d + c) Fᶜ := h1.mono (fun x hx=>by
    intro he
    apply hx
    rwa [mem_singleton_iff.1 he])
  exact h3.comp_homeomorph (Homeomorph.Set.univ ℂ)

/-- (2.5): in the cusp charts `P` is a rotation. -/
theorem covering_step {c a : ℂ} {F : Set ℂ} (hc : c ∈ F) (ha : a ≠ 0) (haF : a ^ Deg.d + c ∈ F)
    (h : CuspChart (pre c F) a p) (h' : CuspChart F (a ^ Deg.d + c) q) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (∀ t ∈ ball (0 : ℂ) 1, p t ^ Deg.d + c = q (ζ * t)) ∧
      ‖factor Deg.d a‖ * rad (pre c F) a = rad F (a ^ Deg.d + c) := by
  have hP : ∀ z : ℂ, HasDerivAt (fun z => z ^ Deg.d + c) (factor Deg.d z) z := fun z => by
    simpa [factor] using (hasDerivAt_pow Deg.d z).add_const c
  have ha2 : factor Deg.d a ≠ 0 := factor_ne_zero Deg.hd ha
  -- lift of `q` through `P`, then through `p`
  obtain ⟨k, hk1, -, hk3, hk4⟩ := (cov_power c hc).lift_puncture (a := a) (f := q) (z₀ := 0) (by fun_prop)
    (by rw [(hP a).deriv]; exact ha2) (fun h => h haF) (by simp) one_pos h'.diff h'.zero h'.maps
  obtain ⟨G, hG1, hG2, -, hG4, hG5, -, hG7, -⟩ := h.compare (f := k) haF hk1 hk4 fun z hz hne hm =>
    h'.maps z hz hne (by rw [← hk3 z hz]; exact hm)
  obtain ⟨F₁, hF1, hF2, -, hF4, hF5, -, hF7, hF8⟩ := h'.compare haF (f := fun z => p z ^ Deg.d + c)
    ((h.diff.pow Deg.d).add_const c) (by simp only [h.zero]) fun z hz hne hm => h.maps z hz hne hm
  have hd1 : deriv q 0 = deriv q 0 * (deriv F₁ 0 * deriv G 0) := by
    have h1 : HasDerivAt F₁ (deriv F₁ 0) (G 0) := by
      rw [hG5]; exact (hF1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h2 := h1.comp 0 (hG1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h3 : HasDerivAt q (deriv q 0) ((F₁ ∘ G) 0) := by
      rw [Function.comp_apply, hG5, hF5]; exact h'.hasDerivAt
    have h4 := h3.comp 0 h2
    have h5 : q ∘ F₁ ∘ G =ᶠ[𝓝 0] q := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      simp only [Function.comp_apply]
      rw [hF4 _ (hG2 hz), hG4 z hz, hk3 z hz]
    exact (h4.congr_of_eventuallyEq h5.symm).deriv
  have hd2 : deriv F₁ 0 * deriv G 0 = 1 := mul_left_cancel₀ h'.deriv_ne (by rw [mul_one]; exact hd1.symm)
  have hF1n : ‖deriv F₁ 0‖ = 1 := by
    have h1 := congrArg norm hd2
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (deriv F₁ 0), norm_nonneg (deriv G 0)]
  obtain ⟨ζ, hζ1, hζ2⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) hF1
    (by rw [hF5]; exact hF2.mono_right ball_subset_closedBall) ⟨0, h00, by rw [dslope_same, hF1n]; simp⟩
  refine ⟨ζ, by simpa using hζ1, fun t ht => ?_, ?_⟩
  · have := hζ2 ht
    simp only [hF5, sub_zero, smul_eq_mul, zero_add] at this
    rw [← hF4 t ht, this, mul_comm]
  · have h1 : HasDerivAt (fun z => p z ^ Deg.d + c) (factor Deg.d a * deriv p 0) 0 := by
      have := (hP (p 0)).comp 0 h.hasDerivAt
      rw [h.zero] at this; exact this
    rw [h1.deriv] at hF8
    have h2 := congrArg norm hF8
    rw [norm_mul (factor Deg.d a), norm_mul (deriv q 0), hF1n, mul_one] at h2
    rw [h.rad_eq haF, h'.rad_eq haF]; exact h2

/-! ## 10. Cycles; Lemma 2.4 -/

/-- `b` runs through a cycle of `P z = z ^ Deg.d + c` of exact period `n` (`p` in the paper), indexed by `ℕ`, periodically. -/
structure Cycle (c : ℂ) (n : ℕ) (b : ℕ → ℂ) : Prop where
  pos : 0 < n
  step : ∀ i, b (i + 1) = b i ^ Deg.d + c
  per : ∀ i, b (i + n) = b i
  inj : InjOn b (Iio n)

/-- The multiplier `∏ P' (b_i)`. -/
def mult (n : ℕ) (b : ℕ → ℂ) : ℂ := ∏ i ∈ Finset.range n, factor Deg.d (b i)

/-- The points of the cycle. -/
noncomputable def orb (n : ℕ) (b : ℕ → ℂ) : Finset ℂ := (Finset.range n).image b

/-- `E ⊇ B` and `V` as in Lemma 2.4(a): finite, `V ∩ E = ∅`, `P(E) ∪ {c} ⊆ E ∪ V`. -/
structure Added (c : ℂ) (b : ℕ → ℂ) (E V : Set ℂ) : Prop where
  fin : E.Finite
  nontriv : E.Nontrivial
  finV : V.Finite
  disj : Disjoint E V
  cycle : ∀ i, b i ∈ E
  image : ∀ z ∈ E, z ^ Deg.d + c ∈ E ∪ V
  crit : c ∈ E ∪ V

variable {c : ℂ} {n : ℕ} {b : ℕ → ℂ} {V : Set ℂ}

lemma Added.subset_pre (h : Added c b E V) : E ⊆ pre c (E ∪ V) := fun z hz => h.image z hz

lemma Added.fin' (h : Added c b E V) : (E ∪ V).Finite := h.fin.union h.finV

lemma Added.nontriv' (h : Added c b E V) : (E ∪ V).Nontrivial := h.nontriv.mono subset_union_left

/-- The sum over a period does not depend on the starting point. -/
lemma sum_period {M : Type*} [AddCommGroup M] {f : ℕ → M} (hf : ∀ i, f (i + n) = f i) (i : ℕ) :
    ∑ m ∈ Finset.range n, f (i + m) = ∑ m ∈ Finset.range n, f m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun m => f (i + m)) n
    have h2 := Finset.sum_range_succ' (fun m => f (i + m)) n
    rw [h1, hf i, add_zero] at h2
    have h3 := add_right_cancel h2
    rw [h3]
    exact Finset.sum_congr rfl fun m _ => by congr 1; ring

lemma sum_window {f : ℕ → ℝ} (hf : ∀ i, f (i + n) = f i) (h0 : ∀ i, 0 ≤ f i) (i : ℕ) {l : ℕ} (hl : l ≤ n) :
    ∑ m ∈ Finset.range l, f (i + m) ≤ ∑ m ∈ Finset.range n, f m := by
  rw [← sum_period hf i]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun _ _ _ => h0 _

/-- **Lemma 2.4(a)**, with (2.3). (`d = 2`.) -/
theorem lemma_2_4_a (hU : Uniformization) (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (h : Added c b E V) :
    (∀ i, 0 ≤ cost E (pre c (E ∪ V)) (b i)) ∧
    (∀ i, ‖factor Deg.d (b i)‖ * rad (pre c (E ∪ V)) (b i) = rad (E ∪ V) (b (i + 1))) ∧
    (∀ i, Real.log (‖factor Deg.d (b i)‖ * rad E (b i) / rad E (b (i + 1))) =
      cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1))) ∧
    ∑ i ∈ Finset.range n, cost E (pre c (E ∪ V)) (b i) =
      Real.log ‖mult n b‖ + ∑ i ∈ Finset.range n, cost E (E ∪ V) (b i) := by
  have hpf := pre_finite c h.fin'
  have hE1 : ∀ i, b (i + 1) ∈ E ∪ V := fun i => Or.inl (h.cycle _)
  have hrad : ∀ i, 0 < rad E (b i) := fun i => by
    obtain ⟨p, hp⟩ := hU.chart E h.fin h.nontriv _ (h.cycle i); exact hp.rad_pos (h.cycle i)
  have hrad1 : ∀ i, 0 < rad (E ∪ V) (b i) := fun i => by
    obtain ⟨p, hp⟩ := hU.chart _ h.fin' h.nontriv' _ (Or.inl (h.cycle i)); exact hp.rad_pos (Or.inl (h.cycle i))
  have h2 : ∀ i, ‖factor Deg.d (b i)‖ * rad (pre c (E ∪ V)) (b i) = rad (E ∪ V) (b (i + 1)) := fun i => by
    have hm : b i ^ Deg.d + c ∈ E ∪ V := by rw [← hC.step]; exact hE1 i
    obtain ⟨p, hp⟩ := hU.chart _ hpf (h.nontriv.mono h.subset_pre) _ (h.subset_pre (h.cycle i))
    obtain ⟨q, hq⟩ := hU.chart _ h.fin' h.nontriv' _ hm
    obtain ⟨-, -, -, h3⟩ := covering_step h.crit (hb i) hm hp hq
    rw [h3, hC.step]
  have hn : ∀ i, 0 < ‖factor Deg.d (b i)‖ := fun i => norm_pos_iff.2 (factor_ne_zero Deg.hd (hb i))
  have hrad2 : ∀ i, 0 < rad (pre c (E ∪ V)) (b i) := fun i => by
    have := h2 i; have h3 := hrad1 (i + 1); rw [← this] at h3
    exact pos_of_mul_pos_right h3 (hn i).le
  have h3 : ∀ i, Real.log (‖factor Deg.d (b i)‖ * rad E (b i) / rad E (b (i + 1))) =
      cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1)) := fun i => by
    have a1 := hrad i; have a2 := hrad (i + 1); have a3 := hrad1 (i + 1); have a4 := hrad2 i; have a5 := hn i
    rw [cost, cost, ← Real.log_div (by positivity) (by positivity), ← h2 i]
    congr 1; field_simp
  refine ⟨fun i => cost_nonneg hU h.fin h.nontriv hpf h.subset_pre (h.cycle i), h2, h3, ?_⟩
  have h4 : ∑ i ∈ Finset.range n, Real.log (‖factor Deg.d (b i)‖ * rad E (b i) / rad E (b (i + 1))) = Real.log ‖mult n b‖ := by
    have : ∀ i, Real.log (‖factor Deg.d (b i)‖ * rad E (b i) / rad E (b (i + 1))) =
        Real.log ‖factor Deg.d (b i)‖ + (Real.log (rad E (b i)) - Real.log (rad E (b (i + 1)))) := fun i => by
      rw [Real.log_div (mul_pos (hn i) (hrad i)).ne' (hrad _).ne', Real.log_mul (hn i).ne' (hrad i).ne']; ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub', mult, norm_prod, Real.log_prod fun i _ => (hn i).ne']
    have := hC.per 0
    rw [zero_add] at this
    rw [this, sub_self, add_zero]
  have h5 := sum_period (n := n) (f := fun i => cost E (E ∪ V) (b i)) (fun i => by rw [hC.per]) 1
  simp only [h3, Finset.sum_sub_distrib] at h4
  have h6 : ∑ i ∈ Finset.range n, cost E (E ∪ V) (b (i + 1)) = ∑ i ∈ Finset.range n, cost E (E ∪ V) (b (1 + i)) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [h6, h5] at h4
  linarith

lemma mem_orb {i : ℕ} (hC : Cycle c n b) : b i ∈ orb n b := by
  have h : ∀ k, b (i % n + n * k) = b (i % n) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hC.per, ih]
  refine Finset.mem_image.2 ⟨i % n, Finset.mem_range.2 (Nat.mod_lt _ hC.pos), ?_⟩
  rw [← h (i / n), Nat.mod_add_div]

lemma orb_nontrivial (hC : Cycle c n b) (hn : 2 ≤ n) : (orb n b : Set ℂ).Nontrivial :=
  ⟨b 0, mem_orb hC, b 1, mem_orb hC, fun h => zero_ne_one (hC.inj (by simp; omega) (by simp; omega) h)⟩

/-- `b 0` has the smallest modulus `r > 0`, and `r'` is the second smallest one, counted with multiplicity. -/
structure Moduli (n : ℕ) (b : ℕ → ℂ) (r' : ℝ) : Prop where
  pos : b 0 ≠ 0
  low : ∀ i, ‖b 0‖ ≤ ‖b i‖
  mem : ∃ j, 0 < j ∧ j < n ∧ ‖b j‖ = r'
  second : ∀ j, 0 < j → j < n → r' ≤ ‖b j‖

lemma Moduli.ne {r' : ℝ} (h : Moduli n b r') (i : ℕ) : b i ≠ 0 :=
  norm_pos_iff.1 ((norm_pos_iff.2 h.pos).trans_le (h.low i))


end PartG
section PartH

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E V : Set ℂ} {c : ℂ} {n : ℕ} {b : ℕ → ℂ}

/-! ## 11. One step, and the composition of `l` steps, with constants independent of the period -/

/-- The constant of (2.1) on `|t| < ρ`. -/
noncomputable def A₁ (ρ : ℝ) : ℝ := 2 * ρ / (1 - ρ) ^ 2

lemma A₁_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ A₁ ρ := by unfold A₁; positivity

/-- (2.1) in the form used: `|g - κ| ≤ A κ` and `ρ |g'| ≤ A κ` on `|t| < ρ`. -/
lemma bounds_A₁ {g : ℂ → ℂ} {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (h : ∀ t : ℂ, ‖t‖ < 1 → ‖g t - κ‖ ≤ 2 * κ * ‖t‖ / (1 - ‖t‖) ∧ ‖deriv g t‖ ≤ 2 * κ / (1 - ‖t‖) ^ 2) :
    ∀ t ∈ ball (0 : ℂ) ρ, ‖g t - κ‖ ≤ A₁ ρ * κ ∧ ‖deriv g t‖ ≤ A₁ ρ * κ / ρ := by
  intro t ht
  have ht' := mem_ball_zero_iff.1 ht
  obtain ⟨h1, h2⟩ := h t (ht'.trans hρ1)
  have h3 : 0 < 1 - ρ := by linarith
  have h4 : 0 < 1 - ‖t‖ := by linarith
  constructor
  · refine h1.trans ?_
    calc 2 * κ * ‖t‖ / (1 - ‖t‖) ≤ 2 * κ * ρ / (1 - ρ) ^ 2 := by
          refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
          nlinarith
      _ = _ := by rw [A₁]; ring
  · refine h2.trans ?_
    calc 2 * κ / (1 - ‖t‖) ^ 2 ≤ 2 * κ / (1 - ρ) ^ 2 := by gcongr
      _ = _ := by rw [A₁]; field_simp

/-- One step `S = ι ∘ ζ ∘ (ι^*)⁻¹` in the cusp charts of `E`: `P ∘ p₁ = p₂ ∘ S`, `S x = ζ x exp (𝓔 x)`. -/
theorem step (hU : Uniformization) (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (h : Added c b E V) (i : ℕ) {p₁ p₂ : ℂ → ℂ}
    (h₁ : CuspChart E (b i) p₁) (h₂ : CuspChart E (b (i + 1)) p₂) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hA : A₁ ρ * (cost E (pre c (E ∪ V)) (b i) + cost E (E ∪ V) (b (i + 1))) ≤ 1 / 8) :
    ∃ (ζ : ℂ) (Er : ℂ → ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Er (ball 0 (ρ * Real.exp (-((1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b i))))) ∧
      InjOn (fun x => ζ * x * Complex.exp (Er x))
        (ball 0 (ρ * Real.exp (-((1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b i))))) ∧
      Er 0 = ((cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1)) : ℝ) : ℂ) ∧
      ∀ x ∈ ball (0 : ℂ) (ρ * Real.exp (-((1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b i)))),
        ‖ζ * x * Complex.exp (Er x)‖ < 1 ∧
        ‖Er x - ((cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1)) : ℝ) : ℂ)‖ ≤
          A₁ ρ * (cost E (pre c (E ∪ V)) (b i) + cost E (E ∪ V) (b (i + 1))) ∧
        p₁ x ^ Deg.d + c = p₂ (ζ * x * Complex.exp (Er x)) := by
  have hE1 : b i ^ Deg.d + c ∈ E ∪ V := by rw [← hC.step]; exact Or.inl (h.cycle _)
  have hpf := pre_finite c h.fin'
  have hpn := h.nontriv.mono h.subset_pre
  obtain ⟨ps, hps⟩ := hU.chart _ hpf hpn _ (h.subset_pre (h.cycle i))
  obtain ⟨q, hq⟩ := hU.chart _ h.fin' h.nontriv' _ hE1
  obtain ⟨ζ₂, hζ₂, hrot, -⟩ := covering_step h.crit (hb i) hE1 hps hq
  rw [← hC.step] at hq
  obtain ⟨ζs, gs, hζs, hgsd, hgsp, hgs0, hps', hgsb⟩ := lemma_2_2_a h₁ hps h.subset_pre (h.cycle i)
  obtain ⟨ζ₁, g, hζ₁, hgd, hgp, hg0, hq', hgb⟩ := lemma_2_2_a h₂ hq subset_union_left (h.cycle _)
  have hκs : 0 ≤ cost E (pre c (E ∪ V)) (b i) := cost_nonneg hU h.fin h.nontriv hpf h.subset_pre (h.cycle i)
  have hκ : 0 ≤ cost E (E ∪ V) (b (i + 1)) := cost_nonneg hU h.fin h.nontriv h.fin' subset_union_left (h.cycle _)
  set κs := cost E (pre c (E ∪ V)) (b i)
  set κ := cost E (E ∪ V) (b (i + 1))
  have hA0 := A₁_nonneg hρ
  have b1 := bounds_A₁ hκs hρ hρ1 hgsb
  have b2 := bounds_A₁ hκ hρ hρ1 hgb
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  have hx1 : A₁ ρ * κs ≤ 1 / 8 := by nlinarith [mul_nonneg hA0 hκ]
  have hx2 : A₁ ρ * κ ≤ 1 / 8 := by nlinarith [mul_nonneg hA0 hκs]
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_inv_mul_exp hρ (hgsd.mono hsub) b1 hx1 (by rw [mul_div_cancel₀ _ hρ.ne']; exact hx1)
  rw [show κs + A₁ ρ * κs = (1 + A₁ ρ) * κs by ring] at hT1 hT2 hT3
  set R := ρ * Real.exp (-((1 + A₁ ρ) * κs))
  have hR : 0 < R := by positivity
  have hζs0 : ζs ≠ 0 := norm_pos_iff.1 (by rw [hζs]; norm_num)
  have hζ₁0 : ζ₁ ≠ 0 := norm_pos_iff.1 (by rw [hζ₁]; norm_num)
  have hζ₂0 : ζ₂ ≠ 0 := norm_pos_iff.1 (by rw [hζ₂]; norm_num)
  have hrot1 : MapsTo (fun x => ζs⁻¹ * x) (ball 0 R) (ball 0 R) := fun x hx => by
    simpa [hζs] using hx
  have hrot2 : MapsTo (fun x => ζ₂ * x) (ball 0 ρ) (ball 0 ρ) := fun x hx => by
    simpa [hζ₂] using hx
  have hTρ : ∀ x ∈ ball (0 : ℂ) R, T (ζs⁻¹ * x) ∈ ball (0 : ℂ) ρ := fun x hx => hT2 (hrot1 hx)
  have hT0 : T 0 = 0 := by
    have := hT3 0 (mem_ball_self hR)
    exact (mul_eq_zero.1 this).resolve_right (Complex.exp_ne_zero _)
  set Er : ℂ → ℂ := fun x => gs (T (ζs⁻¹ * x)) - g (ζ₂ * T (ζs⁻¹ * x)) with hEr
  have hTd : DifferentiableOn ℂ (fun x => T (ζs⁻¹ * x)) (ball 0 R) := hT1.comp (by fun_prop) hrot1
  -- the value of the step
  have hS : ∀ x ∈ ball (0 : ℂ) R, ζ₁ * ζ₂ * ζs⁻¹ * x * Complex.exp (Er x) =
      ζ₁ * (ζ₂ * T (ζs⁻¹ * x)) * Complex.exp (-g (ζ₂ * T (ζs⁻¹ * x))) := fun x hx => by
    have h1 := hT3 _ (hrot1 hx)
    simp only at h1
    have h2 : T (ζs⁻¹ * x) = ζs⁻¹ * x * Complex.exp (gs (T (ζs⁻¹ * x))) := by
      nth_rewrite 2 [← h1]
      rw [mul_assoc, ← Complex.exp_add]; simp
    rw [hEr]; simp only
    rw [sub_eq_add_neg, Complex.exp_add]
    calc _ = ζ₁ * (ζ₂ * (ζs⁻¹ * x * Complex.exp (gs (T (ζs⁻¹ * x))))) * Complex.exp (-g (ζ₂ * T (ζs⁻¹ * x))) := by ring
      _ = _ := by rw [← h2]
  refine ⟨ζ₁ * ζ₂ * ζs⁻¹, Er, by simp [hζs, hζ₁, hζ₂], ?_, ?_, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact ((hgsd.mono hsub).comp hTd hTρ).sub ((hgd.mono hsub).comp (hTd.const_mul ζ₂) fun x hx => hrot2 (hTρ x hx))
  · intro x hx y hy hxy
    simp only at hxy
    rw [hS x hx, hS y hy, mul_assoc ζ₁, mul_assoc ζ₁] at hxy
    have h1 := inj_mul_exp (hgd.mono hsub) b2 hx2 (by rw [mul_div_cancel₀ _ hρ.ne']; exact hx2)
      (hrot2 (hTρ x hx)) (hrot2 (hTρ y hy)) (mul_left_cancel₀ hζ₁0 hxy)
    have h2 := mul_left_cancel₀ hζ₂0 h1
    have h3 := hT3 _ (hrot1 hx)
    have h4 := hT3 _ (hrot1 hy)
    simp only at h3 h4
    rw [h2, h4] at h3
    exact (mul_left_cancel₀ (inv_ne_zero hζs0) h3).symm
  · simp only [hEr, mul_zero, hT0, hgs0, hg0]; push_cast; ring
  · rw [hS x hx]
    have h1 := hrot2 (hTρ x hx)
    have h2 := hgp _ (hsub h1)
    have h3 := mem_ball_zero_iff.1 (hsub h1)
    simp only at h2 h3
    rw [norm_mul, norm_mul, hζ₁, one_mul, Complex.norm_exp]
    have h4 : Real.exp (-g (ζ₂ * T (ζs⁻¹ * x))).re ≤ 1 := Real.exp_le_one_iff.2 (by simpa using h2)
    nlinarith [norm_nonneg (ζ₂ * T (ζs⁻¹ * x))]
  · have h1 := (b1 _ (hTρ x hx)).1
    have h2 := (b2 _ (hrot2 (hTρ x hx))).1
    have h3 := norm_sub_le (gs (T (ζs⁻¹ * x)) - κs) (g (ζ₂ * T (ζs⁻¹ * x)) - κ)
    simp only at h2
    rw [show Er x - ((κs - κ : ℝ) : ℂ) = (gs (T (ζs⁻¹ * x)) - κs) - (g (ζ₂ * T (ζs⁻¹ * x)) - κ) by
      simp only [hEr]; push_cast; ring]
    linarith
  · have h1 := hsub (hTρ x hx)
    have h2 := hrot _ h1
    have h3 := hps' _ h1
    have h4 := hT3 _ (hrot1 hx)
    simp only at h4
    rw [mul_assoc, h4, mul_inv_cancel_left₀ hζs0] at h3
    rw [← h3] at h2
    rw [h2, hS x hx, hq' _ (hsub (hrot2 (hTρ x hx)))]

/-- The data of `l` steps from `b_i` in the cusp charts of `E`, on `|x| < h`:
`P^l ∘ π_{b_i} = π_{b_{i+l}} ∘ Φ`, `Φ x = ζ x exp (𝓔 x)`, with `𝓔` close to `D` within `A`. -/
structure Steps (c : ℂ) (p₁ p₂ : ℂ → ℂ) (l : ℕ) (h D A : ℝ) (ζ : ℂ) (Er : ℂ → ℂ) : Prop where
  norm : ‖ζ‖ = 1
  diff : DifferentiableOn ℂ Er (ball 0 h)
  inj : InjOn (fun x => ζ * x * Complex.exp (Er x)) (ball 0 h)
  zero : Er 0 = D
  lt : ∀ x ∈ ball (0 : ℂ) h, ‖ζ * x * Complex.exp (Er x)‖ < 1
  bound : ∀ x ∈ ball (0 : ℂ) h, ‖Er x - D‖ ≤ A
  semi : ∀ x ∈ ball (0 : ℂ) h, (fun z => z ^ Deg.d + c)^[l] (p₁ x) = p₂ (ζ * x * Complex.exp (Er x))

lemma Steps.norm_eq {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l h D A ζ Er)
    (x : ℂ) : ‖ζ * x * Complex.exp (Er x)‖ = ‖x‖ * Real.exp (Er x).re := by
  rw [norm_mul, norm_mul, H.norm, one_mul, Complex.norm_exp]

lemma Steps.re_bound {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l h D A ζ Er)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) h) : D - A ≤ (Er x).re ∧ (Er x).re ≤ D + A := by
  have := abs_le.1 ((Complex.abs_re_le_norm _).trans (H.bound x hx))
  simp at this; constructor <;> linarith

/-- **Composition of `l` steps** (the heart of Lemma 2.5, Proposition 2.6 and Proposition 3.4). The hypotheses only
involve partial sums of costs along the orbit; nothing depends on the period. -/
theorem chain (hU : Uniformization) (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (h : Added c b E V) {pr : ℂ → ℂ → ℂ}
    (hpr : ∀ i, CuspChart E (b i) (pr (b i))) (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {r : ℝ} (hr1 : r ≤ 1)
    (l : ℕ)
    (hA : ∀ m < l, A₁ ρ * (cost E (pre c (E ∪ V)) (b (i + m)) + cost E (E ∪ V) (b (i + m + 1))) ≤ 1 / 8)
    (hD : ∀ m < l, r * Real.exp (∑ j ∈ Finset.range m, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1)))
      + A₁ ρ * ∑ j ∈ Finset.range m, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)))
      + (1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b (i + m))) ≤ ρ) :
    ∃ ζ Er, Steps c (pr (b i)) (pr (b (i + l))) l r
      (∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1))))
      (A₁ ρ * ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)))) ζ Er := by
  induction l with
  | zero =>
    refine ⟨1, fun _ => 0, by simp, by fun_prop, fun x _ y _ hxy => by simpa using hxy, by simp, fun x hx => ?_,
      by simp, by simp⟩
    have := mem_ball_zero_iff.1 hx
    simp; linarith
  | succ l ih =>
    obtain ⟨ζ, Er, H⟩ := ih (fun m hm => hA m (by omega)) (fun m hm => hD m (by omega))
    obtain ⟨ζ', Er', h1, h2, h3, h4, h5⟩ := step hU hC hb h (i + l) (hpr (i + l)) (hpr (i + l + 1)) hρ hρ1 (hA l (by omega))
    set D := ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1)))
    set A := A₁ ρ * ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)))
    set κs := cost E (pre c (E ∪ V)) (b (i + l))
    set κ := cost E (E ∪ V) (b (i + l + 1))
    set R := ρ * Real.exp (-((1 + A₁ ρ) * κs))
    set Φ : ℂ → ℂ := fun x => ζ * x * Complex.exp (Er x) with hΦ
    have hm : MapsTo Φ (ball 0 r) (ball 0 R) := fun x hx => by
      have h6 := H.re_bound hx
      have h7 := hD l (by omega)
      rw [mem_ball_zero_iff, hΦ, H.norm_eq]
      have h8 := mem_ball_zero_iff.1 hx
      calc ‖x‖ * Real.exp (Er x).re ≤ ‖x‖ * Real.exp (D + A) := by gcongr; exact h6.2
        _ < r * Real.exp (D + A) := by gcongr
        _ = r * Real.exp (D + A + (1 + A₁ ρ) * κs) * Real.exp (-((1 + A₁ ρ) * κs)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ R := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    have hcomp : ∀ x, ζ' * ζ * x * Complex.exp (Er x + Er' (Φ x)) = ζ' * Φ x * Complex.exp (Er' (Φ x)) := fun x => by
      rw [Complex.exp_add, hΦ]; ring
    have hΦd : DifferentiableOn ℂ Φ (ball 0 r) := ((differentiableOn_id.const_mul ζ)).mul H.diff.cexp
    refine ⟨ζ' * ζ, fun x => Er x + Er' (Φ x), by rw [norm_mul, h1, H.norm, one_mul], H.diff.add (h2.comp hΦd hm),
      fun x hx y hy hxy => ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [hcomp] at hxy
      exact H.inj hx hy (h3 (hm hx) (hm hy) hxy)
    · have : Φ 0 = 0 := by simp [hΦ]
      simp only [this, h4, H.zero]
      rw [Finset.sum_range_succ, ← Complex.ofReal_add]
    · simp only [hcomp]; exact (h5 _ (hm hx)).1
    · have h6 := H.bound x hx
      have h7 := (h5 _ (hm hx)).2.1
      have h8 := norm_add_le (Er x - D) (Er' (Φ x) - ((κs - κ : ℝ) : ℂ))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      rw [show Er x + Er' (Φ x) - ((D + (κs - κ) : ℝ) : ℂ) = Er x - D + (Er' (Φ x) - ((κs - κ : ℝ) : ℂ)) by
        push_cast; ring]
      linarith
    · simp only [hcomp]
      rw [Function.iterate_succ_apply', H.semi x hx]
      exact (h5 _ (hm hx)).2.2

/-- Partial sums of costs are bounded by the sums over a period. -/
lemma partial_sums (hU : Uniformization) (hC : Cycle c n b) (h : Added c b E V) {S : ℝ}
    (hS : ∑ i ∈ Finset.range n, (cost E (E ∪ V) (b i) + cost E (pre c (E ∪ V)) (b i)) ≤ S) (i : ℕ) :
    (∀ l ≤ n, ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1))) ≤ S) ∧
    (∀ l ≤ n, |∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1)))| ≤ S) ∧
    ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b j) ∧ 0 ≤ cost E (E ∪ V) (b j) := by
  have h0 : ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b j) ∧ 0 ≤ cost E (E ∪ V) (b j) := fun j =>
    ⟨cost_nonneg hU h.fin h.nontriv (pre_finite c h.fin') h.subset_pre (h.cycle j),
      cost_nonneg hU h.fin h.nontriv h.fin' subset_union_left (h.cycle j)⟩
  have h1 : ∀ l ≤ n, ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1))) ≤ S := by
    intro l hl
    have a1 := sum_window (n := n) (f := fun i => cost E (pre c (E ∪ V)) (b i)) (fun i => by rw [hC.per])
      (fun j => (h0 j).1) i hl
    have a2 := sum_window (n := n) (f := fun i => cost E (E ∪ V) (b i)) (fun i => by rw [hC.per])
      (fun j => (h0 j).2) (i + 1) hl
    rw [Finset.sum_add_distrib] at hS ⊢
    have a3 : ∑ j ∈ Finset.range l, cost E (E ∪ V) (b (i + j + 1)) = ∑ j ∈ Finset.range l, cost E (E ∪ V) (b (i + 1 + j)) :=
      Finset.sum_congr rfl fun j _ => by rw [add_right_comm]
    rw [a3]; linarith
  refine ⟨h1, fun l hl => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (h1 l hl)), h0⟩
  exact abs_sub_le_iff.2 ⟨by linarith [(h0 (i + j)).1, (h0 (i + j + 1)).2], by linarith [(h0 (i + j)).1, (h0 (i + j + 1)).2]⟩

end PartH

end GeneralMultibrot.UnboundedCuspTheory
