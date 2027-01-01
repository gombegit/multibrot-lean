/-
Degree-d adaptation of Kaarel Kurik's MLC/FiniteOrbit.lean,
MLC/Embed.lean and MLC/DiskModel.lean, Apache-2.0.
Source pin 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
The returning polynomial is the actual unicritical degree-d map; all
half-plane geometric separation arguments are degree-neutral.
-/
module
public import GeneralMultibrot.UnboundedFiniteOrbitArea
public import GeneralMultibrot.UnboundedCenterGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane
namespace GeneralMultibrot.UnboundedCenterInjectivityMetric
open GeneralMultibrot.UnboundedFiniteOrbitArea
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedVariables false
variable [D : DynamicsDegree]

lemma cay_im_eq (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : (cay a u).im = a.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  have h1 := one_sub_ne hu
  rw [cay, Complex.div_im, Complex.sq_norm, Complex.sq_norm, normSq_apply u, normSq_apply]
  have : (1 - u).re * (1 - u).re + (1 - u).im * (1 - u).im ≠ 0 := by
    rw [← normSq_apply]; exact (normSq_pos.2 h1).ne'
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg, mul_im, conj_re,
    conj_im, mul_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this ⊢
  field_simp
  ring

/-- Hyperbolic distance in the disk chart. -/
lemma sinh_dist_chart (a z w : ℍ) : Real.sinh (dist z w / 2) ≤ ‖ycay a z - ycay a w‖ /
    √((1 - ‖ycay a z‖ ^ 2) * (1 - ‖ycay a w‖ ^ 2)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ycay a z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ycay a w := ⟨_, rfl⟩
  have ht1 : ‖t‖ < 1 := ht ▸ norm_ycay_lt a z
  have hs1 : ‖s‖ < 1 := hs ▸ norm_ycay_lt a w
  have hz : (z : ℂ) = cay a t := by rw [ht, cay_ycay]
  have hw : (w : ℂ) = cay a s := by rw [hs, cay_ycay]
  have e1 := one_sub_ne ht1; have e2 := one_sub_ne hs1
  have n1 : 0 < ‖1 - t‖ := norm_pos_iff.2 e1
  have n2 : 0 < ‖1 - s‖ := norm_pos_iff.2 e2
  have a0 := a.im_pos
  have hzi : z.im = a.im * (1 - ‖t‖ ^ 2) / ‖1 - t‖ ^ 2 := by rw [← cay_im_eq a ht1, ← hz]; rfl
  have hwi : w.im = a.im * (1 - ‖s‖ ^ 2) / ‖1 - s‖ ^ 2 := by rw [← cay_im_eq a hs1, ← hw]; rfl
  have p1 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  have p2 : 0 < 1 - ‖s‖ ^ 2 := by nlinarith [norm_nonneg s]
  have hd : dist (z : ℂ) w = 2 * a.im * ‖t - s‖ / (‖1 - t‖ * ‖1 - s‖) := by
    have : (z : ℂ) - w = (2 * a.im : ℝ) * I * (t - s) / ((1 - t) * (1 - s)) := by
      rw [hz, hw, cay, cay, div_sub_div _ _ e1 e2]
      congr 1
      have : conj (a : ℂ) = a - (2 * a.im : ℝ) * I := by apply Complex.ext <;> simp; ring
      rw [this]; ring
    rw [dist_eq_norm, this, norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hq : √(z.im * w.im) = a.im * √((1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2)) / (‖1 - t‖ * ‖1 - s‖) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by rw [hzi, hwi]; positivity) (by positivity), hzi, hwi]
    have h1 := Real.mul_self_sqrt (mul_pos p1 p2).le
    generalize √((1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2)) = q at h1 ⊢
    generalize 1 - ‖t‖ ^ 2 = P at h1 ⊢
    generalize 1 - ‖s‖ ^ 2 = Q at h1 ⊢
    field_simp
    linear_combination -h1
  rw [UpperHalfPlane.sinh_half_dist, ← ht, ← hs, hd, hq]
  have : 0 < √((1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2)) := Real.sqrt_pos.2 (mul_pos p1 p2)
  apply le_of_eq
  field_simp

/-- A holomorphic self-map of `ℍ` with a fixed point `x` and derivative `ε`-close to `1` there: displacement
near `x`, and rigidity. -/
lemma fixed_disp {F : ℍ → ℍ} (hF : Hol (up F)) {x : ℍ} (hx : F x = x) {ε : ℝ} (hε : ‖1 - dh (up F) x‖ ≤ ε) :
    (∀ u, dist u x ≤ 2 → dist u (F u) ≤ 20 * ε * dist u x) ∧ ((∃ y, y ≠ x ∧ F y = y) → ∀ u, F u = u) := by
  set D := dF F x
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun u hu =>
    (hd_dF hF x (by simpa using hu)).differentiableWithinAt
  have hD0 : D 0 = 0 := dF_zero F x
  have hDy : ∀ u, D (ycay x u) = ycay x (F u) := fun u => by
    simp only [D, dF, cay_ycay, UpperHalfPlane.ofComplex_apply, hx]
  have hD' : deriv D 0 = dh (up F) x := by
    have h2 : HasDerivAt D (2 * I * (F x).im / ((F x : ℂ) - conj (F x : ℂ)) ^ 2 *
        (dh (up F) x * (2 * I * x.im))) 0 := by
      have e1 := hF.hd x
      rw [← cay_zero x] at e1
      have e2 := e1.comp (0 : ℂ) (hd_cay x)
      have e3 := hd_ycay (F x) (F x)
      have e4 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay x) 0 = (F x : ℂ) := by simp [cay_zero]
      rw [← e4] at e3
      convert e3.comp (0 : ℂ) e2 using 1
      · funext u; simp only [D, Function.comp_apply, dF, ycay, up_apply, cay_zero, UpperHalfPlane.ofComplex_apply]
      · rw [e4]
    have e : (F x : ℂ) - conj (F x : ℂ) = 2 * I * (F x).im := by apply Complex.ext <;> simp; ring
    have hb' : ((x.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast x.im_pos.ne'
    rw [h2.deriv, e, hx]; field_simp
  set W : ℂ → ℂ := fun t => 1 - dslope D 0 t
  have hWd : DifferentiableOn ℂ W (ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hD)
  have hWre : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (W t).re := fun t ht => by
    have := norm_dslope_le_div_of_mapsTo_ball hD (by rw [hD0]; exact dF_maps F x) ht
    rw [div_one] at this
    simp only [W, sub_re, one_re]
    linarith [Complex.re_le_norm (dslope D 0 t)]
  have hW0 : W 0 = 1 - dh (up F) x := by simp only [W, dslope_same, hD']
  have hWt : ∀ t, t * W t = t - D t := fun t => by
    have := sub_smul_dslope D 0 t
    rw [sub_zero, hD0, sub_zero, smul_eq_mul] at this
    simp only [W, mul_sub, mul_one, this]
  set V : ℍ → ℂ := fun u => W (ycay x u)
  have hmem : ∀ u, ycay x u ∈ ball (0 : ℂ) 1 := fun u => by rw [mem_ball_zero_iff]; exact norm_ycay_lt x u
  have hV : Hol V := hol_of (g := fun w : ℂ => W ((w - x) / (w - conj (x : ℂ)))) (fun u => by
    have h1 : DifferentiableAt ℂ W ((fun w : ℂ => (w - x) / (w - conj (x : ℂ))) u) :=
      hWd.differentiableAt (isOpen_ball.mem_nhds (hmem u))
    exact DifferentiableAt.comp (g := W) (u : ℂ) h1 (hd_ycay x u).differentiableAt) fun u => rfl
  have hgr := growth_re hV fun u => hWre _ (hmem u)
  constructor
  · intro u hu
    set t := ycay x u
    have ht : ‖t‖ ≤ dist u x / 2 := by
      rw [norm_ycay, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
      -- `sinh y ≤ y cosh y`
      have hmono : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y := by
        intro y hy
        have hc : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
          rw [interior_Ici] at hy
          have h1 : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
              (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
            ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
          rw [h1.deriv]
          have := mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.2 (le_of_lt hy))
          linarith
        have := hc (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
        simp at this; linarith
      exact hmono _ (by positivity)
    have ht2 : ‖t‖ ≤ 0.77 := by
      rw [norm_ycay]
      have h1 : Real.tanh (dist u x / 2) ≤ Real.tanh 1 := by
        rcases eq_or_lt_of_le (show dist u x / 2 ≤ 1 by linarith) with h | h
        · rw [h]
        · exact (tanh_lt h).le
      refine h1.trans ?_
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      have e1 := Real.exp_one_lt_d9
      have e2 : 0.36 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith [show (2.7182818286 : ℝ) ≤ 0.36⁻¹ by norm_num]
      linarith
    have hDt : ‖D t‖ ≤ ‖t‖ := norm_le_norm_of_mapsTo_ball hD (dF_maps F x) hD0 (norm_ycay_lt x u)
    have h3 : ‖W t‖ ≤ 7.4 * ε := by
      have h4 := hgr u x
      have h5 : V x = 1 - dh (up F) x := by simp only [V, ycay_self, hW0]
      have h6 : Real.exp (dist u x) ≤ 7.4 := by
        calc Real.exp (dist u x) ≤ Real.exp 2 := Real.exp_le_exp.2 hu
          _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 2.7182818286 ^ 2 := by gcongr; exact Real.exp_one_lt_d9.le
          _ ≤ 7.4 := by norm_num
      rw [h5] at h4
      exact h4.trans (mul_le_mul h6 hε (norm_nonneg _) (by norm_num))
    have h7 : ‖t - ycay x (F u)‖ ≤ 7.4 * ε * ‖t‖ := by
      rw [← hDy, ← hWt, norm_mul, mul_comm]; gcongr
    have h8 := sinh_dist_chart x u (F u)
    rw [← hDy] at h8 h7
    have h9 : 0.4 ≤ √((1 - ‖t‖ ^ 2) * (1 - ‖D t‖ ^ 2)) := by
      apply Real.le_sqrt_of_sq_le
      have e1 : 0.4 ≤ 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
      have e2 : 0.4 ≤ 1 - ‖D t‖ ^ 2 := by nlinarith [norm_nonneg (D t)]
      nlinarith
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
    have h10 : dist u (F u) / 2 ≤ 7.4 * ε * ‖t‖ / 0.4 :=
      (Real.self_le_sinh_iff.2 (by positivity)).trans (h8.trans (div_le_div₀ (by positivity) h7 (by norm_num) h9))
    have h11 : 7.4 * ε * ‖t‖ / 0.4 ≤ 7.4 * ε * (dist u x / 2) / 0.4 := by gcongr
    have h12 := h10.trans h11
    have h13 : 0 ≤ ε * dist u x := mul_nonneg hε0 dist_nonneg
    have h14 : 7.4 * ε * (dist u x / 2) / 0.4 = 9.25 * (ε * dist u x) := by ring
    rw [h14] at h12
    rw [mul_assoc]; linarith
  · rintro ⟨y, hy, hyF⟩ u
    have h1 : V y = 0 := by
      have h2 := hWt (ycay x y)
      rw [hDy, hyF, sub_self] at h2
      refine (mul_eq_zero.1 h2).resolve_left fun h => hy ?_
      have h3 := norm_ycay x y
      rw [h, norm_zero] at h3
      by_contra hne
      have := tanh_lt (half_pos (dist_pos.2 hne))
      rw [Real.tanh_zero] at this; linarith
    have h2 := hgr u y
    rw [h1, norm_zero, mul_zero, norm_le_zero_iff] at h2
    have h3 := hWt (ycay x u)
    rw [show W (ycay x u) = 0 from h2, mul_zero, hDy] at h3
    have h4 := cay_ycay x (F u)
    rw [← sub_eq_zero.1 h3.symm, cay_ycay] at h4
    exact (UpperHalfPlane.ext h4).symm

/-- **Lemma A.6(c)** in a general domain: points over the cycle have distance more than `1/2`. -/
theorem sep_cycle {Y : Set ℂ} (hYo : IsOpen Y) {c z m : ℂ} {l : ℕ} (hc : c ∉ Y) (hY : ∀ z, f c z ∈ Y → z ∈ Y)
    (h : IsCycle c l z m) (hm : m ≠ 0) (hZ : ∀ w ∈ cyc c l z, w ∈ Y) {k : ℕ} (hk : 1 ≤ k)
    (hmk : ‖1 - (m ^ k)⁻¹‖ ≤ 1 / 1000) {p : ℍ → ℂ} (hp : Cov Y p) {x y : ℍ} (hx : p x ∈ cyc c l z)
    (hy : p y ∈ cyc c l z) (hxy : y ≠ x) : 1 / 2 < dist x y := by
  classical
  by_contra hcon
  push Not at hcon
  have hn : 0 < k * l := Nat.mul_pos hk h.pos
  -- finitely many points over the cycle in a ball
  have hfin : ∀ x : ℍ, {y | y ∈ closedBall x (1 / 2) ∧ p y ∈ cyc c l z}.Finite := fun x => by
    have h1 : ∀ v : ℍ, ∃ U ∈ 𝓝 v, InjOn p U := fun v => injOn_nhds_of_dh_ne hp.hol (hp.dh_ne v)
    choose U hU hUi using h1
    obtain ⟨t, -, ht⟩ := (isCompact_closedBall x (1 / 2)).elim_nhds_subcover U fun v _ => hU v
    refine Set.Finite.subset (t.finite_toSet.biUnion (t := fun v => {y | y ∈ U v ∧ p y ∈ cyc c l z}) fun v _ => ?_) ?_
    · refine Set.Finite.of_finite_image ((cyc c l z).finite_toSet.subset ?_) ((hUi v).mono fun y hy => hy.1)
      rintro _ ⟨y, hy, rfl⟩; exact hy.2
    · rintro y ⟨hy1, hy2⟩
      have := ht hy1
      simp only [mem_iUnion] at this ⊢
      obtain ⟨v, hv, hyv⟩ := this
      exact ⟨v, hv, hyv, hy2⟩
  -- one point over each point of the cycle
  have hs : ∀ w ∈ cyc c l z, ∃ x, p x = w := fun w hw => hp.surj w (hZ w hw)
  choose! s hs using hs
  set A : Set (ℂ × ℍ) := {q | q.1 ∈ cyc c l z ∧ q.2 ≠ s q.1 ∧ q.2 ∈ closedBall (s q.1) (1 / 2) ∧ p q.2 ∈ cyc c l z}
  have hAf : A.Finite := by
    refine Set.Finite.subset ((cyc c l z).finite_toSet.biUnion (t := fun w => Prod.mk w ''
      {y | y ∈ closedBall (s w) (1 / 2) ∧ p y ∈ cyc c l z}) fun w _ => (hfin _).image _) ?_
    rintro ⟨w, y⟩ ⟨h1, h2, h3, h4⟩
    simp only [mem_iUnion]
    exact ⟨w, h1, y, ⟨h3, h4⟩, rfl⟩
  -- move a pair to the chosen points
  have hmove : ∀ x y : ℍ, p x ∈ cyc c l z → p y ∈ cyc c l z → y ≠ x → dist x y ≤ 1 / 2 →
      ∃ y', (p x, y') ∈ A ∧ dist (s (p x)) y' = dist x y := by
    intro x y hx hy hxy hd
    obtain ⟨g, k', -, -, hg1, -, hg2, hkg, -, hgd, -⟩ := hp.exists_iso hp (a := x) (b := s (p x)) (hs _ hx)
    refine ⟨g y, ⟨hx, fun he => hxy ?_, ?_, by rw [hg1]; exact hy⟩, by rw [← hg2, hgd]⟩
    · have he' : g y = s (p x) := he
      rw [← hkg y, he']
      rw [← hg2, hkg]
    · rw [mem_closedBall, dist_comm]; change dist (s (p x)) (g y) ≤ _
      rw [← hg2, hgd]; exact hd
  obtain ⟨y₀, hy₀, -⟩ := hmove x y hx hy hxy hcon
  obtain ⟨⟨w, y₁⟩, ⟨hw, hne, hb, hy₁⟩, hmin⟩ := hAf.exists_minimalFor (fun q => dist (s q.1) q.2) A ⟨_, hy₀⟩
  set x₁ := s w
  have hx₁ : p x₁ = w := hs w hw
  have hmin' : ∀ q ∈ A, dist x₁ y₁ ≤ dist (s q.1) q.2 := fun q hq => by
    rcases le_total (dist x₁ y₁) (dist (s q.1) q.2) with h | h
    · exact h
    · exact hmin hq h
  set d := dist x₁ y₁
  have hd0 : 0 < d := dist_pos.2 (Ne.symm hne)
  have hd1 : d ≤ 1 / 2 := by rw [mem_closedBall, dist_comm] at hb; exact hb
  -- the inverse lift that fixes `y₁`
  obtain ⟨e1, e2⟩ := h.hasDerivAt_mul hm hy₁ k
  obtain ⟨J, hJ, hJ1, hJ2⟩ := hp.invLift hc hY (k * l) (x := y₁) (y := y₁) e1
  have hPd : Differentiable ℂ (f c)^[k * l] := (differentiable_f c).iterate _
  have hJ' : dh (up J) y₁ = (m ^ k)⁻¹ := by
    have h1 : ((f c)^[k * l] ∘ p) ∘ J = p := funext hJ1
    have h2 := dh_comp (hp.hol.post fun z => hPd _) hJ y₁
    rw [h1, hJ2, dh_post hp.hol (hPd _), e2.deriv] at h2
    have h3 := hp.dh_ne y₁
    have h4 : m ^ k ≠ 0 := pow_ne_zero _ hm
    apply eq_inv_of_mul_eq_one_left
    apply mul_right_cancel₀ h3
    linear_combination -h2
  obtain ⟨hdisp, hrig⟩ := fixed_disp hJ hJ2 (ε := 1 / 1000) (by rw [hJ']; exact hmk)
  obtain ⟨q, hq, hqx⟩ := exists_preimage hJ (x := x₁) fun v hv => by
    have h1 : dist v y₁ ≤ 3 / 2 := (dist_triangle v x₁ y₁).trans (by linarith)
    refine (hdisp v (by linarith)).trans ?_
    linarith
  have h1 : dist q y₁ ≤ dist q x₁ + d := dist_triangle _ _ _
  have h2 := hdisp q (by linarith)
  rw [hqx] at h2
  have h3 : dist q x₁ < d := by nlinarith [dist_nonneg (x := q) (y := x₁)]
  have hpq : p q = p x₁ := by
    rw [← hJ1 q, hqx, hx₁]; exact (h.hasDerivAt_mul hm hw k).1
  have hqx₁ : q = x₁ := by
    by_contra hqne
    have := hmin' (w, q) ⟨hw, hqne, by rw [mem_closedBall]; change dist q x₁ ≤ _; linarith, by rw [hpq, hx₁]; exact hw⟩
    change d ≤ dist x₁ q at this
    rw [dist_comm] at this; linarith
  have hid := hrig ⟨x₁, Ne.symm hne, by rw [← hqx₁]; rw [hqx, hqx₁]⟩
  refine iterate_ne_id c hn hYo ⟨z, hZ z (h.mem 0)⟩ fun v hv => ?_
  obtain ⟨u, rfl⟩ := hp.surj v hv
  have := hJ1 u
  rwa [hid] at this


lemma E_ycay (a z : ℍ) : GeneralMultibrot.UnboundedCenterPick.E (ycay a z) = Real.exp (dist z a) := by
  rw [GeneralMultibrot.UnboundedCenterPick.E, norm_ycay, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (dist z a / 2)
  have h1 : Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2) = Real.exp (-(dist z a / 2)) := Real.cosh_sub_sinh _
  have h2 : Real.cosh (dist z a / 2) + Real.sinh (dist z a / 2) = Real.exp (dist z a / 2) := Real.cosh_add_sinh _
  have h3 : (1 + Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2)) / (1 - Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2)) =
      (Real.cosh (dist z a / 2) + Real.sinh (dist z a / 2)) / (Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2)) := by
    have : Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2) ≠ 0 := by rw [h1]; exact (Real.exp_pos _).ne'
    have h4 : 1 - Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2) ≠ 0 := by
      rw [one_sub_div hc.ne']; exact div_ne_zero this hc.ne'
    field_simp
  rw [h3, h1, h2, ← Real.exp_sub]; congr 1; ring

lemma dF_ycay (F : ℍ → ℍ) (a z : ℍ) : dF F a (ycay a z) = ycay (F a) (F z) := by
  rw [dF, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma ycay_surj (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ∃ z : ℍ, ycay a z = u := by
  refine ⟨⟨cay a u, cay_im a hu⟩, ?_⟩
  have h1 := one_sub_ne hu
  have h2 := conj_sub_ne ⟨cay a u, cay_im a hu⟩ a
  rw [ycay, div_eq_iff h2]
  change cay a u - a = u * (cay a u - conj (a : ℂ))
  rw [cay]; field_simp; ring



/-- every deck transformation of `p` other than the identity moves `x` by at least `ρ` -/
def Sep (p : ℍ → ℂ) (x : ℍ) (ρ : ℝ) : Prop := ∀ y, p y = p x → y ≠ x → ρ ≤ dist x y

section
variable {Y : Set ℂ} {p : ℍ → ℂ}

lemma Cov.deck (h : Cov Y p) {x y : ℍ} (hxy : p y = p x) : ∃ g k : ℍ → ℍ, Hol (up g) ∧ Hol (up k) ∧ (∀ z, p (g z) = p z) ∧ (∀ z, p (k z) = p z) ∧
    g x = y ∧ (∀ z, k (g z) = z) ∧ (∀ z, g (k z) = z) ∧ (∀ z w, dist (g z) (g w) = dist z w) ∧ ((∃ z, g z = z) → ∀ z, g z = z) := by
  obtain ⟨g, k, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h.exists_iso h (a := x) (b := y) hxy
  refine ⟨g, k, h1, h2, h3, h4, h5, h6, h7, h8, fun ⟨z, hz⟩ => ?_⟩
  exact congrFun (lift_unique (J := fun z => z) h.hol (h.dh_ne z) h1 hol_coe h3 (fun z => rfl) hz)

lemma Cov.finite_near (h : Cov Y p) (x : ℍ) (w : ℂ) (R : ℝ) : {y | y ∈ closedBall x R ∧ p y = w}.Finite := by
  have h1 : ∀ v : ℍ, ∃ U ∈ 𝓝 v, InjOn p U := fun v => injOn_nhds_of_dh_ne h.hol (h.dh_ne v)
  choose U hU hUi using h1
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall x R).elim_nhds_subcover U fun v _ => hU v
  refine Set.Finite.subset (t.finite_toSet.biUnion (t := fun v => {y | y ∈ U v ∧ p y = w}) fun v _ => ?_) ?_
  · refine Set.Subsingleton.finite fun y hy y' hy' => hUi v hy.1 hy'.1 (hy.2.trans hy'.2.symm)
  · rintro y ⟨hy1, hy2⟩
    have := ht hy1
    simp only [mem_iUnion] at this ⊢
    obtain ⟨v, hv, hyv⟩ := this
    exact ⟨v, hv, hyv, hy2⟩

/-- **Lemma A.5(a)**, with `κ = 1/10`. -/
theorem same_lift (h : Cov Y p) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J J' : ℍ → ℍ} (hJ : Hol (up J)) (hJ' : Hol (up J'))
    (h1 : ∀ z, P (p (J z)) = p z) (h1' : ∀ z, P (p (J' z)) = p z) {x : ℍ} (hs : Sep p x (1 / 10))
    (hm : ∀ z, dist z x ≤ 1 → dist z (J z) ≤ 1 / 200) (hm' : ∀ z, dist z x ≤ 1 → dist z (J' z) ≤ 1 / 200) : J = J' := by
  obtain ⟨q, hq, hqx⟩ := exists_preimage hJ fun z hz => (hm z hz).trans (by norm_num)
  obtain ⟨q', hq', hqx'⟩ := exists_preimage hJ' fun z hz => (hm' z hz).trans (by norm_num)
  have h2 := hm q (hq.trans (by norm_num)); rw [hqx] at h2
  have h2' := hm' q' (hq'.trans (by norm_num)); rw [hqx'] at h2'
  have hpq : p q' = p q := by rw [← h1 q, hqx, ← h1' q', hqx']
  obtain ⟨g, k, -, -, g1, -, g2, -, -, g3, g4⟩ := Cov.deck h hpq
  have h3 : dist x (g x) ≤ 3 / 200 := by
    have e1 := dist_triangle4 x q' (g q) (g x)
    rw [g3, g2, dist_self, dist_comm x q'] at e1; linarith
  have h4 : g x = x := by
    by_contra hne
    have := hs _ (g1 x) hne; linarith
  have h5 : q' = q := by rw [← g2, g4 ⟨x, h4⟩]
  refine lift_unique (Q := P ∘ p) (h.hol.post fun z => hP _) (h.dh_ne q) hJ hJ' h1 h1' ?_
  rw [hqx, ← h5, hqx']

lemma conj_lift {P : ℂ → ℂ} {J g k : ℍ → ℍ} (h1 : ∀ z, P (p (J z)) = p z) (g1 : ∀ z, p (g z) = p z) (k1 : ∀ z, p (k z) = p z) :
    ∀ z, P (p ((g ∘ J ∘ k) z)) = p z := fun z => by simp only [Function.comp_apply]; rw [g1, h1, k1]

/-- **Lemma A.5(b)**, first claim, along a path from the fixed point. -/
theorem sep_path (h : Cov Y p) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J : ℍ → ℍ} (hJ : Hol (up J)) (h1 : ∀ z, P (p (J z)) = p z)
    (hfix : ∀ z w, J z = z → J w = w → z = w) {x : ℝ → ℍ} (hx : ContinuousOn x (Icc 0 1)) (h0 : J (x 0) = x 0)
    (hs : Sep p (x 0) (1 / 10)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, dist z (x t) ≤ 2 → dist z (J z) ≤ 1 / 200) :
    ∀ t ∈ Icc (0 : ℝ) 1, Sep p (x t) (1 / 10) := by
  set S : Set ℝ := {t | Sep p (x t) (1 / 10)}
  refine fun t ht => IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := S) ?_ hs ?_ ht
  · refine isClosed_of_closure_subset fun t ht => ?_
    have ht1 : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset_iff.2 inter_subset_right ht
    refine ⟨fun y hy hne => ?_, ht1⟩
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ht
    obtain ⟨g, k, hg, -, g1, -, g2, -, -, g3, g4⟩ := Cov.deck h hy
    have h2 : Tendsto (fun n => x (u n)) atTop (𝓝 (x t)) :=
      (hx t ht1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n => (hu n).2⟩)
    have h3 : Tendsto (fun n => dist (x (u n)) (g (x (u n)))) atTop (𝓝 (dist (x t) (g (x t)))) :=
      h2.dist ((hg.upc.tendsto _).comp h2)
    rw [← g2]
    refine ge_of_tendsto h3 (Eventually.of_forall fun n => (hu n).1 _ (g1 _) fun he => hne ?_)
    rw [← g2, g4 ⟨_, he⟩]
  · rintro t ⟨hts, ht⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    -- strict separation
    have hstrict : ∀ y, p y = p (x t) → y ≠ x t → 1 / 10 < dist (x t) y := fun y hy hne => by
      refine lt_of_le_of_ne (hts y hy hne) fun he => ?_
      obtain ⟨g, k, hg, hk, g1, k1, g2, kg, gk, g3, g4⟩ := Cov.deck h hy
      have h2 : J = g ∘ J ∘ k := by
        refine same_lift h hP hJ (hg.up_comp (hJ.up_comp hk)) h1 (conj_lift h1 g1 k1) hts (fun z hz => hm t ht1 z (by linarith)) fun z hz => ?_
        have e1 : dist (k (x t)) (x t) = 1 / 10 := by rw [← g3, gk, g2, he]
        have e2 : dist (k z) (k (x t)) = dist z (x t) := by rw [← g3, gk, gk]
        have e3 := dist_triangle (k z) (k (x t)) (x t)
        have e4 := hm t ht1 (k z) (by linarith)
        rw [← g3, gk] at e4; exact e4
      have h3 : J (g (x 0)) = g (x 0) := by
        have := congrFun h2 (g (x 0)); simp only [Function.comp_apply, kg, h0] at this; exact this
      have h4 := hfix _ _ h3 h0
      exact hne (by rw [← g2, g4 ⟨_, h4⟩])
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, 1 / 10 < m ∧ ∀ y, p y = p (x t) → y ≠ x t → m ≤ dist (x t) y := by
      have hf := Cov.finite_near h (x t) (p (x t)) 1
      set T := {y | y ∈ {y | y ∈ closedBall (x t) 1 ∧ p y = p (x t)} ∧ y ≠ x t} with hT
      have hTf : T.Finite := hf.subset fun y hy => hy.1
      rcases T.eq_empty_or_nonempty with he | hne
      · refine ⟨1, by norm_num, fun y hy hne => ?_⟩
        by_contra hcon
        have : y ∈ T := ⟨⟨by rw [mem_closedBall, dist_comm]; exact (not_le.1 hcon).le, hy⟩, hne⟩
        rw [he] at this; exact this
      · obtain ⟨y₀, hy₀, hmin⟩ := hTf.exists_minimalFor (fun y => dist (x t) y) T hne
        refine ⟨min 1 (dist (x t) y₀), lt_min (by norm_num) (hstrict _ hy₀.1.2 hy₀.2), fun y hy hyne => ?_⟩
        rcases le_total (dist (x t) y) 1 with h2 | h2
        · refine (min_le_right _ _).trans ?_
          have hyT : y ∈ T := ⟨⟨by rw [mem_closedBall, dist_comm]; exact h2, hy⟩, hyne⟩
          rcases le_total (dist (x t) y₀) (dist (x t) y) with h3 | h3
          · exact h3
          · exact hmin hyT h3
        · exact (min_le_left _ _).trans h2
    have hev : ∀ᶠ t' in 𝓝[>] t, dist (x t') (x t) < (m - 1 / 10) / 2 := by
      have h2 : Tendsto x (𝓝[>] t) (𝓝 (x t)) := (hx t ht1).mono_left (nhdsWithin_le_of_mem (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht.2)] with s hs1 hs2
        exact ⟨ht.1.trans (le_of_lt hs1), hs2.le⟩))
      exact h2.eventually (ball_mem_nhds _ (by linarith))
    filter_upwards [hev] with t' ht' y hy hne
    obtain ⟨g, k, -, -, g1, -, g2, -, -, g3, g4⟩ := Cov.deck h hy
    have h2 := hm2 (g (x t)) (g1 _) fun he => hne (by rw [← g2, g4 ⟨_, he⟩])
    have h3 := dist_triangle4 (x t) (x t') (g (x t')) (g (x t))
    rw [g3, g2, dist_comm (x t) (x t')] at h3
    linarith

/-- **Lemma A.5(b)**, second claim. -/
theorem fixed_match (h : Cov Y p) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J J' : ℍ → ℍ} (hJ : Hol (up J)) (hJ' : Hol (up J'))
    (h1 : ∀ z, P (p (J z)) = p z) (h1' : ∀ z, P (p (J' z)) = p z) (hfix : ∀ z w, J' z = z → J' w = w → z = w) {v v' x x' : ℍ}
    (hv : J v = v) (hv' : J' v' = v') (hs : Sep p x' (1 / 10))
    (hm : ∀ z, dist z x ≤ 1 → dist z (J z) ≤ 1 / 200) (hm' : ∀ z, dist z x' ≤ 1 → dist z (J' z) ≤ 1 / 200) (hxx : p x' = p x) :
    p v = p v' ∧ (v = v' → x = x') := by
  obtain ⟨g, k, hg, hk, g1, k1, g2, kg, gk, g3, g4⟩ := Cov.deck h hxx
  have h2 : J' = g ∘ J ∘ k := by
    refine same_lift h hP hJ' (hg.up_comp (hJ.up_comp hk)) h1' (conj_lift h1 g1 k1) hs hm' fun z hz => ?_
    have e4 := hm (k z) (by rwa [← g3, gk, g2])
    rw [← g3, gk] at e4; exact e4
  have h3 : J' (g v) = g v := by rw [h2]; simp only [Function.comp_apply, kg, hv]
  have h4 := hfix _ _ h3 hv'
  refine ⟨by rw [← h4, g1], fun he => ?_⟩
  rw [← g2, g4 ⟨v, by rw [h4, he]⟩]

end

end GeneralMultibrot.UnboundedCenterInjectivityMetric
