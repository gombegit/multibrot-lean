/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296
MLC/ArmLoop.lean §§4-5. Actual no-winding agreement for a polynomial
with an arbitrary marked local multiplicity M, using true hyperbolic
length, actual Jordan index and the actual disk-cover lift. This treats
M=d^h and not just powers of two. -/
module
public import GeneralMultibrot.UnboundedJordanIndex
public import GeneralMultibrot.UnboundedLogGrowth

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.UnboundedNoWinding
open UnboundedJordanIndex UnboundedDiskMetric UnboundedCuspTheory UnboundedLogGrowth
open UnboundedPLYNetLoop (S₀ S₀_norm Sh Sh_norm isCompact_Sh)
open CanonicalWinding
set_option maxHeartbeats 3500000
/-- **Argument principle** for a polynomial along a path: the logarithm of `R ∘ J` is the sum of those of `J - r`. -/
lemma log_poly {R : Polynomial ℂ} (hR : R ≠ 0) {J : ℝ → ℂ} {L : ℂ → ℝ → ℂ}
    (hL : ∀ r ∈ R.roots, ContinuousOn (L r) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L r t) = J t - r)
    {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1)) (hΨe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Ψ t) = R.eval (J t)) :
    Ψ 1 - Ψ 0 = ∑ r ∈ R.roots.toFinset, (R.roots.count r : ℂ) * (L r 1 - L r 0) := by
  classical
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hR
  have hev : ∀ z, R.eval z = R.leadingCoeff * ∏ r ∈ R.roots.toFinset, (z - r) ^ R.roots.count r := fun z => by
    conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    simp
  have h1 := log_unique (S := Icc (0 : ℝ) 1) isPreconnected_Icc hΨ
    (L₂ := fun t => log R.leadingCoeff + ∑ r ∈ R.roots.toFinset, (R.roots.count r : ℂ) * L r t)
    (continuousOn_const.add (continuousOn_finsetSum _ fun r hr => continuousOn_const.mul (hL r (Multiset.mem_toFinset.1 hr)).1))
    (fun t ht => by
      rw [hΨe t ht, hev, exp_add, exp_log hlc, exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [exp_nat_mul, (hL r (Multiset.mem_toFinset.1 hr)).2 t ht])
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [h1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- [Jas26b, p. 56]: a Jordan curve that surrounds `w` is mapped by `q` to a curve that winds at least `M` times about `q w = w`,
if `q - w` vanishes at `w` to the order `M`. -/
lemma jordan_contra {q : Polynomial ℂ} {w : ℂ} {M : ℕ} (hq : q - Polynomial.C w ≠ 0)
    (hM : M ≤ (q - Polynomial.C w).rootMultiplicity w) (hM0 : 0 < M) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1)
    (hinj : InjOn J (Ico 0 1)) (hav : ∀ t ∈ Icc (0 : ℝ) 1, q.eval (J t) ≠ w) (hw : wind J w ≠ 0) {Ψ : ℝ → ℂ}
    (hΨ : ContinuousOn Ψ (Icc 0 1)) (hΨe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Ψ t) = q.eval (J t) - w)
    (hb : ‖Ψ 1 - Ψ 0‖ < 2 * π * M) : False := by
  classical
  obtain ⟨ε, hε, hind⟩ := jordan_index J hJ h01 hinj
  set R := q - Polynomial.C w with hRdef
  have hRe : ∀ z, R.eval z = q.eval z - w := fun z => by simp [hRdef]
  have hoff : ∀ r ∈ R.roots, ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ r := fun r hr t ht h => by
    have := (Polynomial.mem_roots hq).1 hr
    rw [Polynomial.IsRoot, hRe, ← h] at this
    exact hav t ht (sub_eq_zero.1 this)
  have hwr : w ∈ R.roots := by
    rw [Polynomial.mem_roots hq, ← Polynomial.rootMultiplicity_pos hq]; omega
  choose! L hL using fun r (hr : r ∈ R.roots) => exists_log_path hJ (hoff r hr)
  have h1 := log_poly hq hL hΨ (fun t ht => by rw [hΨe t ht, hRe])
  have hr : ∀ r ∈ R.roots, ∃ e : ℕ, wind J r = e * ε := fun r hr => by
    rcases hind r (hoff r hr) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  choose! e he using hr
  have hew : e w = 1 := by
    have h2 := (hind w (hoff w hwr)).resolve_left hw
    have h3 := he w hwr
    have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
    rw [h2] at h3
    have : (e w : ℂ) = 1 := mul_right_cancel₀ hε0 (by rw [one_mul]; exact h3.symm)
    exact_mod_cast this
  have h2 : Ψ 1 - Ψ 0 = 2 * π * I * ε * ((∑ r ∈ R.roots.toFinset, R.roots.count r * e r : ℕ) : ℂ) := by
    rw [h1]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Multiset.mem_toFinset.1 hr
    rw [wind_eq (hL r hr').1 (hL r hr').2, he r hr']; ring
  have h3 : M ≤ ∑ r ∈ R.roots.toFinset, R.roots.count r * e r := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun r => R.roots.count r * e r) (fun _ _ => Nat.zero_le _)
      (Multiset.mem_toFinset.2 hwr))
    simp only [hew, mul_one, Polynomial.count_roots]; exact hM
  have hεn : ‖ε‖ = 1 := by rcases hε with h | h <;> simp [h]
  rw [h2, norm_mul, norm_mul, norm_mul, norm_mul, hεn, norm_I, norm_natCast, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_two, mul_one, mul_one] at hb
  have h4 : (M : ℝ) ≤ ((∑ r ∈ R.roots.toFinset, R.roots.count r * e r : ℕ) : ℝ) := by exact_mod_cast h3
  have := Real.pi_pos
  nlinarith
/-- points of the radii to the points of `Σ_h` -/
lemma radius_Sh {M : ℕ} {c : ℂ} (hc : c ∈ Sh M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) * c ∈ Sh M ∨ ‖(x : ℂ) * c‖ ^ M < 1 / 2 := by
  have h1 := pow_le_one₀ (n := M) hx.1 hx.2
  have h2 := pow_nonneg hx.1 M
  have h3 : ((x : ℂ) * c) ^ M = ((x ^ M : ℝ) : ℂ) * c ^ M := by rw [mul_pow, ofReal_pow]
  have h4 : ‖(x : ℂ) * c‖ ^ M = x ^ M * ‖c ^ M‖ := by rw [← norm_pow, h3, norm_mul, norm_real, Real.norm_of_nonneg h2]
  rcases hc with h | ⟨t, ht, h⟩
  · rcases eq_or_lt_of_le h1 with h5 | h5
    · left; left; rw [h3, h5]; simp [h]
    · right; rw [h4, h]; linarith
  · rw [h] at h3 h4
    rcases le_or_gt (1 / 2) (x ^ M * t) with h5 | h5
    · left; right; exact ⟨x ^ M * t, ⟨h5, by nlinarith [ht.1, ht.2]⟩, by rw [h3]; push_cast; ring⟩
    · right; rw [h4, norm_real, Real.norm_of_nonneg (by linarith [ht.1])]; exact h5

/-- The closing path from `b'` to `b`, along a radius or along two radii. -/
lemma exists_closing {b b' : ℂ} (hb : b ≠ 0) (hb' : b' ≠ 0) (hne : b ≠ b') : ∃ κ : ℝ → ℂ, Continuous κ ∧ κ 0 = b' ∧ κ 1 = b ∧
    InjOn κ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, κ t = x * b ∨ κ t = x * b' := by
  by_cases h : ∃ x : ℝ, 0 < x ∧ b' = x * b
  · obtain ⟨x, hx, rfl⟩ := h
    have hx1 : x ≠ 1 := fun h => hne (by simp [h])
    refine ⟨fun t => (((1 - t) * x + t : ℝ) : ℂ) * b, by fun_prop, by simp, by simp, fun s hs t ht hst => ?_, fun t ht => ?_⟩
    · have h1 := mul_right_cancel₀ hb hst
      have h2 : (1 - s) * x + s = (1 - t) * x + t := by exact_mod_cast h1
      have h3 : (s - t) * (1 - x) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd (by linarith) hx1
    · have h1 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx.le
      rcases le_or_gt x 1 with h2 | h2
      · exact ⟨(1 - t) * x + t, ⟨by linarith [ht.1], by nlinarith [ht.1, ht.2]⟩, Or.inl rfl⟩
      · refine ⟨(1 - t) + t / x, ⟨by have := div_nonneg ht.1 hx.le; linarith [ht.2], ?_⟩, Or.inr ?_⟩
        · have : t / x ≤ t := div_le_self ht.1 h2.le
          linarith
        · have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
          push_cast; field_simp
  · push Not at h
    refine ⟨fun t => ((max (1 - 2 * t) 0 : ℝ) : ℂ) * b' + ((max (2 * t - 1) 0 : ℝ) : ℂ) * b, by fun_prop, ?_, ?_, ?_, fun t ht => ?_⟩
    · norm_num
    · norm_num
    · have key : ∀ s t : ℝ, s ≤ t → ((max (1 - 2 * s) 0 : ℝ) : ℂ) * b' + ((max (2 * s - 1) 0 : ℝ) : ℂ) * b =
          ((max (1 - 2 * t) 0 : ℝ) : ℂ) * b' + ((max (2 * t - 1) 0 : ℝ) : ℂ) * b → s = t := fun s t hst he => by
        rcases le_or_gt t (1 / 2) with h1 | h1
        · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)] at he
          simpa [hb'] using he
        · rw [max_eq_right (by linarith : 1 - 2 * t ≤ 0), max_eq_left (by linarith : 0 ≤ 2 * t - 1)] at he
          rcases le_or_gt (1 / 2) s with h3 | h3
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at he
            simpa [hb] using he
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at he
            exfalso
            refine h ((2 * t - 1) / (1 - 2 * s)) (div_pos (by linarith) (by linarith)) ?_
            have h4 : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - 2 * s : ℝ) ≠ 0)
            rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff h4]
            simp only [ofReal_zero, zero_mul, add_zero, zero_add] at he
            rw [mul_comm]; exact he
      intro s _ t _ he
      rcases le_total s t with h' | h'
      · exact key s t h' he
      · exact (key t s h' he.symm).symm
    · rcases le_or_gt t (1 / 2) with h1 | h1
      · exact ⟨1 - 2 * t, ⟨by linarith, by linarith [ht.1]⟩, Or.inr (by
          show _ + _ = _
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]; simp)⟩
      · exact ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, Or.inl (by
          show _ + _ = _
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]; simp)⟩

/-- What the winding argument uses: `q = F^h`, `M = 2^h`, `X = ℂ \ W`, `Y = q⁻¹ X`, `g` the inverse of the internal coordinate of `D₁`,
`w = w_i` with `i ≠ 1`. -/
structure WindData (X Y : Set ℂ) (q : Polynomial ℂ) (g : ℂ → ℂ) (M : ℕ) (w : ℂ) : Prop where
  open_Y : IsOpen Y
  conn_Y : IsPreconnected Y
  univ : ∀ P : ℂ → ℂ, Univ Y P → Univ X fun z => q.eval (P z)
  M_pos : 0 < M
  gc : ContinuousOn g (closedBall 0 1)
  gi : InjOn g (closedBall 0 1)
  gd : DifferentiableOn ℂ g (ball 0 1)
  gq : ∀ b : ℂ, ‖b‖ ≤ 1 → q.eval (g b) = g (b ^ M)
  gw : ∀ b : ℂ, ‖b‖ ≤ 1 → g b ≠ w
  gY : ∀ b ∈ Sh M, g b ∈ Y
  wX : w ∉ X
  ne : q - Polynomial.C w ≠ 0
  mult : M ≤ (q - Polynomial.C w).rootMultiplicity w

/-- a branch of the inverse of a continuous injection of a compact set is continuous -/
lemma inv_cont {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K) (hi : InjOn g K) :
    ∃ s : ℂ → ℂ, ContinuousOn s (g '' K) ∧ ∀ b ∈ K, s (g b) = b := by
  classical
  refine ⟨Function.invFunOn g K, ?_, fun b hb => hi (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb (Function.invFunOn_eq ⟨b, hb, rfl⟩)⟩
  have hl : ∀ b ∈ K, Function.invFunOn g K (g b) = b := fun b hb =>
    hi (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb (Function.invFunOn_eq ⟨b, hb, rfl⟩)
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨g '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn (hg.mono inter_subset_right)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨h1, b, hb, rfl⟩
    exact ⟨⟨b, ⟨by simpa [hl b hb] using h1, hb⟩, rfl⟩, b, hb, rfl⟩
  · rintro ⟨⟨b, ⟨h1, hb⟩, rfl⟩, h2⟩
    exact ⟨by simpa [hl b hb] using h1, h2⟩


/-- The genuine universal cover is open on every open subset of its disk. -/
lemma _root_.GeneralMultibrot.UnboundedCuspTheory.Univ.open_image {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) :
    IsOpen (P '' U) := UnboundedOuterBoundaryBalls.open_image isOpen_ball h.diff h.deriv_ne hU hU1

/-- a compact set of the base is covered by a compact set -/
lemma _root_.GeneralMultibrot.UnboundedCuspTheory.Univ.compact_cover {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) (hc : IsPreconnected X) {K : Set ℂ} (hK : IsCompact K)
    (hKX : K ⊆ X) : ∃ R < 1, ∀ y ∈ K, ∃ u : ℂ, ‖u‖ ≤ R ∧ P u = y := by
  have hR : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 1) < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => P '' ball 0 (1 - 1 / ((n : ℝ) + 1)))
    (fun n => h.open_image hX isOpen_ball (ball_subset_ball (hR n).le)) (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := h.surj hX hc y (hKX hy)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball1.1 hz))
      exact mem_iUnion.2 ⟨n, z, mem_ball_zero_iff.2 (by linarith), rfl⟩)
    (Monotone.directed_le fun m n hmn => image_mono (ball_subset_ball (by
      have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith)))
  exact ⟨_, hR n, fun y hy => by obtain ⟨u, hu, e⟩ := hn hy; exact ⟨u, (mem_ball_zero_iff.1 hu).le, e⟩⟩

variable {X Y : Set ℂ} {q : Polynomial ℂ} {g : ℂ → ℂ} {M : ℕ} {w : ℂ}

/-- A shortest path with nonzero winding number, moved to a radius of the disk. -/
lemma exists_shortest (H : WindData X Y q g M w) {P Φ ℓ : ℂ → ℂ} (hP : Univ Y P) (hΦ : ContinuousOn Φ (ball 0 1))
    (hΦe : ∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) = P z - w) (hℓ : ContinuousOn ℓ (closedBall 0 1))
    (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w) {u₀ v₀ b₀ b₀' : ℂ} (hu₀ : ‖u₀‖ < 1) (hv₀ : ‖v₀‖ < 1) (hb₀ : b₀ ∈ Sh M) (hb₀' : b₀' ∈ Sh M)
    (e₀ : P u₀ = g b₀) (e₀' : P v₀ = g b₀') (hbad : Φ v₀ - Φ u₀ ≠ ℓ b₀' - ℓ b₀) :
    ∃ (Q Θ : ℂ → ℂ) (R : ℝ) (b b' : ℂ), Univ Y Q ∧ ContinuousOn Θ (ball 0 1) ∧ (∀ z : ℂ, ‖z‖ < 1 → exp (Θ z) = Q z - w) ∧ 0 ≤ R ∧ R < 1 ∧
      b ∈ Sh M ∧ b' ∈ Sh M ∧ Q 0 = g b ∧ Q R = g b' ∧ Θ R - Θ 0 ≠ ℓ b' - ℓ b ∧ dd 0 (R : ℂ) ≤ dd u₀ v₀ ∧
      ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → Q x = g c → Q y = g c' → Θ y - Θ x ≠ ℓ c' - ℓ c → dd 0 (R : ℂ) ≤ dd x y := by
  have hM := H.M_pos
  have hsub : Sh M ⊆ closedBall 0 1 := fun b hb => mem_closedBall_zero_iff.2 (Sh_norm hM hb).1
  have hcomp : IsCompact (g '' Sh M) := (isCompact_Sh hM).image_of_continuousOn (H.gc.mono hsub)
  obtain ⟨R₀, hR₀, hcov⟩ := hP.compact_cover H.open_Y H.conn_Y hcomp (by rintro _ ⟨b, hb, rfl⟩; exact H.gY b hb)
  obtain ⟨R₁, hR₁, hR₁'⟩ := norm_le_of_dd (S := dd u₀ v₀) hR₀
  -- differences that are not equal differ by `2π`
  have hgap : ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → P x = g c → P y = g c' → Φ y - Φ x ≠ ℓ c' - ℓ c →
      2 * π ≤ ‖Φ y - Φ x - (ℓ c' - ℓ c)‖ := fun x y c c' hx hy hc hc' h1 h2 h3 => by
    refine two_pi_le ?_ (sub_ne_zero.2 h3)
    have k1 := sub_ne_zero.2 (H.gw c (Sh_norm hM hc).1)
    have k2 := sub_ne_zero.2 (H.gw c' (Sh_norm hM hc').1)
    rw [exp_sub, exp_sub, exp_sub, hΦe y hy, hΦe x hx, hℓe _ (Sh_norm hM hc').1, hℓe _ (Sh_norm hM hc).1, h1, h2]
    field_simp
  let A : Set (ℂ × ℂ × ℂ × ℂ) := (closedBall 0 R₀ ×ˢ closedBall 0 R₁ ×ˢ Sh M ×ˢ Sh M)
  have hA : IsCompact A := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod ((isCompact_Sh hM).prod (isCompact_Sh hM)))
  have hA1 : ∀ x ∈ A, x.1 ∈ ball (0 : ℂ) 1 := fun x hx => closedBall_subset_ball hR₀ hx.1
  have hA2 : ∀ x ∈ A, x.2.1 ∈ ball (0 : ℂ) 1 := fun x hx => closedBall_subset_ball hR₁ hx.2.1
  have hA3 : ∀ x ∈ A, x.2.2.1 ∈ closedBall (0 : ℂ) 1 := fun x hx => hsub hx.2.2.1
  have hA4 : ∀ x ∈ A, x.2.2.2 ∈ closedBall (0 : ℂ) 1 := fun x hx => hsub hx.2.2.2
  have c1 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => P x.1 - g x.2.2.1) A :=
    (hP.diff.continuousOn.comp (by fun_prop) hA1).sub (H.gc.comp (by fun_prop) hA3)
  have c2 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => P x.2.1 - g x.2.2.2) A :=
    (hP.diff.continuousOn.comp (by fun_prop) hA2).sub (H.gc.comp (by fun_prop) hA4)
  have c3 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => ‖Φ x.2.1 - Φ x.1 - (ℓ x.2.2.2 - ℓ x.2.2.1)‖) A :=
    (((hΦ.comp (by fun_prop) hA2).sub (hΦ.comp (by fun_prop) hA1)).sub
      ((hℓ.comp (by fun_prop) hA4).sub (hℓ.comp (by fun_prop) hA3))).norm
  have c4 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => dd x.1 x.2.1) A :=
    dd_continuousOn.comp (f := fun x : ℂ × ℂ × ℂ × ℂ => (x.1, x.2.1)) (by fun_prop) fun x hx => ⟨hA1 x hx, hA2 x hx⟩
  let B : Set (ℂ × ℂ × ℂ × ℂ) := A ∩ (fun x => ((P x.1 - g x.2.2.1, P x.2.1 - g x.2.2.2), ‖Φ x.2.1 - Φ x.1 - (ℓ x.2.2.2 - ℓ x.2.2.1)‖)) ⁻¹'
    (({0} ×ˢ {0}) ×ˢ Ici (2 * π))
  have hB : IsCompact B := hA.of_isClosed_subset
    (((c1.prodMk c2).prodMk c3).preimage_isClosed_of_isClosed hA.isClosed
      ((isClosed_singleton.prod isClosed_singleton).prod isClosed_Ici)) inter_subset_left
  -- every bad pair can be moved into `B`
  have hmove : ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → P x = g c → P y = g c' → Φ y - Φ x ≠ ℓ c' - ℓ c →
      dd x y ≤ dd u₀ v₀ → ∃ x' y', (x', y', c, c') ∈ B ∧ dd x' y' = dd x y := fun x y c c' hx hy hc hc' h1 h2 h3 h4 => by
    obtain ⟨x', hx', e1⟩ := hcov (g c) ⟨c, hc, rfl⟩
    have hx'1 : ‖x'‖ < 1 := by linarith
    obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP hx hx'1 (by rw [e1, h1])
    have hy' := mem_ball1.1 (k2 (mem_ball1.2 hy))
    have e2 : dd x' (γ y) = dd x y := by rw [← k4, k5 x y hx hy]
    have e3 : Φ (γ y) - Φ x' = Φ y - Φ x := by
      rw [← k4]
      exact log_unique (S := ball (0 : ℂ) 1) (convex_ball _ _).isPreconnected (L₁ := fun z => Φ (γ z)) (hΦ.comp k1.continuousOn k2) hΦ
        (fun z hz => by rw [hΦe _ (mem_ball1.1 (k2 hz)), hΦe _ (mem_ball1.1 hz), k3 z (mem_ball1.1 hz)]) (mem_ball1.2 hx) (mem_ball1.2 hy)
    refine ⟨x', γ y, ⟨⟨mem_closedBall_zero_iff.2 hx', mem_closedBall_zero_iff.2 (hR₁' _ _ hx' hy' (e2 ▸ h4)), hc, hc'⟩,
      ⟨⟨by simp [e1], by simp [k3 y hy, h2]⟩, ?_⟩⟩, e2⟩
    simp only [mem_Ici]; rw [e3]; exact hgap x y c c' hx hy hc hc' h1 h2 h3
  obtain ⟨x₁, y₁, hB₁, hd₁⟩ := hmove _ _ _ _ hu₀ hv₀ hb₀ hb₀' e₀ e₀' hbad le_rfl
  obtain ⟨⟨u, v, b, b'⟩, hm, hmin⟩ := hB.exists_isMinOn ⟨_, hB₁⟩ (c4.mono inter_subset_left)
  obtain ⟨hmA, ⟨hm1, hm2⟩, hm3⟩ := hm
  simp only [mem_singleton_iff, sub_eq_zero, mem_Ici] at hm1 hm2 hm3
  have hu : ‖u‖ < 1 := mem_ball1.1 (hA1 _ hmA)
  have hv : ‖v‖ < 1 := mem_ball1.1 (hA2 _ hmA)
  have hle : dd u v ≤ dd u₀ v₀ := by
    have := hmin hB₁; simp only [mem_ofPred_eq] at this; rw [hd₁] at this; exact this
  have hne : Φ v - Φ u ≠ ℓ b' - ℓ b := fun h => by
    rw [h, sub_self, norm_zero] at hm3; linarith [Real.pi_pos]
  have hmin' : ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → P x = g c → P y = g c' → Φ y - Φ x ≠ ℓ c' - ℓ c →
      dd u v ≤ dd x y := fun x y c c' hx hy hc hc' h1 h2 h3 => by
    rcases le_or_gt (dd x y) (dd u₀ v₀) with h | h
    · obtain ⟨x', y', h4, h5⟩ := hmove x y c c' hx hy hc hc' h1 h2 h3 h
      have := hmin h4; simp only [mem_ofPred_eq] at this; rw [h5] at this; exact this
    · linarith
  -- move to a radius
  set t := mob (-u) v with ht
  have ht1 : ‖t‖ < 1 := mob_neg_lt hu hv
  obtain ⟨ζ, hζ, hζt⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * (‖t‖ : ℂ) = t := by
    by_cases h0 : t = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨t / ‖t‖, ?_, div_mul_cancel₀ _ hn⟩
      rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  have hζm : MapsTo (fun z => ζ * z) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz => by
    rw [mem_ball1] at hz ⊢; rwa [norm_mul, hζ, one_mul]
  have hζl : ∀ z : ℂ, ‖z‖ < 1 → ‖ζ * z‖ < 1 := fun z hz => mem_ball1.1 (hζm (mem_ball1.2 hz))
  have hiso : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dd (mob u (ζ * x)) (mob u (ζ * y)) = dd x y := fun x y hx hy => by
    rw [dd_mob_mob hu (hζl x hx) (hζl y hy), dd, dd]
    have : pd (ζ * x) (ζ * y) = pd x y := by
      have hz : conj ζ * ζ = 1 := by rw [conj_mul', hζ]; simp
      rw [pd, pd, ← mul_sub, norm_mul, hζ, one_mul, map_mul, show conj ζ * conj x * (ζ * y) = conj ζ * ζ * (conj x * y) by ring, hz, one_mul]
    rw [this]
  have hmv : mob u (ζ * ((‖t‖ : ℝ) : ℂ)) = v := by rw [hζt, ht, mob_neg_mob hu hv]
  have hmu : mob u (ζ * 0) = u := by rw [mul_zero, mob_zero]
  have hR1 : ‖((‖t‖ : ℝ) : ℂ)‖ < 1 := by rwa [norm_real, norm_norm]
  have hdR : dd 0 ((‖t‖ : ℝ) : ℂ) = dd u v := by rw [← hiso 0 _ (by simp) hR1, hmv, hmu]
  have hT : ∀ z : ℂ, ‖z‖ < 1 → ‖mob u (ζ * z)‖ < 1 := fun z hz => norm_mob_lt hu (hζl z hz)
  refine ⟨fun z => P (mob u (ζ * z)), fun z => Φ (mob u (ζ * z)), ‖t‖, b, b', univ_rot (univ_mob hP hu) hζ, ?_, fun z hz => hΦe _ (hT z hz),
    norm_nonneg _, ht1, hmA.2.2.1, hmA.2.2.2, by simp only [hmu, hm1], by simp only [hmv, hm2], by simp only [hmu, hmv]; exact hne,
    by rw [hdR]; exact hle, fun x y c c' hx hy hc hc' h1 h2 h3 => ?_⟩
  · exact hΦ.comp ((differentiableOn_mob hu).continuousOn.comp (by fun_prop) hζm) ((mapsTo_mob hu).comp hζm)
  · rw [hdR, ← hiso x y hx hy]
    exact hmin' _ _ c c' (hT x hx) (hT y hy) hc hc' h1 h2 h3
/-- a shortest repetition of a locally injective path is a simple loop -/
lemma exists_simple_loop {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1))
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V, IsOpen V ∧ t ∈ V ∧ InjOn J (V ∩ Icc 0 1)) (hrep : ¬ InjOn J (Icc 0 1)) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ J s = J t ∧ InjOn J (Ico s t) := by
  choose! V hVo hV hVi using hloc
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1) (c := fun i : Icc (0 : ℝ) 1 => V i) isCompact_Icc
    (fun i => hVo i i.2) (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, hV t ht⟩)
  have hfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, J s = J t → s < t → δ ≤ t - s := fun s hs t ht h hst => by
    by_contra! hc
    obtain ⟨i, hi⟩ := hL s hs
    have := hVi i i.2 ⟨hi (mem_ball_self hδ), hs⟩ ⟨hi (by rw [mem_ball, Real.dist_eq, abs_of_pos] <;> linarith), ht⟩ h
    linarith
  let K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ (fun x => (J x.1 - J x.2, x.2 - x.1)) ⁻¹' ({0} ×ˢ Ici δ)
  have hK : IsCompact K := by
    have hc := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    refine hc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ hc.isClosed (isClosed_singleton.prod isClosed_Ici)) inter_subset_left
    have m1 : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx => hx.1
    have m2 : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx => hx.2
    exact ((hJ.comp continuousOn_fst m1).sub (hJ.comp continuousOn_snd m2)).prodMk (by fun_prop)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, J s = J t → s < t → (s, t) ∈ K := fun s hs t ht h hst =>
    ⟨⟨hs, ht⟩, by simp [h], hfar s hs t ht h hst⟩
  have hne : K.Nonempty := by
    simp only [InjOn, not_forall] at hrep
    obtain ⟨s, hs, t, ht, h, hst⟩ := hrep
    rcases lt_or_gt_of_ne hst with h' | h'
    · exact ⟨_, hmem s hs t ht h h'⟩
    · exact ⟨_, hmem t ht s hs h.symm h'⟩
  obtain ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, h1, h2⟩, hmin⟩ := hK.exists_isMinOn hne (f := fun x : ℝ × ℝ => x.2 - x.1) (by fun_prop)
  simp only [mem_singleton_iff, mem_Ici, sub_eq_zero] at h1 h2 hs ht
  refine ⟨s, t, hs.1, by linarith, ht.2, h1, fun x hx y hy hxy => ?_⟩
  have key : ∀ x ∈ Ico s t, ∀ y ∈ Ico s t, J x = J y → ¬ x < y := fun x hx y hy hxy hlt => by
    have := hmin (hmem x ⟨hs.1.trans hx.1, hx.2.le.trans ht.2⟩ y ⟨hs.1.trans hy.1, hy.2.le.trans ht.2⟩ hxy hlt)
    simp only [mem_ofPred_eq] at this
    linarith [hx.1, hy.2]
  exact le_antisymm (not_lt.1 (key y hy x hx hxy.symm)) (not_lt.1 (key x hx y hy hxy))

/-- two paths in sequence -/
noncomputable def cat (J₁ J₂ : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then J₁ (2 * t) else J₂ (2 * t - 1)

lemma cat_zero {J₁ J₂ : ℝ → ℂ} : cat J₁ J₂ 0 = J₁ 0 := by simp [cat]
lemma cat_one {J₁ J₂ : ℝ → ℂ} : cat J₁ J₂ 1 = J₂ 1 := by norm_num [cat]

lemma cat_cont {J₁ J₂ : ℝ → ℂ} (h₁ : ContinuousOn J₁ (Icc 0 1)) (h₂ : ContinuousOn J₂ (Icc 0 1)) (h : J₁ 1 = J₂ 0) :
    ContinuousOn (cat J₁ J₂) (Icc 0 1) := by
  have hI : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hI]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (h₁.comp (f := fun t => 2 * t) (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
    simp only [cat, Function.comp]; rw [ite_eq_left ht.2]
  · refine (h₂.comp (f := fun t => 2 * t - 1) (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h3 | h3
    · rw [← h3]; norm_num [cat, h]
    · simp only [cat, Function.comp]; rw [ite_eq_right (by linarith)]

lemma cat_forall {J₁ J₂ : ℝ → ℂ} {p : ℝ → ℂ → Prop} (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, p (t / 2) (J₁ t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, p ((t + 1) / 2) (J₂ t)) : ∀ t ∈ Icc (0 : ℝ) 1, p t (cat J₁ J₂ t) := fun t ht => by
  rw [cat]; split_ifs with h
  · have := h₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
  · have := h₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
    rwa [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero] at this

lemma cat_exp {J₁ J₂ L₁ L₂ : ℝ → ℂ} {f : ℂ → ℂ} (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, exp (L₁ t) = f (J₁ t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, exp (L₂ t) = f (J₂ t)) : ∀ t ∈ Icc (0 : ℝ) 1, exp (cat L₁ L₂ t) = f (cat J₁ J₂ t) := fun t ht => by
  rw [cat, cat]; split_ifs with h
  · exact h₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · exact h₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

/-- two simple arcs with the same endpoints and disjoint interiors -/
lemma cat_inj {J₁ J₂ : ℝ → ℂ} (h₁ : InjOn J₁ (Icc 0 1)) (h₂ : InjOn J₂ (Icc 0 1)) (h : J₁ 1 = J₂ 0) (h' : J₂ 1 = J₁ 0)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, J₁ s ≠ J₂ t) : InjOn (cat J₁ J₂) (Ico 0 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, s ≤ 1 / 2 → 1 / 2 < t → cat J₁ J₂ s ≠ cat J₁ J₂ t := fun s hs t ht h3 h4 h5 => by
    rw [cat, cat, ite_eq_left h3, ite_eq_right (by linarith)] at h5
    have ht' : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rcases eq_or_lt_of_le hs.1 with h6 | h6
    · rw [← h6, mul_zero, ← h'] at h5
      have := h₂ h11 ht' h5; linarith [ht.2]
    · rcases eq_or_lt_of_le h3 with h7 | h7
      · rw [h7, mul_div_cancel₀ _ (two_ne_zero' ℝ), h] at h5
        have := h₂ h01 ht' h5; linarith
      · exact hd (2 * s) ⟨by linarith, by linarith⟩ _ ht' h5
  intro s hs t ht hst
  rcases le_or_gt s (1 / 2) with h3 | h3 <;> rcases le_or_gt t (1 / 2) with h4 | h4
  · rw [cat, cat, ite_eq_left h3, ite_eq_left h4] at hst
    have := h₁ ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ hst; linarith
  · exact absurd hst (hx s hs t ht h3 h4)
  · exact absurd hst.symm (hx t ht s hs h4 h3)
  · rw [cat, cat, ite_eq_right (by linarith), ite_eq_right (by linarith)] at hst
    have := h₂ ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ hst; linarith

variable {X Y : Set ℂ} {q : Polynomial ℂ} {g : ℂ → ℂ} {M : ℕ} {w : ℂ}

lemma ray_in {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(t : ℂ) * R‖ = t * R ∧ ‖(t : ℂ) * R‖ < 1 := by
  have : ‖(t : ℂ) * R‖ = t * R := by
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hR0]
  exact ⟨this, by rw [this]; nlinarith [ht.1, ht.2]⟩

/-- **Short paths do not wind**, [Jas26b, pp. 55-56]. If the ends of a path of `Y` of length at most `S` lie on `Σ_h`, and
`C e^S` is less than `2^h`, then the change of `log (z - w)` along the path is that along `D₁`. -/
theorem no_winding (H : WindData X Y q g M w) {r A S : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hinj : ∀ b ∈ S₀, ∀ P : ℂ → ℂ, Univ X P → P 0 = g b → InjOn P (ball 0 r)) {P Φ ℓ : ℂ → ℂ} (hP : Univ Y P)
    (hΦ : ContinuousOn Φ (ball 0 1)) (hΦe : ∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) = P z - w) (hℓ : ContinuousOn ℓ (closedBall 0 1))
    (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w) (hA : ∀ b ∈ S₀, ∀ b' ∈ S₀, ‖ℓ b' - ℓ b‖ ≤ A)
    (hS : 32 / r * Real.exp S + A < 2 * π * M) {u v b b' : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hb : b ∈ Sh M) (hb' : b' ∈ Sh M)
    (e : P u = g b) (e' : P v = g b') (huv : dd u v ≤ S) : Φ v - Φ u = ℓ b' - ℓ b := by
  by_contra hbad
  obtain ⟨Q, Θ, R, a, a', hQ, hΘ, hΘe, hR0, hR1, ha, ha', e0, eR, hbad', hd, hmin⟩ :=
    exists_shortest H hP hΦ hΦe hℓ hℓe hu hv hb hb' e e' hbad
  have hM := H.M_pos
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA _ ha _ ha)
  have hRn : ‖(R : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hR0]
  have hRpos : 0 < R := by
    rcases eq_or_lt_of_le hR0 with h | h
    · exfalso; rw [← h] at eR hbad'
      have h1 : a = a' := H.gi (mem_closedBall_zero_iff.2 (Sh_norm hM ha).1) (mem_closedBall_zero_iff.2 (Sh_norm hM ha').1)
        (by rw [← e0, ← eR]; simp)
      exact hbad' (by simp [h1])
    · exact h
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * R‖ < 1 := fun t ht => (ray_in hR0 hR1 ht).2
  have hzb : MapsTo (fun t : ℝ => (t : ℂ) * R) (Icc 0 1) (ball (0 : ℂ) 1) := fun t ht => mem_ball1.2 (hz t ht)
  -- lengths along the radius
  have hadd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → dd ((s : ℂ) * R) ((t : ℂ) * R) = dd 0 ((t : ℂ) * R) - dd 0 ((s : ℂ) * R) :=
    fun s hs t ht hst => by
      have h1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x * R ∧ x * R < 1 := fun x hx =>
        ⟨mul_nonneg hx.1 hR0, by have := ray_in hR0 hR1 hx; rw [← this.1]; exact this.2⟩
      have := dd_real (s := s * R) (t := t * R) (h1 s hs).1 (by gcongr) (h1 t ht).2
      push_cast at this; linarith
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → 0 < dd ((s : ℂ) * R) ((t : ℂ) * R) := fun s hs t ht hst => by
    refine lt_of_le_of_ne (dd_nonneg (hz s hs) (hz t ht)) fun h0 => ?_
    have h1 := dd_eq_zero (hz s hs) (hz t ht) h0.ge
    have h2 : (s : ℂ) = t := mul_right_cancel₀ (by exact_mod_cast hRpos.ne') h1
    exact hst.ne (by exact_mod_cast h2)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the path
  set J₁ : ℝ → ℂ := fun t => Q (t * R) with hJ₁
  have hJ₁c : ContinuousOn J₁ (Icc 0 1) := hQ.diff.continuousOn.comp (by fun_prop) hzb
  have hJ₁0 : J₁ 0 = g a := by simp [hJ₁, e0]
  have hJ₁1 : J₁ 1 = g a' := by simp [hJ₁, eR]
  have hΘc : ContinuousOn (fun t : ℝ => Θ (t * R)) (Icc 0 1) := hΘ.comp (by fun_prop) hzb
  -- the image under `q`
  have hUX := H.univ Q hQ
  have hqw : ∀ z : ℂ, ‖z‖ < 1 → q.eval (Q z) ≠ w := fun z hz h => H.wX (h ▸ hUX.maps (mem_ball1.2 hz))
  obtain ⟨Ψ, hΨd, hΨe⟩ := exists_logP hUX H.wX
  have hΨc : ContinuousOn (fun t : ℝ => Ψ (t * R)) (Icc 0 1) :=
    ContinuousOn.comp (fun z hz => (hΨd z (mem_ball1.1 hz)).continuousAt.continuousWithinAt) (by fun_prop) hzb
  have haS : a ^ M ∈ S₀ := ha
  have haS' : a' ^ M ∈ S₀ := ha'
  have hgrow : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ψ (t * R) - Ψ 0‖ ≤ 16 / r * Real.exp S := fun t ht => by
    have h1 := log_growth hUX hr0 hr1 (hinj _ haS _ hUX (by simp only [e0]; exact H.gq a (Sh_norm hM ha).1)) H.wX hΨd (hz t ht)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← exp_dd_zero (hz t ht), Real.exp_le_exp]
    have h2 := hadd t ht 1 h11 ht.2
    have h3 := dd_nonneg (hz t ht) (hz 1 h11)
    simp only [ofReal_one, one_mul] at h2 h3
    linarith
  have hexp : 0 < 16 / r * Real.exp S := by positivity
  have h32 : 32 / r * Real.exp S = 16 / r * Real.exp S + 16 / r * Real.exp S := by ring
  by_cases hsimple : InjOn J₁ (Icc 0 1)
  · -- a simple arc; it meets `Σ_h` only at its ends
    have hint : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Sh M, J₁ t ≠ g c := fun t ht c hc h => by
      have ht' := Ioo_subset_Icc_self ht
      have k1 := hadd t ht' 1 h11 ht'.2
      have k2 := hlt t ht' 1 h11 ht.2
      have k3 := hlt 0 h01 t ht' ht.1
      simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at k1 k2 k3
      by_cases h1 : Θ (t * R) - Θ 0 = ℓ c - ℓ a
      · have := hmin (t * R) R c a' (hz t ht') hRn hc ha' h eR fun h2 => hbad' (by linear_combination h1 + h2)
        linarith
      · have := hmin 0 (t * R) a c (by simp) (hz t ht') ha hc e0 h h1
        linarith
    set In : Set ℂ := {c | ‖c‖ ^ M < 1 / 2} with hIn
    have hInb : ∀ c ∈ In, ‖c‖ < 1 := fun c hc => by
      by_contra! h; have := one_le_pow₀ (n := M) h; have : ‖c‖ ^ M < 1 / 2 := hc; linarith
    have hInb' : ∀ c : ℂ, ‖c‖ ^ M ≤ 1 / 2 → ‖c‖ < 1 := fun c hc => by
      by_contra! h; have := one_le_pow₀ (n := M) h; linarith
    have hInS : ∀ c : ℂ, ‖c‖ ^ M ≤ 1 / 2 → c ∉ In → c ∈ Sh M := fun c h1 h2 => by
      left; rw [norm_pow]; exact le_antisymm h1 (not_lt.1 h2)
    by_cases hin : ∃ t ∈ Ioo (0 : ℝ) 1, J₁ t ∈ g '' In
    · -- the arc lies inside the circle
      obtain ⟨t₀, ht₀, hJt₀⟩ := hin
      have hInc : IsClosed {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
      have hKc : IsCompact {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hInc
        fun c hc => mem_closedBall_zero_iff.2 (hInb' c hc).le
      have hKs : {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} ⊆ closedBall 0 1 := fun c hc => mem_closedBall_zero_iff.2 (hInb' c hc).le
      have hgK : IsClosed (g '' {c : ℂ | ‖c‖ ^ M ≤ 1 / 2}) := (hKc.image_of_continuousOn (H.gc.mono hKs)).isClosed
      have hIno : IsOpen In := isOpen_lt (by fun_prop) continuous_const
      have hgo : IsOpen (g '' In) := by
        have hgi := H.gi.mono (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
        have := H.gd.analyticOnNhd isOpen_ball
        rcases this.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h
        · exfalso
          have k := hgi (mem_ball_self one_pos) (mem_ball1.2 (by norm_num : ‖(1 / 2 : ℂ)‖ < 1))
            ((hc _ (mem_ball_self one_pos)).trans (hc _ (mem_ball1.2 (by norm_num))).symm)
          norm_num at k
        · exact h In (fun c hc => mem_ball1.2 (hInb c hc)) hIno
      -- stays inside
      have hstay : ∀ t ∈ Ioo (0 : ℝ) 1, J₁ t ∈ g '' In := by
        have hpre : IsPreconnected (J₁ '' Ioo 0 1) := isPreconnected_Ioo.image _ (hJ₁c.mono Ioo_subset_Icc_self)
        have hle : In ⊆ {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} := fun c hc => le_of_lt (show ‖c‖ ^ M < 1 / 2 from hc)
        have hsub := hpre.subset_left_of_subset_union hgo hgK.isOpen_compl
          (disjoint_left.2 fun y hy hy' => hy' (image_mono hle hy))
          (by rintro _ ⟨t, ht, rfl⟩
              by_cases h : J₁ t ∈ g '' {c : ℂ | ‖c‖ ^ M ≤ 1 / 2}
              · obtain ⟨c, hc, hct⟩ := h
                left; by_contra h2
                exact hint t ht c (hInS c hc fun h3 => h2 ⟨c, h3, hct⟩) hct.symm
              · exact Or.inr h) ⟨J₁ t₀, mem_image_of_mem J₁ ht₀, hJt₀⟩
        exact fun t ht => hsub ⟨t, ht, rfl⟩
      have hstay' : ∀ t ∈ Icc (0 : ℝ) 1, J₁ t ∈ g '' closedBall 0 1 := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h, hJ₁0]; exact ⟨a, mem_closedBall_zero_iff.2 (Sh_norm hM ha).1, rfl⟩
        rcases eq_or_lt_of_le ht.2 with h' | h'
        · rw [h', hJ₁1]; exact ⟨a', mem_closedBall_zero_iff.2 (Sh_norm hM ha').1, rfl⟩
        obtain ⟨c, hc, hct⟩ := hstay t ⟨h, h'⟩
        exact ⟨c, mem_closedBall_zero_iff.2 (hInb c hc).le, hct⟩
      obtain ⟨s, hs, hsg⟩ := inv_cont (isCompact_closedBall (0 : ℂ) 1) H.gc H.gi
      have hsm : MapsTo (fun t => s (J₁ t)) (Icc 0 1) (closedBall 0 1) := fun t ht => by
        obtain ⟨c, hc, hct⟩ := hstay' t ht
        simp only [← hct, hsg c hc]; exact hc
      have h1 := log_unique isPreconnected_Icc hΘc (L₂ := fun t => ℓ (s (J₁ t))) (hℓ.comp (hs.comp hJ₁c hstay') hsm)
        (fun t ht => by
          obtain ⟨c, hc, hct⟩ := hstay' t ht
          have h2 : s (J₁ t) = c := by rw [← hct, hsg c hc]
          simp only [h2]
          rw [hΘe _ (hz t ht), hℓe _ (mem_closedBall_zero_iff.1 hc), hct]) h01 h11
      simp only [hJ₁0, hJ₁1, hsg a (mem_closedBall_zero_iff.2 (Sh_norm hM ha).1), hsg a' (mem_closedBall_zero_iff.2 (Sh_norm hM ha').1),
        ofReal_one, one_mul, ofReal_zero, zero_mul] at h1
      exact hbad' h1
    · -- close the arc in `D₁`
      push Not at hin
      have haa : a' ≠ a := fun h => by
        have := hsimple h01 h11 (by rw [hJ₁0, hJ₁1, h]); norm_num at this
      obtain ⟨κ, hκc, hκ0, hκ1, hκi, hκr⟩ := exists_closing (Sh_norm hM ha).2 (Sh_norm hM ha').2 haa.symm
      have hκS : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ Sh M ∨ κ t ∈ In := fun t ht => by
        obtain ⟨x, hx, h | h⟩ := hκr t ht
        · rw [h]; exact radius_Sh ha hx
        · rw [h]; exact radius_Sh ha' hx
      have hκb : MapsTo κ (Icc 0 1) (closedBall 0 1) := fun t ht => mem_closedBall_zero_iff.2 (by
        rcases hκS t ht with h | h
        · exact (Sh_norm hM h).1
        · exact (hInb _ h).le)
      have hκb' : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1 := fun t ht => mem_closedBall_zero_iff.1 (hκb ht)
      have hκM : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t ^ M‖ ≤ 1 := fun t ht => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hκb' t ht)
      set J₂ : ℝ → ℂ := fun t => g (κ t)
      have hJ₂c : ContinuousOn J₂ (Icc 0 1) := H.gc.comp hκc.continuousOn hκb
      have hj1 : J₁ 1 = J₂ 0 := by rw [hJ₁1]; simp only [J₂, hκ0]
      have hj2 : J₂ 1 = J₁ 0 := by rw [hJ₁0]; simp only [J₂, hκ1]
      have hLc : ContinuousOn (fun t => ℓ (κ t) + (Θ R - ℓ a')) (Icc 0 1) := (hℓ.comp hκc.continuousOn hκb).add continuousOn_const
      have hκMc : MapsTo (fun t => κ t ^ M) (Icc 0 1) (closedBall 0 1) := fun t ht => mem_closedBall_zero_iff.2 (hκM t ht)
      have hEa : exp (Θ R - ℓ a') = 1 := by
        rw [exp_sub, hΘe _ hRn, hℓe _ (Sh_norm hM ha').1, eR, div_self (sub_ne_zero.2 (H.gw _ (Sh_norm hM ha').1))]
      have hEb : exp (Ψ R - ℓ (a' ^ M)) = 1 := by
        have h1 : ‖a' ^ M‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Sh_norm hM ha').1
        rw [exp_sub, hΨe _ hRn, hℓe _ h1, eR, H.gq _ (Sh_norm hM ha').1, div_self (sub_ne_zero.2 (H.gw _ h1))]
      have hw1 := wind_eq (J := cat J₁ J₂) (q := w) (cat_cont hΘc hLc (by simp [hκ0]))
        (cat_exp (f := fun z => z - w) (fun t ht => hΘe _ (hz t ht)) fun t ht => by
          rw [exp_add, hEa, mul_one, hℓe _ (hκb' t ht)])
      rw [cat_one, cat_zero, hκ1] at hw1
      refine jordan_contra (J := cat J₁ J₂) H.ne H.mult hM (cat_cont hJ₁c hJ₂c hj1) (by rw [cat_zero, cat_one, hj2])
        (cat_inj hsimple (fun s hs t ht hst => hκi hs ht (H.gi (hκb hs) (hκb ht) hst)) hj1 hj2 fun s hs t ht h => ?_)
        (cat_forall (p := fun _ z => q.eval z ≠ w) (fun t ht => hqw _ (hz t ht)) fun t ht => ?_) (fun h0 => ?_)
        (Ψ := cat (fun t => Ψ (t * R)) fun t => ℓ (κ t ^ M) + (Ψ R - ℓ (a' ^ M)))
        (cat_cont hΨc ((hℓ.comp (by fun_prop) hκMc).add continuousOn_const) (by simp [hκ0]))
        (cat_exp (f := fun z => q.eval z - w) (fun t ht => hΨe _ (hz t ht)) fun t ht => ?_) ?_
      · rcases hκS t ht with h1 | h1
        · exact hint s hs _ h1 h
        · exact hin s hs ⟨_, h1, h.symm⟩
      · simp only [J₂]; rw [H.gq _ (hκb' t ht)]; exact H.gw _ (hκM t ht)
      · rw [h0, mul_zero] at hw1
        simp only [ofReal_zero, zero_mul] at hw1
        exact hbad' (by linear_combination hw1)
      · rw [exp_add, hEb, mul_one, hℓe _ (hκM t ht)]; simp only [J₂]; rw [H.gq _ (hκb' t ht)]
      · rw [cat_one, cat_zero, hκ1]
        have h1 := hgrow 1 h11
        simp only [ofReal_one, one_mul] at h1
        have h2 := hA _ haS' _ haS
        have h3 : ℓ (a ^ M) + (Ψ R - ℓ (a' ^ M)) - Ψ ((0 : ℝ) * R) = (ℓ (a ^ M) - ℓ (a' ^ M)) + (Ψ R - Ψ 0) := by simp; ring
        rw [h3]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        linarith
  · -- a repetition
    obtain ⟨s, t, hs0, hst, ht1, hrep, hloop⟩ := exists_simple_loop hJ₁c (fun t ht => by
      obtain ⟨V, hVo, hzV, hVi⟩ := hQ.inj_near (hz t ht)
      refine ⟨(fun t : ℝ => (t : ℂ) * R) ⁻¹' V, hVo.preimage (by fun_prop), hzV, fun x hx y hy hxy => ?_⟩
      have h1 := hVi hx.1 hy.1 hxy
      have h2 : (x : ℂ) = y := mul_right_cancel₀ (by exact_mod_cast hRpos.ne') h1
      exact_mod_cast h2) hsimple
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
    by_cases hwz : Θ (t * R) = Θ (s * R)
    · -- remove the loop
      obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hQ hQ (hz t ht) (hz s hs) hrep
      have hγR := mem_ball1.1 (k2 (mem_ball1.2 hRn))
      have h1 : Θ (γ R) - Θ (γ (t * R)) = Θ R - Θ (t * R) :=
        log_unique (S := ball (0 : ℂ) 1) (convex_ball _ _).isPreconnected (L₁ := fun z => Θ (γ z)) (hΘ.comp k1.continuousOn k2) hΘ
          (fun z hz => by rw [hΘe _ (mem_ball1.1 (k2 hz)), hΘe _ (mem_ball1.1 hz), k3 z (mem_ball1.1 hz)])
          (mem_ball1.2 (hz t ht)) (mem_ball1.2 hRn)
      rw [k4, hwz] at h1
      have h2 := hmin 0 (γ R) a a' (by simp) hγR ha ha' e0 (by rw [k3 _ hRn, eR]) fun h => hbad' (by linear_combination h - h1)
      have h3 := dd_tri (a := 0) (b := (s : ℂ) * R) (c := γ R) (by simp) (hz s hs) hγR
      have h4 := k5 (t * R) R (hz t ht) hRn
      rw [k4] at h4
      have h5 := hadd t ht 1 h11 ht1
      have h6 := hadd s hs t ht hst.le
      have h7 := hlt s hs t ht hst
      simp only [ofReal_one, one_mul] at h5
      linarith
    · -- the loop winds
      set τ : ℝ → ℝ := fun x => s + (t - s) * x
      have hτ : MapsTo τ (Icc 0 1) (Icc 0 1) := fun x hx =>
        ⟨by have := mul_nonneg (sub_nonneg.2 hst.le) hx.1; simp only [τ]; linarith,
          by have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hst.le); simp only [τ]; linarith⟩
      have hτc : ContinuousOn τ (Icc 0 1) := by fun_prop
      have hτ0 : τ 0 = s := by simp [τ]
      have hτ1 : τ 1 = t := by simp [τ]
      have hw1 := wind_eq (J := fun x => J₁ (τ x)) (q := w) (L := fun x => Θ (τ x * R)) (hΘc.comp hτc hτ) fun x hx => hΘe _ (hz _ (hτ hx))
      simp only [hτ0, hτ1] at hw1
      refine jordan_contra (J := fun x => J₁ (τ x)) H.ne H.mult hM (hJ₁c.comp hτc hτ) (by simp only [hτ0, hτ1, hrep])
        (fun x hx y hy hxy => ?_) (fun x hx => hqw _ (hz _ (hτ hx))) (fun h0 => ?_) (Ψ := fun x => Ψ (τ x * R))
        (hΨc.comp hτc hτ) (fun x hx => hΨe _ (hz _ (hτ hx))) ?_
      · have hm : ∀ x ∈ Ico (0 : ℝ) 1, τ x ∈ Ico s t := fun x hx =>
          ⟨by have := mul_nonneg (sub_nonneg.2 hst.le) hx.1; simp only [τ]; linarith,
            by have := mul_lt_mul_of_pos_left hx.2 (sub_pos.2 hst); simp only [τ]; linarith⟩
        have := hloop (hm x hx) (hm y hy) hxy
        simp only [τ] at this
        exact mul_left_cancel₀ (sub_pos.2 hst).ne' (by linarith)
      · rw [h0, mul_zero, sub_eq_zero] at hw1; exact hwz hw1
      · simp only [hτ0, hτ1]
        have h3 : Ψ (t * R) - Ψ (s * R) = (Ψ (t * R) - Ψ 0) - (Ψ (s * R) - Ψ 0) := by ring
        rw [h3]
        refine lt_of_le_of_lt (norm_sub_le _ _) ?_
        linarith [hgrow s hs, hgrow t ht]


end GeneralMultibrot.UnboundedNoWinding
