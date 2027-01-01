/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Port from pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/Annulus.lean sections 18-20:
true cyclic logarithmic ray order yields the actual PLY rotation number. -/
module
public import GeneralMultibrot.UnboundedPLYRayData
public import GeneralMultibrot.UnboundedPLYExterior
public import GeneralMultibrot.ActualArcOrderCore

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.UnboundedPLYRayFan
open GeneralMultibrot.ArcOrder (Arc Dis LogForm IsLog)
open GeneralMultibrot.UnboundedPLYLin GeneralMultibrot.UnboundedPLYBound

/-- The rays `P r`, `r ∈ ℤ`, at a repelling fixed point `z` of `G`, with logarithmic lifts `L r`, numbered upwards; `G` moves the ray `r` to the ray `r + a` and the parameter by `e`. -/
structure RayFan (G : ℂ → ℂ) (z lam : ℂ) (p : ℕ) (a : ℤ) (e : ℝ) (P L : ℤ → ℝ → ℂ) : Prop where
  p_pos : 0 < p
  cop : IsCoprime a (p : ℤ)
  e_pos : 0 < e
  G_an : AnalyticAt ℂ G z
  G_z : G z = z
  G_d : HasDerivAt G lam z
  lam_gt : 1 < ‖lam‖
  cont : ∀ r, Continuous (P r)
  land : ∀ r, Tendsto (P r) atBot (𝓝 z)
  dis : ∀ i j s t, P i s = P j t → (∃ n : ℤ, i = j + p * n) ∧ s = t
  per : ∀ r, P (r + p) = P r
  dyn : ∀ r s, G (P r s) = P (r + a) (s + e)
  far : ∀ s₀ : ℝ, ∀ᶠ u in 𝓝 z, ∀ r s, P r s = u → s < s₀
  arc : ∀ r, Arc (L r)
  L_exp : ∀ r s, exp (L r s) = P r s - z
  L_per : ∀ r s, L (r + p) s = L r s + (2 * π : ℝ) * I
  L_succ : ∀ r, ArcOrder.Below (L r) (L (r + 1))

lemma const_of_exp {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℂ} (hh : ContinuousOn h S) {κ : ℂ} (he : ∀ w ∈ S, exp (h w) = κ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : h x = h y := by
  have := UnboundedPLYLin.lift_sub_log hS (L := h) (v := fun _ => 1) (κ := κ) hh continuousOn_const (fun _ _ => one_mem_slitPlane) (fun w hw => by rw [he w hw, mul_one]) hx hy
  simpa using this

namespace RayFan
variable {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ} (Q : RayFan G z lam p a e P L)
include Q

lemma lam_ne : lam ≠ 0 := norm_pos_iff.1 (one_pos.trans Q.lam_gt)

lemma L_add (r n : ℤ) (s : ℝ) : L (r + p * n) s = L r s + (2 * π * n : ℝ) * I := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show r + (p : ℤ) * (n + 1) = r + p * n + p by ring, Q.L_per, ih]; push_cast; ring
  | pred n ih =>
    have := Q.L_per (r + p * (-n - 1)) s
    rw [show r + (p : ℤ) * (-n - 1) + p = r + p * (-n) by ring, ih] at this
    push_cast at this ⊢; linear_combination -this

lemma L_dis {r r' : ℤ} (h : r ≠ r') : Dis (L r) (L r') := fun s t e => by
  have h1 := congrArg exp e
  rw [Q.L_exp, Q.L_exp, sub_left_inj] at h1
  obtain ⟨⟨n, hn⟩, rfl⟩ := Q.dis _ _ _ _ h1
  rw [hn, Q.L_add] at e
  have h2 := congrArg Complex.im e
  simp [Real.pi_ne_zero] at h2
  exact h (by rw [hn, h2]; simp)

lemma L_lt {r r' : ℤ} (h : r < r') : ArcOrder.Below (L r) (L r') := by
  have : ∀ n : ℕ, ArcOrder.Below (L r) (L (r + 1 + n)) := fun n => by
    induction n with
    | zero => simpa using Q.L_succ r
    | succ n ih =>
      have h1 := Q.L_succ (r + 1 + n)
      rw [show r + 1 + (n : ℤ) + 1 = r + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      exact ih.trans (Q.arc _) (Q.arc _) (Q.arc _) (Q.L_dis (by omega)) (Q.L_dis (by push_cast; omega)) h1
  have h1 := this (r' - r - 1).toNat
  rwa [Int.toNat_of_nonneg (by omega), show r + 1 + (r' - r - 1) = r' by ring] at h1

lemma lt_of_L {r r' : ℤ} (h : ArcOrder.Below (L r) (L r')) (hne : r ≠ r') : r < r' := by
  by_contra h1
  exact h.not (Q.arc _) (Q.arc _) (Q.L_dis hne) (Q.L_lt (by omega))

/-- **`G` shifts the lifts of all rays by the same number of places** ("a local homeomorphism that preserves orientation acts on the rays as a rotation"). -/
lemma shift : ∃ (ρ : ℝ) (H : ℂ → ℂ) (n : ℤ), LogForm G z z ρ H ∧ ∀ r, ∀ᶠ s in atBot, H (L r s) = L (r + a + p * n) (s + e) := by
  obtain ⟨ρ, H, hG⟩ := ArcOrder.exists_logForm Q.G_an Q.G_z Q.G_d Q.lam_ne
  have h1 : ∀ r, ∃ n : ℤ, ∀ᶠ s in atBot, H (L r s) = L (r + a + p * n) (s + e) := fun r => by
    obtain ⟨n, hn⟩ := hG.adjust (Q.arc r) (g' := fun s => L (r + a) (s + e)) ((Q.arc _).shift e).cont fun s => by
      rw [Q.L_exp, Q.L_exp, ← Q.dyn, add_sub_cancel]
    exact ⟨n, hn.mono fun s hs => by rw [hs, Q.L_add]⟩
  choose n hn using h1
  set q : ℤ → ℤ := fun r => r + a + p * n r with hq
  have hmono : ∀ r r', r < r' → q r < q r' := fun r r' h => by
    have hne : q r ≠ q r' := fun h2 => by
      obtain ⟨T, hT⟩ := eventually_atBot.1 ((hn r).and ((hn r').and (((Q.arc r).bot.eventually_lt_atBot ρ).and ((Q.arc r').bot.eventually_lt_atBot ρ))))
      obtain ⟨c1, c2, c3, c4⟩ := hT T le_rfl
      have c5 := hG.near _ _ c3 c4
      have c6 : r + a + p * n r = r' + a + p * n r' := h2
      rw [c1, c2, c6, sub_self, zero_sub, norm_neg] at c5
      have c7 : 0 < ‖L r T - L r' T‖ := norm_pos_iff.2 (sub_ne_zero.2 (Q.L_dis h.ne T T))
      linarith
    refine Q.lt_of_L (ArcOrder.below_shift (a := e) (b := e) ?_) hne
    exact (Q.L_lt h).map (Q.arc _) (Q.arc _) ((Q.arc _).shift e) ((Q.arc _).shift e) (Q.L_dis h.ne) hG.near
      ((hn r).mono fun s hs => hs.symm) ((hn r').mono fun s hs => hs.symm)
  have hper : ∀ r, q (r + p) = q r + p := fun r => by
    by_contra hne
    obtain ⟨s, c1, c2⟩ := ((hn r).and (hn (r + p))).exists
    have c3 := hG.add (L r s) 1
    rw [c1, ← Q.L_add, mul_one, c2, ← Q.L_add, mul_one] at c3
    exact Q.L_dis hne _ _ c3
  have hge : ∀ (r : ℤ) (m : ℕ), q r + m ≤ q (r + m) := fun r m => by
    induction m with
    | zero => simp
    | succ m ih => have := hmono (r + m) (r + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega); push_cast at this ⊢; omega
  have hsucc : ∀ r, q (r + 1) = q r + 1 := fun r => by
    have h1 := hmono r (r + 1) (by omega)
    have hk := Q.p_pos
    have h2 := hge (r + 1) (p - 1)
    rw [show r + 1 + ((p - 1 : ℕ) : ℤ) = r + p by omega, hper] at h2
    omega
  have hn1 : ∀ r, n (r + 1) = n r := fun r => by
    have h1 := hsucc r
    simp only [hq] at h1
    have h2 : (p : ℤ) * (n (r + 1) - n r) = 0 := by linear_combination h1
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast Q.p_pos.ne'
    have := (mul_eq_zero.1 h2).resolve_left hp
    omega
  have hn0 : ∀ r, n r = n 0 := fun r => by
    induction r using Int.induction_on with
    | zero => rfl
    | succ r ih => rw [hn1, ih]
    | pred r ih => rw [← ih, ← hn1 (-r - 1), sub_add_cancel]
  exact ⟨ρ, H, n 0, hG, fun r => by rw [← hn0 r]; exact hn r⟩

/-- In a linearizing coordinate `ψ` the lifts of the rays are moved by one and the same translation `Λ`. -/
lemma linear {ψ : ℂ → ℂ} {δ : ℂ} (h1 : AnalyticAt ℂ ψ z) (h2 : ψ z = 0) (h3 : HasDerivAt ψ δ z) (h3' : δ ≠ 0) (h4 : ∀ᶠ u in 𝓝 z, ψ (G u) = lam * ψ u) :
    ∃ (R : ℝ) (H : ℂ → ℂ) (Λ : ℂ), LogForm ψ z 0 R H ∧ exp Λ = lam ∧ ∀ r, ∀ᶠ s in atBot, H (L (r + a) (s + e)) = H (L r s) + Λ := by
  obtain ⟨R, H, hH⟩ := ArcOrder.exists_logForm h1 h2 h3 h3'
  obtain ⟨ρ, J, n, hJ, hn⟩ := Q.shift
  -- a half-plane on which everything is defined
  have hG0 : Tendsto (fun w : ℂ => G (z + exp w) - z) (comap re atBot) (𝓝 0) := by
    have t1 : Tendsto (fun w : ℂ => exp w) (comap re atBot) (𝓝 0) := tendsto_exp_comap_re_atBot
    have t2 : Tendsto (fun w : ℂ => z + exp w) (comap re atBot) (𝓝 z) := by simpa using t1.const_add z
    have t3 := (Q.G_an.continuousAt.tendsto.comp t2).sub_const z
    rwa [Q.G_z, sub_self] at t3
  have hz : Tendsto (fun w : ℂ => z + exp w) (comap re atBot) (𝓝 z) := by simpa using tendsto_exp_comap_re_atBot.const_add z
  have ev : ∀ᶠ w in comap re atBot, w.re < ρ ∧ w.re < R ∧ ‖G (z + exp w) - z‖ < Real.exp R ∧ ψ (G (z + exp w)) = lam * ψ (z + exp w) := by
    refine (tendsto_comap.eventually_lt_atBot ρ).and ((tendsto_comap.eventually_lt_atBot R).and (Eventually.and ?_ (hz.eventually h4)))
    have := hG0.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (Real.exp_pos R)
  obtain ⟨t, ht, hts⟩ := ev.exists_mem
  obtain ⟨t', ht', hts'⟩ := mem_comap.1 ht
  obtain ⟨T, hT⟩ := mem_atBot_sets.1 ht'
  have hS : ∀ w : ℂ, w.re < T → w.re < ρ ∧ w.re < R ∧ (J w).re < R ∧ ψ (G (z + exp w)) = lam * ψ (z + exp w) := fun w hw => by
    obtain ⟨c1, c2, c3, c4⟩ := hts w (hts' (hT w.re hw.le))
    refine ⟨c1, c2, ?_, c4⟩
    rw [← hJ.eq w c1, norm_exp, Real.exp_lt_exp] at c3
    exact c3
  have hconv : IsPreconnected {w : ℂ | w.re < T} := (convex_halfSpace_re_lt T).isPreconnected
  have hc : ContinuousOn (fun w => H (J w) - H w) {w : ℂ | w.re < T} :=
    (hH.cont.comp (hJ.cont.mono fun w hw => (hS w hw).1) fun w hw => (hS w hw).2.2.1).sub (hH.cont.mono fun w hw => (hS w hw).2.1)
  have he : ∀ w ∈ {w : ℂ | w.re < T}, exp (H (J w) - H w) = lam := fun w hw => by
    obtain ⟨c1, c2, c3, c4⟩ := hS w hw
    rw [exp_sub, hH.eq _ c3, hJ.eq _ c1, add_sub_cancel, sub_zero, c4, hH.eq _ c2, sub_zero, mul_div_cancel_right₀]
    intro h0
    have := hH.eq _ c2
    rw [h0, sub_zero] at this
    exact exp_ne_zero _ this
  have hw0 : ((T - 1 : ℝ) : ℂ) ∈ {w : ℂ | w.re < T} := by
    change ((T - 1 : ℝ) : ℂ).re < T
    rw [ofReal_re]; linarith
  refine ⟨R, H, H (J (T - 1 : ℝ)) - H (T - 1 : ℝ) - (2 * π * n : ℝ) * I, hH, ?_, fun r => ?_⟩
  · rw [exp_sub, he _ hw0, show ((2 * π * n : ℝ) * I : ℂ) = n * (2 * π * I) by push_cast; ring, exp_int_mul_two_pi_mul_I, div_one]
  · filter_upwards [hn r, (Q.arc r).bot.eventually_lt_atBot T] with s hs hsT
    have c1 := const_of_exp hconv hc he hsT hw0
    rw [hs, Q.L_add, hH.add] at c1
    rw [← c1]; ring

end RayFan

/-- a curve on a left half-line that is shifted by a period extends to the line -/
lemma ext_arc {g : ℝ → ℂ} {E S : ℝ} {ν : ℂ} (hE : 0 < E) (hg : ContinuousOn g (Iic S)) (h : ∀ s, s + E ≤ S → g (s + E) = g s + ν) :
    ∃ T : ℝ → ℂ, Continuous T ∧ (∀ s ≤ S, T s = g s) ∧ ∀ s, ∀ k : ℕ, T (s - k * E) = T s - k * ν := by
  set κ : ℝ → ℕ := fun s => ⌈(s - S) / E⌉₊ with hκ
  have hκS : ∀ s, s - κ s * E ≤ S := fun s => by
    have := (div_le_iff₀ hE).1 (Nat.le_ceil ((s - S) / E))
    change s - (⌈(s - S) / E⌉₊ : ℝ) * E ≤ S
    linarith
  set T : ℝ → ℂ := fun s => g (s - κ s * E) + κ s * ν with hT
  have step : ∀ s, ∀ k : ℕ, s - k * E ≤ S → ∀ m : ℕ, g (s - (k + m : ℕ) * E) + (k + m : ℕ) * ν = g (s - k * E) + k * ν := fun s k hk m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h (s - (k + (m + 1) : ℕ) * E) (by push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      rw [show s - ((k + (m + 1) : ℕ) : ℝ) * E + E = s - ((k + m : ℕ) : ℝ) * E by push_cast; ring] at h1
      rw [h1] at ih
      rw [← ih]; push_cast; ring
  have key : ∀ s, ∀ k : ℕ, s - k * E ≤ S → T s = g (s - k * E) + k * ν := fun s k hk => by
    rcases le_total k (κ s) with h1 | h1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      simp only [hT]; rw [hm]; exact step s k hk m
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      simp only [hT]; rw [hm]; exact (step s (κ s) (hκS s) m).symm
  refine ⟨T, continuous_iff_continuousAt.2 fun s => ?_, fun s hs => by simpa using key s 0 (by simpa using hs), fun s k => ?_⟩
  · have h1 : ∀ᶠ t in 𝓝 s, T t = g (t - (κ s + 1 : ℕ) * E) + (κ s + 1 : ℕ) * ν := by
      filter_upwards [Iio_mem_nhds (show s < s + E by linarith)] with t ht
      refine key t _ ?_
      have := hκS s
      have : t < s + E := ht
      push_cast; linarith
    refine ContinuousAt.congr ?_ (h1.mono fun _ h => h.symm)
    have h2 : s - (κ s + 1 : ℕ) * E < S := by have := hκS s; push_cast; linarith
    have h3 : ContinuousAt g (s - (κ s + 1 : ℕ) * E) := hg.continuousAt (Iic_mem_nhds h2)
    exact (ContinuousAt.comp (g := g) (f := fun t : ℝ => t - (κ s + 1 : ℕ) * E) h3 (by fun_prop)).add continuousAt_const
  · have h1 : s - (κ s + k : ℕ) * E ≤ S := by have := hκS s; have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); push_cast; nlinarith
    rw [key s _ h1, key (s - k * E) (κ s) (by have := hκS s; have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); nlinarith),
      show s - k * E - κ s * E = s - (κ s + k : ℕ) * E by push_cast; ring]
    push_cast; ring

end GeneralMultibrot.UnboundedPLYRayFan

namespace GeneralMultibrot.UnboundedPLYRayFan
open GeneralMultibrot.UnboundedPLYBound GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.ArcOrder (Arc Dis LogForm IsLog)

/-- **The rays are in counterclockwise order around the landing point**, if they are numbered in the order of their lifts. The rotation number is the shift of the numbers. -/
theorem RayFan.raysCcw {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam : ℂ} {ρ : ℝ → ℂ} {m p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan F^[m] z lam p a e P L) (D : RayData F Θ φ A K U z lam ρ (fun j => range (P j)) m p a) : RaysCcw F m p z lam fun j => range (P j) := by
  obtain ⟨χ, hχ⟩ := D.exists_koenigs
  obtain ⟨d1, d2, -⟩ := D.linear hχ
  obtain ⟨h1, h2, h3, h4⟩ := id hχ
  refine ⟨χ, hχ, ?_⟩
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := exists_local_inverse h1 h2 h3 one_ne_zero
  have tψ := p1.tendsto p2
  have tχ := h1.tendsto h2
  have hl0 := Q.lam_ne
  have hlin : ∀ᶠ u in 𝓝 z, ψ (F^[m] u) = lam * ψ u := by
    have tl : Tendsto (fun u => lam * ψ u) (𝓝 z) (𝓝 0) := by simpa using tψ.const_mul lam
    filter_upwards [p5, tψ.eventually h4, tl.eventually p4] with u a1 a2 a3
    rw [a1] at a2
    rw [a2, a3]
  obtain ⟨R, H, Λ, hH, hΛ, hs⟩ := Q.linear p1 p2 p3 (inv_ne_zero one_ne_zero) hlin
  set κ : ℂ := lam ^ p with hκ
  have hκ1 : 1 < ‖κ‖ := by rw [hκ, norm_pow]; exact one_lt_pow₀ Q.lam_gt Q.p_pos.ne'
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (one_pos.trans hκ1)
  have hκi : ‖κ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hκ1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Q.p_pos
  set E : ℝ := p * e with hE
  have hE0 : 0 < E := mul_pos hp0 Q.e_pos
  set ν : ℂ := p * Λ - 2 * π * I * a with hν
  have hexpν : exp ν = κ := by
    rw [hν, exp_sub, exp_nat_mul, hΛ, show (2 * π * I * a : ℂ) = a * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, div_one]
  have hνre : 0 < ν.re := by
    have := congrArg norm hexpν
    rw [norm_exp] at this
    exact Real.one_lt_exp_iff.1 (this ▸ hκ1)
  -- `p` steps
  have hiter : ∀ k : ℕ, ∀ᶠ s in atBot, H (L (k * a) (s + k * e)) = H (L 0 s) + k * Λ := fun k => by
    induction k with
    | zero => exact Eventually.of_forall fun s => by simp
    | succ k ih =>
      have t : Tendsto (fun s : ℝ => s + k * e) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
      filter_upwards [ih, t.eventually (hs (k * a))] with s b1 b2
      rw [b1] at b2
      rw [show ((k + 1 : ℕ) : ℤ) * a = k * a + a by push_cast; ring, show s + ((k + 1 : ℕ) : ℝ) * e = s + k * e + e by push_cast; ring, b2]
      push_cast; ring
  have hper : ∀ᶠ s in atBot, H (L 0 (s + E)) = H (L 0 s) + ν := by
    filter_upwards [hiter p] with s b1
    have b2 := Q.L_add 0 a (s + E)
    rw [zero_add] at b2
    rw [← hE, b2, hH.add] at b1
    rw [hν]; push_cast at b1 ⊢; linear_combination b1
  -- one curve on the line
  obtain ⟨S, hS⟩ := eventually_atBot.1 (hper.and ((Q.arc 0).bot.eventually_lt_atBot R))
  obtain ⟨T, hTc, hTS, hTk⟩ := ext_arc (g := fun s => H (L 0 s)) (S := S) hE0
    (hH.cont.comp (Q.arc 0).cont.continuousOn fun s hs => (hS s hs).2) fun s hs => (hS s (by linarith)).1
  have hTψ : ∀ s ≤ S, exp (T s) = ψ (P 0 s) := fun s hs => by
    rw [hTS s hs, hH.eq _ (hS s hs).2, Q.L_exp, add_sub_cancel, sub_zero]
  have hTexp : ∀ s, ∀ k : ℕ, exp (T (s - k * E)) = κ⁻¹ ^ k * exp (T s) := fun s k => by
    rw [hTk, exp_sub, exp_nat_mul, hexpν, inv_pow]; field_simp
  have hback : ∀ s, Tendsto (fun k : ℕ => s - k * E) atTop atBot := fun s => by
    have : Tendsto (fun k : ℕ => (k : ℝ) * E) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hE0
    exact tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp this)
  -- the parametrization
  have hPer : Per (fun t => T (-t * E)) ν := ⟨hTc.comp (by fun_prop), hνre, fun t => by
    have := hTk (-t * E) 1
    rw [Nat.cast_one, one_mul, Nat.cast_one, one_mul] at this
    rw [← this]; congr 1; ring⟩
  have hinj : Function.Injective fun t => exp (T (-t * E)) := fun t t' he => by
    have he : exp (T (-t * E)) = exp (T (-t' * E)) := he
    have ev : ∀ s, ∀ᶠ k : ℕ in atTop, s - k * E ≤ S ∧ χ (ψ (P 0 (s - k * E))) = P 0 (s - k * E) := fun s =>
      ((hback s).eventually_le_atBot S).and ((((Q.land 0).comp (hback s)).eventually p5))
    obtain ⟨k, ⟨b1, b2⟩, b3, b4⟩ := ((ev (-t * E)).and (ev (-t' * E))).exists
    have b5 : exp (T (-t * E - k * E)) = exp (T (-t' * E - k * E)) := by rw [hTexp, hTexp, he]
    rw [hTψ _ b1, hTψ _ b3] at b5
    rw [b5, b4] at b2
    have b6 := (Q.dis _ _ _ _ b2).2
    have b7 : (t - t') * E = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 b7).resolve_right hE0.ne')
  have hrange : linRay χ κ (range (P 0)) = range fun t => exp (T (-t * E)) := by
    ext v
    constructor
    · intro hv
      have hv : ∀ᶠ k : ℕ in atTop, χ (κ⁻¹ ^ k * v) ∈ range (P 0) := hv
      have t0 : Tendsto (fun k : ℕ => κ⁻¹ ^ k * v) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκi).mul_const v
      obtain ⟨k, ⟨s, b1⟩, b2, b3⟩ := (hv.and ((t0.eventually p4).and ((tχ.comp t0).eventually (Q.far S)))).exists
      have b4 := b3 0 s b1
      rw [← b1, ← hTψ s b4.le] at b2
      have b5 := hTexp (s + k * E) k
      rw [add_sub_cancel_right, b2] at b5
      have b6 : v = exp (T (s + k * E)) := mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero hκ0)) b5
      refine ⟨-(s + k * E) / E, ?_⟩
      simp only
      rw [b6]; congr 2; field_simp
    · rintro ⟨t, rfl⟩
      change ∀ᶠ k : ℕ in atTop, χ (κ⁻¹ ^ k * exp (T (-t * E))) ∈ range (P 0)
      filter_upwards [(hback (-t * E)).eventually_le_atBot S, ((Q.land 0).comp (hback (-t * E))).eventually p5] with k b1 b2
      simp only [Function.comp] at b2
      rw [← hTexp, hTψ _ b1, b2]
      exact ⟨_, rfl⟩
  obtain ⟨a', u, k, c1, c2, c3, c4, c5⟩ := exists_ccw Q.p_pos Q.cop d1 hl0 d2 hPer hinj hrange hexpν
  -- `u ≡ 1`
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Λ = log lam + q * (2 * π * I) := exp_eq_exp_iff_exists_int.1 (by rw [hΛ, exp_log hl0])
  have c6 : (a' : ℂ) = a + p * (k - q) := by
    have h5 : (2 * π * I : ℂ) * (a' - (a + p * (k - q))) = 0 := by rw [hν, hq] at c5; linear_combination c5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left two_pi_I_ne_zero)
  have c7 : a' = a + p * (k - q) := by exact_mod_cast c6
  have c8 : (p : ℤ) ∣ u - 1 := by
    refine (Q.cop.symm).dvd_of_dvd_mul_right (?_ : (p : ℤ) ∣ (u - 1) * a)
    obtain ⟨r, hr⟩ := c3
    exact ⟨r - u * (k - q), by rw [c7] at hr; linear_combination hr⟩
  obtain ⟨r, hr⟩ := c8
  have hP : ∀ n j : ℤ, P (j + p * n) = P j := fun n j => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [show j + (p : ℤ) * (n + 1) = j + p * n + p by ring, Q.per, ih]
    | pred n ih => rw [← ih, ← Q.per (j + p * (-n - 1))]; congr 1; ring
  have c9 : (fun j => linRay χ κ (range (P (u * j)))) = fun j => linRay χ κ (range (P j)) := funext fun j => by
    rw [show u * j = j + p * (r * j) by linear_combination j * hr, hP]
  rwa [c9] at c4

end GeneralMultibrot.UnboundedPLYRayFan

namespace GeneralMultibrot.UnboundedPLYRayFan
open GeneralMultibrot.UnboundedPLYBound GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYHarnack
open GeneralMultibrot.ArcOrder (Arc Dis LogForm IsLog)
variable {F φ Θ A B : ℂ→ℂ} {K D D' : Set ℂ} {ρ c' : ℝ} {d : ℕ}

lemma RayFan.perm {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ} (Q : RayFan G z lam p a e P L) (j : ℤ) :
    ∀ᶠ u in 𝓝 z, (u ∈ range (P j) ↔ G u ∈ range (P (j + a))) := by
  obtain ⟨g, -, -, -, h1, -⟩ := exists_local_inverse Q.G_an Q.G_z Q.G_d Q.lam_ne
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((Q.land j).eventually h1)
  have t : Tendsto G (𝓝 z) (𝓝 z) := by have := Q.G_an.continuousAt.tendsto; rwa [Q.G_z] at this
  filter_upwards [h1, t.eventually (Q.far (S + e))] with u hu hf
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s + e, (Q.dyn _ _).symm⟩
  · rintro ⟨s, hs⟩
    have h2 := hf _ _ hs
    refine ⟨s - e, ?_⟩
    have h3 : G (P j (s - e)) = G u := by rw [Q.dyn, sub_add_cancel, hs]
    rw [← hS (s - e) (by linarith), h3, hu]

lemma RayFan.iter {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ} (Q : RayFan G z lam p a e P L) (k : ℕ) (r : ℤ) (s : ℝ) :
    G^[k] (P r s) = P (r + k * a) (s + k * e) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Q.dyn]; congr 1 <;> push_cast <;> ring

lemma RayFan.per_int {G : ℂ → ℂ} {z lam : ℂ} {p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ} (Q : RayFan G z lam p a e P L) (n j : ℤ) : P (j + p * n) = P j := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show j + (p : ℤ) * (n + 1) = j + p * n + p by ring, Q.per, ih]
  | pred n ih => rw [← ih, ← Q.per (j + p * (-n - 1))]; congr 1; ring

variable {F φ Θ A B : ℂ → ℂ} {K D D' : Set ℂ} {ρ c' : ℝ} {d : ℕ}

/-- **The hypotheses of Proposition 3.7** for the return map `F`, its exterior map and circle map, and a fan of rays at a fixed point of `F^m` in `K`. -/
theorem rayData {deg : ℕ} (Y : Dyn deg F K D D') (X : Ext K φ Θ) (C : Circ F K φ Θ A B ρ c' d) (hs : Wn K Θ ρ ⊆ D') {z lam : ℂ} {m p : ℕ} {a : ℤ} {e : ℝ} {P L : ℤ → ℝ → ℂ}
    (Q : RayFan F^[m] z lam p a e P L) (hzK : z ∈ K) (hout : ∀ s, P 0 s ∉ K) :
    RayData F Θ φ A K (Wn K Θ ρ) z lam (fun t => P 0 (-t * (p * e))) (fun j => range (P j)) m p a := by
  have hE : 0 < p * e := mul_pos (by exact_mod_cast Q.p_pos) Q.e_pos
  exact {
    F_diff := Y.F_diff
    U_open := X.isOpen_Wn C.ρ_pos
    K_sub := sub_Wn _
    K_inv := Y.K_inv
    K_back := fun u hu h => Y.K_back u (hs hu) h
    φ_diff := X.φ_diff
    φ_notMem := X.φ_notMem
    φ_bdd := by
      obtain ⟨B', hB'⟩ := X.toExteriorPair.phi_bdd 2
      exact ⟨B', fun w h1 h2 => hB' w h1 h2⟩
    φ_inf := X.toExteriorPair.phi_far
    Θ_norm := X.Θ_norm
    Θ_φ := X.Θ_φ
    φ_Θ := X.φ_Θ
    conj := fun u hu => by
      obtain ⟨ζ, h1, h2, h3⟩ := X.exists_log_coord hu.2
      have h4 : ζ.re < ρ := by rw [← X.mem_Wn h1, h2]; exact hu.1
      rw [← h3, C.A_exp ζ (by rw [abs_of_pos h1]; exact h4), C.exp_B ζ ⟨h1, h4⟩, h2]
    A_an := fun w hw => C.A_an hw
    A_circle := fun w hw => C.A_circle hw
    A_exp := C.expands X Y hs
    z_mem := hzK
    z_fix := Q.G_z
    z_deriv := Q.G_d
    lam_gt := Q.lam_gt
    p_pos := Q.p_pos
    coprime := Q.cop
    R_per := fun j => by simp only [Q.per]
    R_disj := fun i j hij => by
      rw [Set.disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, h⟩
      obtain ⟨⟨n, hn⟩, -⟩ := Q.dis _ _ _ _ h.symm
      exact hij ⟨n, by rw [hn]; ring⟩
    R_perm := Q.perm
    ρ_cont := ((Q.cont 0).comp (by fun_prop)).continuousOn
    ρ_inj := fun t _ t' _ h => by
      have h1 := (Q.dis _ _ _ _ h).2
      have h2 := mul_right_cancel₀ hE.ne' h1
      exact neg_injective h2
    ρ_out := fun t _ => hout _
    ρ_ray := fun t _ => ⟨_, rfl⟩
    ρ_dyn := fun t _ => by
      rw [Function.iterate_mul, Q.iter, zero_add, show (p : ℤ) * a = 0 + p * a by ring, Q.per_int]
      congr 1; ring
    ρ_land := (Q.land 0).comp ((tendsto_neg_atTop_atBot).atBot_mul_const hE)
    ρ_germ := fun T => by
      filter_upwards [Q.far (-T * (p * e))] with u hu
      rintro ⟨s, h⟩
      have h1 := hu 0 s h
      refine ⟨-s / (p * e), ?_, ?_⟩
      · change T ≤ _
        rw [le_div_iff₀ hE]; linarith
      · rw [← h, neg_div, neg_neg, div_mul_cancel₀ _ hE.ne'] }

end GeneralMultibrot.UnboundedPLYRayFan
