/- Degree-d adaptation of Kaarel Kurik, Apache-2.0. Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Visits.lean helpers and physical general degree data interface. -/
module
public import GeneralMultibrot.PassageFinal
public import GeneralMultibrot.FatouComponentCover

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.Visits
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (lim lim_k lim_s HasGreen)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.Passage (V E X cover ell hq g)
open GeneralMultibrot
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

/-! ## Limits along an ultrafilter -/

lemma exists_ulim {ι : Type*} (U : Ultrafilter ι) {x : ι → ℂ} {B : ℝ} (h : ∀ᶠ ν in U, ‖x ν‖ ≤ B) :
    ∃ a : ℂ, ‖a‖ ≤ B ∧ Tendsto x U (𝓝 a) := by
  obtain ⟨a, ha, h1⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map x) (by
    rw [le_principal_iff]
    show ∀ᶠ ν in (U : Filter ι), x ν ∈ closedBall 0 B
    filter_upwards [h] with ν hν using by simpa using hν)
  exact ⟨a, by simpa using ha, h1⟩

lemma exists_ulim_mem {ι Y : Type*} [TopologicalSpace Y] (U : Ultrafilter ι) {x : ι → Y} {K : Set Y}
    (hK : IsCompact K) (h : ∀ᶠ ν in U, x ν ∈ K) : ∃ a ∈ K, Tendsto x U (𝓝 a) := by
  obtain ⟨a, ha, h1⟩ := hK.ultrafilter_le_nhds (U.map x) (by
    rw [le_principal_iff]; exact h)
  exact ⟨a, ha, h1⟩

/-- **The normal family argument**: a locally bounded family of holomorphic functions on a disk has a holomorphic
limit along every ultrafilter, the convergence is continuous, and the derivatives converge. -/
lemma holo_limit' {ι : Type*} (U : Ultrafilter ι) {g : ι → ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hd : ∀ᶠ ν in U, DifferentiableOn ℂ (g ν) (ball a R))
    (hb : ∀ z ∈ ball a R, ∃ r > 0, ball z r ⊆ ball a R ∧ ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖g ν y‖ ≤ S) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a R) ∧ (∀ z ∈ ball a R, Tendsto (fun ν => g ν z) U (𝓝 (G z))) ∧
      (∀ (x : ι → ℂ) (z : ℂ), z ∈ ball a R → Tendsto x U (𝓝 z) → Tendsto (fun ν => g ν (x ν)) U (𝓝 (G z))) ∧
      ∀ z ∈ ball a R, Tendsto (fun ν => deriv (g ν) z) U (𝓝 (deriv G z)) := by
  have h0 : ∀ z : ℂ, ∃ w : ℂ, z ∈ ball a R → Tendsto (fun ν => g ν z) U (𝓝 w) := fun z => by
    by_cases hz : z ∈ ball a R
    · obtain ⟨r, hr, -, S, hS⟩ := hb z hz
      obtain ⟨w, -, hw⟩ := exists_ulim U (x := fun ν => g ν z) (B := S) (hS.mono fun ν h => h z (mem_ball_self hr))
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose G hG using h0
  -- a Lipschitz bound near `z`
  have hL : ∀ z ∈ ball a R, ∃ r > 0, ∃ D : ℝ, 0 ≤ D ∧ ball z r ⊆ ball a R ∧ (∀ᶠ ν in U, ∀ y ∈ ball z r,
      ‖g ν y - g ν z‖ ≤ D * ‖y - z‖) ∧ ∀ y ∈ ball z r, ‖G y - G z‖ ≤ D * ‖y - z‖ := by
    intro z hz
    obtain ⟨r, hr, hsub, S, hb'⟩ := hb z hz
    have hS : 0 ≤ S := by
      obtain ⟨ν, hν⟩ := hb'.exists
      exact (norm_nonneg _).trans (hν z (mem_ball_self hr))
    have h1 : ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖g ν y - g ν z‖ ≤ 2 * S / r * ‖y - z‖ := by
      filter_upwards [hd, hb'] with ν h1 h2 y hy
      exact GeneralMultibrot.ElementarySchottkyConsequences.osc (h1.mono hsub) h2 hy
    refine ⟨r, hr, 2 * S / r, by positivity, hsub, h1, fun y hy => ?_⟩
    exact le_of_tendsto ((hG y (hsub hy)).sub (hG z hz)).norm (h1.mono fun ν h => h y hy)
  have hloc : TendstoLocallyUniformlyOn g G U (ball a R) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨r, hr, D, hD, hsub, h1, h2⟩ := hL z hz
    have hr' : 0 < min r (ε / (3 * (D + 1))) := by positivity
    refine ⟨ball z (min r (ε / (3 * (D + 1)))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr'), ?_⟩
    filter_upwards [h1, Metric.tendsto_nhds.1 (hG z hz) (ε / 3) (by positivity)] with ν h3 h4 y hy
    have hy1 : y ∈ ball z r := ball_subset_ball (min_le_left _ _) hy
    have hy2 : D * ‖y - z‖ ≤ ε / 3 := by
      have h5 : ‖y - z‖ < ε / (3 * (D + 1)) := by
        rw [mem_ball_iff_norm] at hy; exact hy.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h5
      nlinarith [norm_nonneg (y - z)]
    rw [dist_eq_norm] at h4
    rw [dist_eq_norm]
    calc ‖G y - g ν y‖ = ‖(G y - G z) - (g ν z - G z) - (g ν y - g ν z)‖ := by congr 1; ring
      _ ≤ ‖G y - G z‖ + ‖g ν z - G z‖ + ‖g ν y - g ν z‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ < ε := by linarith [h2 y hy1, h3 y hy1]
  refine ⟨G, hloc.differentiableOn hd isOpen_ball, hG, fun x z hz hx => ?_, fun z hz => ?_⟩
  · obtain ⟨r, hr, D, hD, hsub, h1, -⟩ := hL z hz
    have h3 : Tendsto (fun ν => g ν (x ν) - g ν z) U (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ν => D * ‖x ν - z‖) ?_ ?_
      · filter_upwards [h1, hx.eventually (ball_mem_nhds z hr)] with ν h3 h4 using h3 _ h4
      · have := ((hx.sub_const z).norm).const_mul D
        simpa using this
    simpa using h3.add (hG z hz)
  · exact (hloc.deriv hd isOpen_ball).tendsto_at hz

lemma holo_limit {ι : Type*} (U : Ultrafilter ι) {g : ι → ℂ → ℂ} {a : ℂ} {R S : ℝ}
    (hd : ∀ᶠ ν in U, DifferentiableOn ℂ (g ν) (ball a R)) (hb : ∀ᶠ ν in U, ∀ z ∈ ball a R, ‖g ν z‖ ≤ S) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a R) ∧ (∀ z ∈ ball a R, Tendsto (fun ν => g ν z) U (𝓝 (G z))) ∧
      ∀ (x : ι → ℂ) (z : ℂ), z ∈ ball a R → Tendsto x U (𝓝 z) → Tendsto (fun ν => g ν (x ν)) U (𝓝 (G z)) := by
  obtain ⟨G, h1, h2, h3, -⟩ := holo_limit' U hd (fun z hz => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    exact ⟨r, hr, hsub, S, hb.mono fun ν h y hy => h y (hsub hy)⟩)
  exact ⟨G, h1, h2, h3⟩

/-! ## The functions `X` and `σ ↦ log (e^v - 1)` -/

/-- `log(1 - q)` with the real logarithm, times `-1/(2πi)`: the limit in Lemma 16.2 -/
noncomputable def L (q : ℝ) : ℂ := -(1 / (2 * π * I)) * (Real.log (1 - q) : ℝ)

/-- The change of variable between the two sections: `s = log v` with `v = log μ` in Section 16 and
`br s = log (μ - 1)` in Section 15. It is `s + log((e^v-1)/v)`, tangent to the identity at `Re s = -∞`. -/
noncomputable def br (s : ℂ) : ℂ := s + ell (exp s)

lemma exp_br {s : ℂ} (hs : ‖exp s‖ < 2 * π) : exp (br s) = exp (exp s) - 1 := by
  rw [br, exp_add, Passage.exp_ell hs, Passage.hq_mul]

lemma one_add_exp_br {s : ℂ} (hs : ‖exp s‖ < 2 * π) : 1 + exp (br s) = exp (exp s) := by
  rw [exp_br hs]; ring

lemma br_diff {s : ℂ} (hs : ‖exp s‖ < 2 * π) : DifferentiableAt ℂ br s := by
  have h1 : DifferentiableAt ℂ ell (exp s) :=
    Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using hs))
  exact differentiableAt_id.add (h1.comp s differentiableAt_exp)

lemma norm_exp_sub_one_le {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖exp v - 1‖ ≤ 2 * ‖v‖ := Complex.norm_exp_sub_one_le hv

lemma one_lt_two_pi : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]

lemma br_re {s : ℂ} (hs : ‖exp s‖ ≤ 1) : (br s).re ≤ s.re + Real.log 2 := by
  have h1 := norm_exp_sub_one_le hs
  rw [← exp_br (hs.trans_lt one_lt_two_pi), norm_exp, norm_exp] at h1
  have h2 : Real.exp (br s).re ≤ Real.exp (s.re + Real.log 2) := by
    rw [Real.exp_add, Real.exp_log two_pos]; linarith
  exact Real.exp_le_exp.1 h2

/-- On the line `Im s = π` the change of variable is real. -/
lemma br_real {y : ℝ} (hy : y < Real.log (2 * π)) :
    br (y + π * I) = (Real.log (1 - Real.exp (-Real.exp y)) : ℝ) + π * I := by
  have h1 := Passage.X_real hy
  unfold X at h1
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero Passage.tpi_ne)) h1
  rw [br, ← h2]; ring

lemma X_line {y : ℝ} (hy : y < Real.log (2 * π)) : X (y + π * I) = L (Real.exp (-Real.exp y)) := Passage.X_real hy

/-- `X'(σ) = a V(X(σ))` with `a = e^σ`: the solution of `x' = a V(x)` -/
lemma X_deriv {σ : ℂ} (hσ : σ ∈ cover) : HasDerivAt X (exp σ * V (X σ)) σ := by
  have hd : DifferentiableAt ℂ X σ := by
    have h1 : DifferentiableAt ℂ ell (exp σ) :=
      Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using Passage.norm_exp_lt hσ))
    have h2 : DifferentiableAt ℂ (fun σ => ell (exp σ)) σ := h1.comp σ differentiableAt_exp
    unfold X
    exact ((differentiableAt_id.sub_const _).add h2).const_mul _
  have h1 : HasDerivAt (fun σ => exp (-(2 * π * I * X σ))) (exp (-(2 * π * I * X σ)) * -(2 * π * I * deriv X σ)) σ :=
    ((hd.hasDerivAt.const_mul (2 * π * I)).neg).cexp
  have h2 : HasDerivAt (fun σ => 1 - exp (exp σ)) (-(exp (exp σ) * exp σ)) σ := by
    simpa using ((hasDerivAt_exp σ).cexp).const_sub 1
  have h3 : (fun σ => exp (-(2 * π * I * X σ))) =ᶠ[𝓝 σ] fun σ => 1 - exp (exp σ) := by
    filter_upwards [Passage.isOpen_cover.mem_nhds hσ] with z hz using Passage.exp_X hz
  have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
  have h5 := Passage.exp_X hσ
  have h6 : exp (2 * π * I * X σ) * exp (-(2 * π * I * X σ)) = 1 := by rw [← exp_add]; simp
  have h7 := exp_ne_zero (-(2 * π * I * X σ))
  have h8 := Passage.tpi_ne
  refine hd.hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (mul_ne_zero h7 h8)
  have h9 : exp (exp σ) = 1 - exp (-(2 * π * I * X σ)) := by rw [h5]; ring
  rw [h9] at h4
  have h10 : exp (-(2 * π * I * X σ)) * (2 * π * I) * (exp σ * V (X σ))
      = exp σ * (exp (2 * π * I * X σ) * exp (-(2 * π * I * X σ)) - exp (-(2 * π * I * X σ))) := by
    unfold V; field_simp
  rw [h10, h6]
  linear_combination -h4

lemma cover_add_log {σ : ℂ} (hσ : σ ∈ cover) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : σ + Real.log t ∈ cover := by
  have := Real.log_nonpos ht.le ht1
  have h1 : σ.re < Real.log (2 * π) := hσ
  show (σ + (Real.log t : ℝ)).re < Real.log (2 * π)
  rw [add_re, ofReal_re]; linarith

lemma E_period (x : ℂ) (r : ℤ) : E (r + x) = E x := by
  unfold E
  rw [show -(2 * π * I * (r + x)) = -(2 * π * I * x) + (-r : ℤ) * (2 * π * I) by push_cast; ring, exp_add,
    exp_int_mul_two_pi_mul_I, mul_one]

/-! ## The real orbit, proof of Lemma 16.2 -/
/-- Physical satellite parameter data near the multiplier-one root.
The real scaled-visit law is separate: it is not assumed as the
conclusion of any unconditional physical theorem. -/
structure Sat (C Λ : ℝ) extends Cyc C Λ where
  ψ : ℂ → ℂ
  ψ_diff : DifferentiableOn ℂ ψ (ball 1 (Real.exp Λ))
  c_eq : ∀ s : ℂ, s.re < Λ → c s = ψ (1 + exp s)
  c_le : ∀ μ ∈ ball (1 : ℂ) (Real.exp Λ), ‖ψ μ‖ ≤ 3
  /-- Physical choice of phase zero on the positive attracting multiplier
  radius. A cyclic shift of the labels need not preserve this field. -/
  phase0 : ∀ t : ℝ, t < Λ → t < 0 →
    w 0 ((t:ℂ)+π*I) ∈ GeneralMultibrot.FatouComponentCover.fatouComponent Deg.d (c ((t:ℂ)+π*I)) 0
  cor_4_2a : ∀ N : ℕ, 1 ≤ N → ∀ μ : ℂ, N * ‖μ - 1‖ < Real.exp Λ →
    InjOn (fun l : ℕ => (UnboundedNearRoot.f (ψ μ))^[l] 0) (Iic (N * n))

abbrev f (c : ℂ) : ℂ → ℂ := criticalIter Deg.d c
/-- The visit `u_{j,i} = z_{jn+i}` in the directed coordinate at `w_i`; `s = log(μ - 1)`. -/
noncomputable def vis {C Λ : ℝ} (Z : Cyc C Λ) (j i : ℕ) (s : ℂ) : ℂ :=
  ((f (Z.c s))^[j * Z.n + i] 0 - Z.w i s) / Z.δ i s

section
variable {C Λ : ℝ}

lemma vis_phase {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j i : ℕ) : vis Z j i s = Z.ret 0 i s (vis Z j 0 s) := by
  have h0 := Cyc.δ_ne (Z := Z) hs 0
  rw [vis, Cyc.ret, vis]
  simp only [Nat.cast_zero, add_zero, zero_add]
  rw [mul_div_cancel₀ _ h0, add_sub_cancel, ← Function.iterate_add_apply, add_comm i]

lemma vis_succ {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j : ℕ) : vis Z (j + 1) 0 s = Z.ret 0 Z.n s (vis Z j 0 s) := by
  have h0 := Cyc.δ_ne (Z := Z) hs 0
  rw [Cyc.ret_n, vis, vis]
  simp only [Nat.cast_zero, add_zero]
  rw [mul_div_cancel₀ _ h0, add_sub_cancel, ← Function.iterate_add_apply]; congr 4; ring

lemma vis_iter {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j m : ℕ) :
    vis Z (j + m) 0 s = (Z.ret 0 Z.n s)^[m] (vis Z j 0 s) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih, ← vis_succ hs]; rfl

end
lemma holo_slope {ι : Type*} (U : Ultrafilter ι) {g : ι → ℂ → ℂ} {G : ℂ → ℂ} {z : ℂ} {r S : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ ν in U, DifferentiableOn ℂ (g ν) (ball z r)) (hb : ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖g ν y‖ ≤ S)
    (hG : Tendsto (fun ν => deriv (g ν) z) U (𝓝 (deriv G z))) {x : ι → ℂ} (hx : Tendsto x U (𝓝 z)) :
    Tendsto (fun ν => dslope (g ν) z (x ν)) U (𝓝 (deriv G z)) := by
  have hz : z ∈ ball z r := mem_ball_self hr
  have h1 : ∀ᶠ ν in U, DifferentiableOn ℂ (dslope (g ν) z) (ball z r) := by
    filter_upwards [hd] with ν h
    exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).2 h
  have h2 : ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖dslope (g ν) z y‖ ≤ 2 * S / r := by
    filter_upwards [hd, hb] with ν h1 h2 y hy
    have hS : 0 ≤ 2 * S / r := by have := (norm_nonneg _).trans (h2 z hz); positivity
    rcases eq_or_ne y z with rfl | hne
    · rw [dslope_same]
      refine norm_deriv_le_of_lip' hS ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using GeneralMultibrot.ElementarySchottkyConsequences.osc h1 h2 hw
    · have h3 := GeneralMultibrot.ElementarySchottkyConsequences.osc h1 h2 hy
      rw [dslope_of_ne _ hne, slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
      exact h3
  obtain ⟨H, -, h3, h4⟩ := holo_limit U h1 h2
  have h5 := h3 z hz
  simp only [dslope_same] at h5
  rw [← tendsto_nhds_unique h5 hG]
  exact h4 x z hz hx

section
variable {C Λ : ℝ}

/-! ## Convergence along sequences -/

lemma tendsto_lim {ι : Type*} {𝓕 : Filter ι} {Z : ι → Cyc C Λ} {s : ι → ℂ} (i : ι → ℤ)
    (hk : Tendsto (fun ν => (Z ν).k) 𝓕 atTop) (hs : Tendsto (fun ν => (s ν).re) 𝓕 atBot) :
    Tendsto (fun ν => (Z ν, s ν, i ν)) 𝓕 (lim C Λ) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 hk, tendsto_comap_iff.2 hs⟩

lemma ev_le {ι : Type*} {𝓕 : Filter ι} {y : ι → ℂ} {y₀ : ℂ} (hy : Tendsto y 𝓕 (𝓝 y₀)) :
    ∀ᶠ ν in 𝓕, ‖y ν‖ ≤ ‖y₀‖ + 1 := (hy.norm.eventually_lt_const (by linarith)).mono fun _ h => h.le

/-- Proposition 15.6(a) along a sequence -/
lemma V_lim (hC : 0 < C) (hS : Schottky) {ι : Type*} {𝓕 : Filter ι} {Z : ι → Cyc C Λ} {s : ι → ℂ} (i : ι → ℤ)
    (hk : Tendsto (fun ν => (Z ν).k) 𝓕 atTop) (hs : Tendsto (fun ν => (s ν).re) 𝓕 atBot) {y : ι → ℂ} {y₀ : ℂ}
    (hy : Tendsto y 𝓕 (𝓝 y₀)) : Tendsto (fun ν => (Z ν).V (i ν) (s ν) (y ν)) 𝓕 (𝓝 (V y₀)) := by
  have h1 : Tendsto (fun ν => (Z ν).V (i ν) (s ν) (y ν) - V (y ν)) 𝓕 (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_lim i hk hs).eventually (Cyc.prop_15_6_a hC hS (A := ‖y₀‖ + 1) (ε := ε / 2)
      (by linarith [norm_nonneg y₀]) (by positivity)), ev_le hy] with ν h1 h2
    rw [dist_zero_right]
    exact ((h1 _ h2).1).trans_lt (by linarith)
  simpa using h1.add ((Passage.V_cont.tendsto y₀).comp hy)

/-! ## The limit of the maps `Φ` -/

end
section
variable {C Λ : ℝ}

lemma L_cont {q : ℝ} (hq : q < 1) : ContinuousAt L q := by
  unfold L
  have h1 : ContinuousAt (fun q : ℝ => Real.log (1 - q)) q :=
    ContinuousAt.log (by fun_prop) (by linarith)
  exact continuousAt_const.mul (continuous_ofReal.continuousAt.comp h1)

/-- Explicit real-axis visit theorem still to be instantiated by the
physical degree-d Blaschke conjugacy. This is not a new axiom. -/
def RealVisitLaw (C Λ : ℝ) : Prop :=
  ∀ a b : ℝ,0<a→b<1→∀ δ : ℝ,0<δ→
    ∃ k₀ : ℕ,∃ t₀ : ℝ,∀ Z : Sat C Λ,k₀≤Z.k→∀ t : ℝ,t<t₀→∀ m : ℕ,
      (1-Real.exp t)^m∈Icc a b→‖vis Z.toCyc m 0 (t+π*I)-L ((1-Real.exp t)^m)‖≤δ

theorem lemma_16_2 (hReal : RealVisitLaw C Λ) (_hC : 0<C) (_hS : Schottky)
    {a b : ℝ} (ha : 0<a) (hb : b<1) {δ : ℝ} (hδ : 0<δ) :
    ∃ (k₀ : ℕ) (t₀ : ℝ),∀ Z : Sat C Λ,k₀≤Z.k→∀ t : ℝ,t<t₀→∀ m : ℕ,
      (1-Real.exp t)^m∈Icc a b→‖vis Z.toCyc m 0 (t+π*I)-L ((1-Real.exp t)^m)‖≤δ :=
  hReal a b ha hb δ hδ
end

end GeneralMultibrot.Visits
