/- Degree-d adaptation of Kaarel Kurik, Apache-2.0; pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Actual complex visits from explicit uniform real visit input. -/
module
public import GeneralMultibrot.VisitsBase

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


section
variable {C Λ : ℝ}

/-- the holomorphic function of `σ = log a` in the proof of 16.3 -/
noncomputable def vs (Z : Cyc C Λ) (j : ℕ) (σ : ℂ) : ℂ := vis Z j 0 (br (σ - Real.log j))

lemma exp_sub_log {j : ℕ} (hj : 0 < j) (σ : ℂ) : exp (σ - Real.log j) = exp σ / j := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  rw [exp_sub, ← ofReal_exp, Real.exp_log this, ofReal_natCast]

lemma vis_diff {Z : Cyc C Λ} {s : ℂ} (hs : s.re < Λ) (j i : ℕ) : DifferentiableAt ℂ (vis Z j i) s := by
  have h1 : DifferentiableAt ℂ (fun s => (f (Z.c s))^[j * Z.n + i] 0) s := Cyc.iter_crit_diff hs
  have h2 := (h1.sub (Z.w_diff i s hs)).div (Cyc.δ_diff (Z := Z) hs i) (Cyc.δ_ne (Z := Z) hs i)
  exact h2

/-- By Corollary 4.2(b) the function omits `0` and `1`. -/
lemma vs_spec (Z : Cyc C Λ) {j : ℕ} (hj : 1 ≤ j) {σ : ℂ} (hσ : σ.re < Λ - Real.log 6) (hσj : Real.exp σ.re ≤ j) :
    DifferentiableAt ℂ (vs Z j) σ ∧ vs Z j σ ≠ 0 ∧ vs Z j σ ≠ 1 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : ‖exp (σ - Real.log j)‖ ≤ 1 := by
    rw [exp_sub_log hj, norm_div, norm_exp, norm_natCast]; exact div_le_one_of_le₀ hσj (by positivity)
  have h2 := br_re h1
  rw [sub_re, ofReal_re] at h2
  have h3 : Real.log (((j - 1 : ℕ) : ℝ) + 3) ≤ Real.log j + Real.log 3 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [Nat.cast_sub hj, Nat.cast_one]; linarith
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h4 : (br (σ - Real.log j)).re < Λ - Real.log (((j - 1 : ℕ) : ℝ) + 3) := by linarith
  have h5 : (br (σ - Real.log j)).re < Λ := by
    have : 0 ≤ Real.log (((j - 1 : ℕ) : ℝ) + 3) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
    linarith
  have hδ := Cyc.δ_ne (Z := Z) h5 ((0 : ℕ) : ℤ)
  have hfree := Z.free (j - 1) _ h4 (j * Z.n + 0) (by rw [Nat.sub_add_cancel hj]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · have h7 := vis_diff (Z := Z) h5 j 0
    have h8 : DifferentiableAt ℂ (fun σ : ℂ => br (σ - Real.log j)) σ :=
      DifferentiableAt.comp (g := br) (f := fun σ : ℂ => σ - Real.log j) σ (br_diff (h1.trans_lt one_lt_two_pi))
        (by fun_prop)
    exact DifferentiableAt.comp (g := vis Z j 0) (f := fun σ : ℂ => br (σ - Real.log j)) σ h7 h8
  · exact div_ne_zero (sub_ne_zero.2 (hfree 0)) hδ
  · intro h7
    rw [vs, vis, div_eq_one_iff_eq hδ] at h7
    simp only [Cyc.δ, sub_left_inj] at h7
    exact hfree _ h7

/-- On the line `Im σ = π` the visits converge to `X`, by Lemma 16.2. -/
lemma vs_line (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {U : Filter ℕ} {Z : ℕ → Sat C Λ} {j : ℕ → ℕ}
    (hk : Tendsto (fun ν => (Z ν).k) U atTop) (hj : Tendsto j U atTop) {x : ℝ} (hx : x < Real.log (2 * π)) :
    Tendsto (fun ν => vs (Z ν).toCyc (j ν) (x + π * I)) U (𝓝 (X (x + π * I))) := by
  rw [X_line hx, Metric.tendsto_nhds]
  intro ε hε
  set q := Real.exp (-Real.exp x) with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.exp_pos x])
  obtain ⟨k₀, t₀, h⟩ := lemma_16_2 (hReal := hReal) (C := C) (Λ := Λ) hC hS (Real.exp_pos (-Real.exp x)) hq1 (half_pos hε)
  have hjr : Tendsto (fun ν => (j ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hj
  have h1 : Tendsto (fun ν => Real.exp x / j ν) U (𝓝 0) := hjr.const_div_atTop _
  have h2 : Tendsto (fun ν => 1 - Real.exp (-(Real.exp x / j ν))) U (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto _).comp h1.neg).const_sub 1
    simpa using this
  filter_upwards [hk.eventually_ge_atTop k₀, hj.eventually_ge_atTop 1,
    h2.eventually_lt_const (Real.exp_pos t₀)] with ν h3 h4 h5
  have hj0 : (0 : ℝ) < j ν := by exact_mod_cast h4
  have hj1 : (1 : ℝ) ≤ j ν := by exact_mod_cast h4
  have hy : x - Real.log (j ν) < Real.log (2 * π) := by linarith [Real.log_nonneg hj1]
  have hexp : Real.exp (x - Real.log (j ν)) = Real.exp x / j ν := by rw [Real.exp_sub, Real.exp_log hj0]
  have h6 : br ((x : ℂ) + π * I - Real.log (j ν)) = (Real.log (1 - Real.exp (-(Real.exp x / j ν))) : ℝ) + π * I := by
    rw [← hexp, ← br_real hy]; congr 1; push_cast; ring
  have hpos : 0 < 1 - Real.exp (-(Real.exp x / j ν)) := by
    have : Real.exp (-(Real.exp x / j ν)) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < Real.exp x / j ν := by positivity
      linarith)
    linarith
  have h7 : (1 - Real.exp (Real.log (1 - Real.exp (-(Real.exp x / j ν))))) ^ j ν = q := by
    rw [Real.exp_log hpos, sub_sub_cancel, ← Real.exp_nat_mul, hq]; congr 1; field_simp
  have h8 := h (Z ν) h3 _ ((Real.log_lt_iff_lt_exp hpos).2 h5) (j ν) (by rw [h7]; exact ⟨le_rfl, le_rfl⟩)
  rw [h7, ← h6] at h8
  rw [dist_eq_norm]
  exact h8.trans_lt (by linarith)

/-- **Proposition 16.3, small `|a|`**. Schottky's theorem on one large disk centered on the line `Im σ = π` and the
identity theorem replace Montel's theorem. -/
lemma vs_small (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {x₀ : ℝ} (hx₀ : x₀ < Real.log (2 * π)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : x₀ + ρ ≤ Λ - Real.log 6) (hρ2 : x₀ + ρ / 2 ≤ Real.log (2 * π)) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ ball ((x₀ : ℂ) + π * I) (ρ / 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ j : ℕ, J₀ ≤ j → ∀ σ ∈ K, ‖vs Z.toCyc j σ - X σ‖ ≤ δ := by
  by_contra hcon
  push Not at hcon
  choose Z hk j hj σ hσ hlt using fun ν : ℕ => hcon ν ν
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (Z ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hj' : Tendsto j U atTop := (tendsto_atTop_mono hj tendsto_id).mono_left hU
  set a : ℂ := x₀ + π * I with ha
  have hare : a.re = x₀ := by simp [ha]
  have hre : ∀ {r : ℝ} {z : ℂ}, z ∈ ball a r → z.re < x₀ + r := fun {r z} hz => by
    rw [mem_ball_iff_norm] at hz
    have := (Complex.re_le_norm (z - a)).trans_lt hz
    rw [sub_re, hare] at this; linarith
  have hgood : ∀ᶠ ν in U, ∀ z ∈ ball a ρ, DifferentiableAt ℂ (vs (Z ν).toCyc (j ν)) z ∧
      vs (Z ν).toCyc (j ν) z ≠ 0 ∧ vs (Z ν).toCyc (j ν) z ≠ 1 := by
    filter_upwards [hj'.eventually_ge_atTop 1, hj'.eventually_ge_atTop ⌈Real.exp (x₀ + ρ)⌉₊] with ν h1 h2 z hz
    refine vs_spec _ h1 ((hre hz).trans_le hρ1) ?_
    exact (Real.exp_le_exp.2 (hre hz).le).trans ((Nat.le_ceil _).trans (by exact_mod_cast h2))
  have hline := vs_line (hReal := hReal) hC hS hk' hj' hx₀
  obtain ⟨S, hSc⟩ := hS.disk (‖X a‖ + 1)
  have hsub : ball a (ρ / 2) ⊆ ball a ρ := ball_subset_ball (by linarith)
  have hb : ∀ᶠ ν in U, ∀ z ∈ ball a (ρ / 2), ‖vs (Z ν).toCyc (j ν) z‖ ≤ S := by
    filter_upwards [hgood, ev_le hline] with ν h1 h2
    exact hSc _ a ρ hρ (fun z hz => (h1 z hz).1.differentiableWithinAt) (fun z hz => (h1 z hz).2) h2
  obtain ⟨G, hG, hG1, hG2⟩ := holo_limit U
    (hgood.mono fun ν h z hz => (h z (hsub hz)).1.differentiableWithinAt) hb
  have hcov : ball a (ρ / 2) ⊆ cover := fun z hz => (hre hz).trans_le hρ2
  -- the identity theorem
  have heq : EqOn G X (ball a (ρ / 2)) := by
    have hXd : DifferentiableOn ℂ X (ball a (ρ / 2)) := fun z hz =>
      (X_deriv (hcov hz)).differentiableAt.differentiableWithinAt
    have ha' : a ∈ ball a (ρ / 2) := mem_ball_self (by linarith)
    refine (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hXd.analyticOnNhd isOpen_ball)
      (convex_ball a (ρ / 2)).isPreconnected ha' ?_
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + π * I) (𝓝[≠] x₀) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + π * I).tendsto x₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (by have := congrArg re h; simpa [ha] using this)
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] x₀, (x : ℂ) + π * I ∈ ball a (ρ / 2) :=
      (h1.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds ha')
    filter_upwards [h2] with x hx
    refine tendsto_nhds_unique (hG1 _ hx) (vs_line (hReal := hReal) hC hS hk' hj' ?_)
    have := hcov hx
    simpa [cover] using this
  obtain ⟨σ₀, hσ₀, hσl⟩ := exists_ulim_mem U hK (Eventually.of_forall hσ)
  have h1 := hG2 σ σ₀ (hKs hσ₀) hσl
  rw [heq (hKs hσ₀)] at h1
  have h2 : Tendsto (fun ν => X (σ ν)) U (𝓝 (X σ₀)) :=
    (X_deriv (hcov (hKs hσ₀))).continuousAt.tendsto.comp hσl
  have h3 := (h1.sub h2).norm
  rw [sub_self, norm_zero] at h3
  obtain ⟨ν, h4⟩ := (h3.eventually_lt_const hδ).exists
  exact absurd h4 (not_lt.2 (hlt ν).le)

end

section
variable {C Λ : ℝ}

/-- for `a = e^σ` with `|a| < 2π` and large `J` the parameter is close to the root -/
lemma small_param (r : ℝ) : ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, s + Real.log J ∈ cover →
    ‖exp s‖ ≤ 1 ∧ (br s).re < r := by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (max (2 * π) (4 * π / Real.exp r))
  refine ⟨J₀ + 1, by omega, fun J hJ s hs => ?_⟩
  have h1 : (J₀ : ℝ) < J := by exact_mod_cast hJ
  have h2 := (le_max_left _ _).trans_lt (hJ₀.trans h1)
  have h3 := (le_max_right _ _).trans_lt (hJ₀.trans h1)
  have hJ0 : (0 : ℝ) < J := by linarith [Real.pi_pos]
  have h4 := Passage.norm_exp_lt hs
  rw [exp_add, ← ofReal_exp, Real.exp_log hJ0, norm_mul, norm_real, Real.norm_of_nonneg hJ0.le] at h4
  have h5 : ‖exp s‖ ≤ 1 := by
    by_contra! h; nlinarith
  refine ⟨h5, ?_⟩
  have h6 := br_re h5
  rw [div_lt_iff₀ (Real.exp_pos r)] at h3
  have h7 : ‖exp s‖ * 2 < Real.exp r := by
    by_contra! h; nlinarith
  rw [norm_exp] at h7
  refine h6.trans_lt ?_
  rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log two_pos]; exact h7

lemma deriv_V (x : ℂ) : HasDerivAt V (exp (2 * π * I * x)) x := GeneralMultibrot.UnboundedNearRoot.hasDerivAt_Vinf x

lemma add_log_div {j J : ℕ} (hj : 0 < j) (hJ : 0 < J) (s : ℂ) :
    s + Real.log J + Real.log ((j : ℝ) / J) = s + Real.log j := by
  have h1 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have h2 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [Real.log_div h1 h2]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Proposition 16.3** of [Jas26b], formula (16.1). Here `s = log v` with `v = log μ`, the point `a = Jv` of the
covering `𝒜` is `s + log J`, and `br s = log (μ - 1)`. -/
theorem prop_16_3 (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ,
      s + Real.log J ∈ K → ∀ j : ℕ, r * J ≤ j → j ≤ J → ∀ i ≤ Z.n,
        ‖vis Z.toCyc j i (br s) - X (s + Real.log j)‖ ≤ δ := by
  have hpi := Real.pi_pos
  obtain ⟨W, hW⟩ := hK.isBounded.exists_norm_le
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the small region
  set ρ := 2 * (|W| + Real.log 2 + π + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  set θ := min r (Real.exp (min (Λ - Real.log 6) 0 - ρ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθr : θ ≤ r := min_le_left _ _
  have hθ1 : θ ≤ 1 := hθr.trans hr1
  set x₀ := Real.log θ with hx₀
  have hx₀1 : x₀ ≤ min (Λ - Real.log 6) 0 - ρ := (Real.log_le_iff_le_exp hθ0).2 (min_le_right _ _)
  have hx₀2 : x₀ ≤ Λ - Real.log 6 - ρ := hx₀1.trans (by linarith [min_le_left (Λ - Real.log 6) 0])
  have hx₀3 : x₀ ≤ -ρ := hx₀1.trans (by linarith [min_le_right (Λ - Real.log 6) 0])
  have hl2pi : 0 < Real.log (2 * π) := Real.log_pos one_lt_two_pi
  set K₀ : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc x₀ (x₀ + Real.log 2)) with hK₀
  have hK₀c : IsCompact K₀ := (hK.prod isCompact_Icc).image (by fun_prop)
  have hK₀s : K₀ ⊆ ball ((x₀ : ℂ) + π * I) (ρ / 2) := by
    rintro _ ⟨⟨σ, t⟩, ⟨h1, h2⟩, rfl⟩
    rw [mem_ball_iff_norm]
    have h3 : ‖((t - x₀ : ℝ) : ℂ)‖ ≤ Real.log 2 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith [h2.1])]; linarith [h2.2]
    have h4 : ‖(π * I : ℂ)‖ = π := by simp [abs_of_pos hpi]
    calc ‖σ + (t : ℂ) - (x₀ + π * I)‖ = ‖σ + ((t - x₀ : ℝ) : ℂ) - π * I‖ := by congr 1; push_cast; ring
      _ ≤ ‖σ‖ + ‖((t - x₀ : ℝ) : ℂ)‖ + ‖(π * I : ℂ)‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ρ / 2 := by rw [h4]; linarith [hW σ h1, le_abs_self W]
  -- the region of the flow
  set K₁ : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (K ×ˢ Icc x₀ 0) with hK₁
  have hK₁c : IsCompact K₁ := (hK.prod isCompact_Icc).image (by fun_prop)
  have hK₁s : K₁ ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨h1, h2⟩, rfl⟩
    have h3 : σ.re < Real.log (2 * π) := hKc h1
    show (σ + (t : ℂ)).re < Real.log (2 * π)
    rw [add_re, ofReal_re]; linarith [h2.2]
  obtain ⟨A', hA'⟩ := (hK₁c.image_of_continuousOn (Passage.X_contOn.mono hK₁s)).isBounded.exists_norm_le
  set A := |A'| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  have hAb : ∀ σ ∈ K₁, ‖X σ‖ ≤ A := fun σ h => (hA' _ (mem_image_of_mem X h)).trans (le_abs_self _)
  obtain ⟨B', hB'⟩ := ((isCompact_closedBall (0 : ℂ) (A + 1)).image (f := fun x => (V x, exp (2 * π * I * x)))
    (Passage.V_cont.prodMk (by fun_prop))).isBounded.exists_norm_le
  set B := |B'| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  have hBb : ∀ x : ℂ, ‖x‖ ≤ A + 1 → ‖V x‖ ≤ B ∧ ‖exp (2 * π * I * x)‖ ≤ B := fun x hx => by
    have h1 := (hB' _ (mem_image_of_mem _ (show x ∈ closedBall (0 : ℂ) (A + 1) by simpa using hx))).trans (le_abs_self _)
    exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
  set Cg := 2 * π * B + 1 with hCg
  have hCg1 : 1 ≤ Cg := by have : 0 ≤ 2 * π * B := by positivity
                           linarith
  set δ₃ := min (δ / 2) (1 / 4) with hδ₃
  have hδ₃0 : 0 < δ₃ := by positivity
  set η := Real.exp (-Cg) * δ₃ / 4 with hη
  have hη0 : 0 < η := by positivity
  set ε₁ := min 1 (η / (4 * π)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  -- the cutoffs
  obtain ⟨k₁, J₁, h1⟩ := vs_small (hReal := hReal) (C := C) (Λ := Λ) hC hS (x₀ := x₀) (by linarith) hρ0 (by linarith) (by linarith) hK₀c hK₀s hη0
  obtain ⟨k₂, r₂, h2⟩ := Cyc.eventually_lim.1 (Cyc.prop_15_6_a (C := C) (Λ := Λ) hC hS (A := A + 1) (by linarith) hε₁0)
  obtain ⟨k₃, r₃, h3⟩ := Cyc.eventually_lim.1 (Cyc.prop_15_5_a (C := C) (Λ := Λ) hC hS (A := A + 1) (by linarith) (half_pos hδ))
  obtain ⟨J₂, hJ₂, h4⟩ := small_param (min Λ (min r₂ r₃))
  obtain ⟨J₃, hJ₃⟩ := exists_nat_gt (max (1 / θ) (max (J₁ / θ) (max (Cg ^ 2 / η) (8 * π ^ 2 * (B + 1) / η))))
  refine ⟨max k₁ (max k₂ k₃), max J₂ J₃, fun Z hk J hJ s hs j hj hjJ i hi => ?_⟩
  simp only [max_le_iff] at hk hJ
  have hJ1 : 1 ≤ J := hJ₂.trans hJ.1
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJ' := hJ₃.trans_le (show (J₃ : ℝ) ≤ J by exact_mod_cast hJ.2)
  simp only [max_lt_iff] at hJ'
  obtain ⟨c1, c2, c3, c4⟩ := hJ'
  rw [div_lt_iff₀ hθ0] at c1 c2
  rw [div_lt_iff₀ hη0] at c3 c4
  obtain ⟨hs1, hs2⟩ := h4 J hJ.1 s (hKc hs)
  simp only [lt_min_iff] at hs2
  obtain ⟨hsΛ, hs3, hs4⟩ := hs2
  have h2 := h2 Z.toCyc (br s) 0 hk.2.1 hs3
  have h3 := h3 Z.toCyc (br s) 0 hk.2.2 hs4 i hi
  simp only at h2 h3
  set σ := s + Real.log J with hσ
  set a := exp σ with ha
  have ha2 : ‖a‖ ≤ 2 * π := (Passage.norm_exp_lt (hKc hs)).le
  have haJ : a = J * exp s := by
    rw [ha, hσ, exp_add, ← ofReal_exp, Real.exp_log hJ0, mul_comm, ofReal_natCast]
  -- the start
  set j₀ := ⌈θ * J⌉₊ with hj₀
  have hj₀1 : θ * J ≤ j₀ := Nat.le_ceil _
  have hj₀2 : (j₀ : ℝ) ≤ 2 * θ * J := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ θ * J by positivity)).le
    linarith
  have hj₀j : j₀ ≤ j := Nat.ceil_le.2 ((mul_le_mul_of_nonneg_right hθr hJ0.le).trans hj)
  have hj₀0 : 0 < j₀ := by
    have : (0 : ℝ) < j₀ := lt_of_lt_of_le (by positivity) hj₀1
    exact_mod_cast this
  have hj₀r : (0 : ℝ) < j₀ := by exact_mod_cast hj₀0
  have hθj : θ ≤ j₀ / J := by rw [le_div_iff₀ hJ0]; exact hj₀1
  have hstart : ‖vis Z.toCyc j₀ 0 (br s) - X (s + Real.log j₀)‖ ≤ η := by
    have := h1 Z hk.1 j₀ (by
      have : (J₁ : ℝ) ≤ j₀ := by linarith
      exact_mod_cast this) (s + Real.log j₀) (by
        refine ⟨(σ, Real.log ((j₀ : ℝ) / J)), ⟨hs, ?_, ?_⟩, add_log_div hj₀0 hJ1 s⟩
        · exact Real.log_le_log hθ0 hθj
        · rw [← Real.log_mul hθ0.ne' two_ne_zero]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ hJ0]; linarith)
    rwa [vs, add_sub_cancel_right] at this
  -- the flow
  set s₁ : ℝ := 1 - j₀ / J with hs₁
  set x : ℝ → ℂ := fun τ => X (σ + Real.log (j₀ / J + τ)) with hx
  have hτ : ∀ τ ∈ Icc (0 : ℝ) s₁, 0 < j₀ / J + τ ∧ σ + Real.log (j₀ / J + τ) ∈ K₁ := fun τ hτ => by
    have h5 : 0 < j₀ / J + τ := by have := hτ.1; positivity
    refine ⟨h5, (σ, Real.log (j₀ / J + τ)), ⟨hs, Real.log_le_log hθ0 (by linarith [hτ.1]), ?_⟩, rfl⟩
    exact Real.log_nonpos h5.le (by linarith [hτ.2])
  have hxd : ∀ τ ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt x (a * V (x τ)) (Icc 0 s₁) τ := fun τ h => by
    obtain ⟨h5, h6⟩ := hτ τ h
    have h7 : HasDerivAt (fun τ : ℝ => ((Real.log (j₀ / J + τ) : ℝ) : ℂ)) (((j₀ / J + τ)⁻¹ : ℝ) : ℂ) τ := by
      have := ((hasDerivAt_id' τ).const_add ((j₀ : ℝ) / J)).log h5.ne'
      simpa using this.ofReal_comp
    have h8 := (X_deriv (hK₁s h6)).comp τ (h7.const_add σ)
    refine (h8.congr_deriv ?_).hasDerivWithinAt
    have h9 : ((j₀ / J + τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
    rw [exp_add, ← ofReal_exp, Real.exp_log h5, ofReal_inv]
    rw [mul_right_comm, mul_inv_cancel_right₀ h9]
  have hnb : Passage.pathNhd x s₁ (2 * (1 / 2)) ⊆ closedBall (0 : ℂ) (A + 1) := by
    rintro y ⟨τ, h5, h6⟩
    have h7 := hAb _ (hτ τ h5).2
    have h8 := norm_add_le (y - x τ) (x τ)
    rw [sub_add_cancel] at h8
    rw [mem_closedBall_zero_iff]; linarith
  have hN : ∀ y ∈ Passage.pathNhd x s₁ (2 * (1 / 2)), ‖y‖ ≤ A + 1 := fun y hy => by simpa using hnb hy
  have ht : ‖J * (exp (exp s) - 1) - a‖ ≤ 4 * π ^ 2 / J := by
    have h5 := Passage.mul_exp_sub hJ1 hs1
    rw [← haJ] at h5
    refine h5.trans ?_
    gcongr; nlinarith [norm_nonneg a]
  have hstep : ∀ y ∈ Passage.pathNhd x s₁ (2 * (1 / 2)),
      ‖Z.ret 0 Z.n (br s) y - y - a * V y / (J : ℝ)‖ ≤ η / J := fun y hy => by
    have h5 : ‖Z.V 0 (br s) y - V y‖ ≤ ε₁ := (h2 y (hN y hy)).1
    have h6 := (hBb y (hN y hy)).1
    have h7 : ‖Z.V 0 (br s) y‖ ≤ B + 1 := by
      have := norm_add_le (Z.V 0 (br s) y - V y) (V y)
      rw [sub_add_cancel] at this; linarith [min_le_left 1 (η / (4 * π))]
    have h8 : Z.ret 0 Z.n (br s) y - y = (exp (exp s) - 1) * Z.V 0 (br s) y := by
      rw [← exp_br (hs1.trans_lt one_lt_two_pi), Cyc.V, mul_div_cancel₀ _ (exp_ne_zero _)]
    have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
    have h9 : Z.ret 0 Z.n (br s) y - y - a * V y / (J : ℝ)
        = (a * (Z.V 0 (br s) y - V y) + (J * (exp (exp s) - 1) - a) * Z.V 0 (br s) y) / J := by
      rw [h8]; push_cast; field_simp; ring
    rw [h9, norm_div, Complex.norm_natCast]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h10 : ‖a‖ * ‖Z.V 0 (br s) y - V y‖ ≤ 2 * π * (η / (4 * π)) :=
      mul_le_mul ha2 (h5.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
    have h11 : ‖J * (exp (exp s) - 1) - a‖ * ‖Z.V 0 (br s) y‖ ≤ 4 * π ^ 2 / J * (B + 1) :=
      mul_le_mul ht h7 (norm_nonneg _) (by positivity)
    have h12 : 2 * π * (η / (4 * π)) = η / 2 := by field_simp; ring
    have h13 : 4 * π ^ 2 / J * (B + 1) ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hJ0]; linarith
    linarith
  have hsum : Real.exp Cg * (η + η + Cg ^ 2 / J) < δ₃ := by
    have h5 : Cg ^ 2 / J ≤ η := by rw [div_le_iff₀ hJ0]; linarith
    have h6 : Real.exp Cg * η = δ₃ / 4 := by
      rw [hη, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]; simp
    calc _ ≤ Real.exp Cg * (η + η + η) := by gcongr
      _ = 3 * (δ₃ / 4) := by rw [← h6]; ring
      _ < _ := by linarith
  have hx0 : x 0 = X (s + Real.log j₀) := by
    simp only [hx]; rw [add_zero, add_log_div hj₀0 hJ1]
  have hjj : ((j - j₀ : ℕ) : ℝ) = j - j₀ := Nat.cast_sub hj₀j
  have hmain := Passage.lemma_16_1a (x := x) (g := fun y => a * V y) (G := Z.ret 0 Z.n (br s)) (s₁ := s₁) (ϱ := 1 / 2)
    (Cg := Cg) (η := η) (d₀ := η) (N := J) isOpen_univ (by linarith [show 0 ≤ (j₀ : ℝ) / J by positivity])
    (by exact_mod_cast hJ1) hxd (subset_univ _)
    (fun y _ => ((deriv_V y).const_mul a).differentiableAt.differentiableWithinAt) hCg1
    (fun y hy => by
      rw [norm_mul]
      have := mul_le_mul ha2 (hBb y (hN y hy)).1 (norm_nonneg _) (by positivity)
      linarith)
    (fun y hy => by
      rw [((deriv_V y).const_mul a).deriv, norm_mul]
      have := mul_le_mul ha2 (hBb y (hN y hy)).2 (norm_nonneg _) (by positivity)
      linarith) hη0.le hstep (y₀ := vis Z.toCyc j₀ 0 (br s)) (by rw [hx0]; exact hstart)
    (hsum.trans_le ((min_le_right _ _).trans (by norm_num))) (j - j₀) (by
      rw [hjj, hs₁, mul_sub, mul_div_cancel₀ _ hJ0.ne', mul_one]
      have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      linarith)
  rw [← vis_iter hsΛ, Nat.add_sub_cancel' hj₀j] at hmain
  have hxj : x (((j - j₀ : ℕ) : ℝ) / J) = X (s + Real.log j) := by
    simp only [hx]
    rw [hjj, ← add_div, add_sub_cancel, add_log_div (hj₀0.trans_le hj₀j) hJ1]
  rw [hxj] at hmain
  have hmain' := hmain.trans hsum.le
  -- all phases
  have hXj : ‖X (s + Real.log j)‖ ≤ A := by
    have h5 : ((j - j₀ : ℕ) : ℝ) / J ∈ Icc (0 : ℝ) s₁ := by
      refine ⟨by positivity, ?_⟩
      rw [hjj, hs₁, div_le_iff₀ hJ0, sub_mul, div_mul_cancel₀ _ hJ0.ne', one_mul]
      have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      linarith
    rw [← hxj]; exact hAb _ (hτ _ h5).2
  have hv : ‖vis Z.toCyc j 0 (br s)‖ ≤ A + 1 := by
    have h5 := norm_add_le (vis Z.toCyc j 0 (br s) - X (s + Real.log j)) (X (s + Real.log j))
    rw [sub_add_cancel] at h5
    linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  have h5 := h3.2.2 _ hv
  rw [vis_phase hsΛ]
  have h6 := norm_add_le (Z.ret 0 i (br s) (vis Z.toCyc j 0 (br s)) - vis Z.toCyc j 0 (br s))
    (vis Z.toCyc j 0 (br s) - X (s + Real.log j))
  rw [sub_add_sub_cancel] at h6
  linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]

end

section
variable {C Λ : ℝ}

lemma exp_eq_one_small {a : ℂ} (ha : ‖a‖ < 2 * π) (h : exp a = 1) : a = 0 := by
  by_contra hne
  have h1 := Passage.hq_mul a
  rw [h, sub_self] at h1
  exact (mul_ne_zero hne (Passage.hq_ne ha)) h1

/-- (16.1) along a sequence -/
lemma vis_lim (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {U : Filter ℕ} {Z : ℕ → Sat C Λ} {J j i : ℕ → ℕ} {σ : ℕ → ℂ} {σ₀ : ℂ}
    {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) (hk : Tendsto (fun ν => (Z ν).k) U atTop)
    (hJ : Tendsto J U atTop) (hσK : ∀ᶠ ν in U, σ ν ∈ K) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : σ₀ ∈ cover) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : ∀ᶠ ν in U, j ν ≤ J ν) (hjd : Tendsto (fun ν => (j ν : ℝ) / J ν) U (𝓝 d))
    (hi : ∀ᶠ ν in U, i ν ≤ (Z ν).n) :
    Tendsto (fun ν => vis (Z ν).toCyc (j ν) (i ν) (br (σ ν - Real.log (J ν)))) U (𝓝 (X (σ₀ + Real.log d))) := by
  have hX : Tendsto (fun ν => X (σ ν + Real.log ((j ν : ℝ) / J ν))) U (𝓝 (X (σ₀ + Real.log d))) := by
    have h1 : Tendsto (fun ν => σ ν + ((Real.log ((j ν : ℝ) / J ν) : ℝ) : ℂ)) U (𝓝 (σ₀ + Real.log d)) :=
      hσ.add ((continuous_ofReal.tendsto _).comp (hjd.log hd.ne'))
    exact (X_deriv (cover_add_log hσ₀ hd hd1)).continuousAt.tendsto.comp h1
  have h0 : Tendsto (fun ν => vis (Z ν).toCyc (j ν) (i ν) (br (σ ν - Real.log (J ν)))
      - X (σ ν + Real.log ((j ν : ℝ) / J ν))) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k₀, J₀, h⟩ := prop_16_3 (hReal := hReal) (C := C) (Λ := Λ) hC hS hK hKc (half_pos hd) (by linarith) (half_pos hε)
    filter_upwards [hk.eventually_ge_atTop k₀, hJ.eventually_ge_atTop (max J₀ 1), hσK, hj, hi,
      hjd.eventually_const_lt (half_lt_self hd)] with ν h1 h2 h3 h4 h5 h6
    have hJ1 : 0 < J ν := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2)
    have hJ0 : (0 : ℝ) < J ν := by exact_mod_cast hJ1
    have hj0 : 0 < j ν := by
      rcases Nat.eq_zero_or_pos (j ν) with h | h
      · rw [h, Nat.cast_zero, zero_div] at h6; linarith
      · exact h
    rw [lt_div_iff₀ hJ0] at h6
    have h7 := h (Z ν) h1 (J ν) ((le_max_left _ _).trans h2) (σ ν - Real.log (J ν)) (by rwa [sub_add_cancel])
      (j ν) h6.le h4 (i ν) h5
    have h8 := add_log_div hj0 hJ1 (σ ν - Real.log (J ν))
    rw [sub_add_cancel] at h8
    rw [dist_zero_right, h8]
    exact h7.trans_lt (by linarith)
  simpa using h0.add hX

lemma br_atBot {U : Filter ℕ} {J : ℕ → ℕ} {σ : ℕ → ℂ} (hJ : Tendsto J U atTop) (hσK : ∀ᶠ ν in U, σ ν ∈ cover) :
    Tendsto (fun ν => (br (σ ν - Real.log (J ν))).re) U atBot := by
  rw [tendsto_atBot]
  intro r
  obtain ⟨J₀, -, h⟩ := small_param r
  filter_upwards [hJ.eventually_ge_atTop J₀, hσK] with ν h1 h2
  exact (h _ h1 _ (by rwa [sub_add_cancel])).2.le

lemma exp_br_eq {J : ℕ} (hJ : 0 < J) {σ : ℂ} (h : ‖exp (σ - Real.log J)‖ ≤ 1) :
    exp (br (σ - Real.log J)) = exp (exp σ / J) - 1 := by
  rw [exp_br (h.trans_lt one_lt_two_pi), exp_sub_log hJ]

/-- `J(μ - 1) → a` -/
lemma mul_param_lim {U : Filter ℕ} {J : ℕ → ℕ} {σ : ℕ → ℂ} {σ₀ : ℂ} (hJ : Tendsto J U atTop)
    (hσK : ∀ᶠ ν in U, σ ν ∈ cover) (hσ : Tendsto σ U (𝓝 σ₀)) :
    Tendsto (fun ν => (J ν : ℂ) * exp (br (σ ν - Real.log (J ν)))) U (𝓝 (exp σ₀)) := by
  have hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hJ
  have h1 : Tendsto (fun ν => (J ν : ℂ) * exp (br (σ ν - Real.log (J ν))) - exp (σ ν)) U (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ν => (2 * π) ^ 2 / (J ν : ℝ)) ?_ (hJr.const_div_atTop _)
    obtain ⟨J₀, hJ₀, h⟩ := small_param 0
    filter_upwards [hJ.eventually_ge_atTop J₀, hσK] with ν h2 h3
    have hJ1 : 0 < J ν := by omega
    have hJc : (J ν : ℂ) ≠ 0 := by exact_mod_cast hJ1.ne'
    have h4 := (h _ h2 _ (by rwa [sub_add_cancel])).1
    have h5 := Passage.mul_exp_sub hJ1 h4
    rw [exp_sub_log hJ1, mul_div_cancel₀ _ hJc] at h5
    rw [exp_br_eq hJ1 h4]
    refine h5.trans ?_
    have := Passage.norm_exp_lt h3
    gcongr
  simpa using h1.add ((continuous_exp.tendsto σ₀).comp hσ)

/-- the closed annulus `a₀ ≤ |a| ≤ A`, lifted to `𝒜` -/
noncomputable def ann (a₀ A : ℝ) : Set ℂ := Icc (Real.log a₀) (Real.log A) ×ℂ Icc (-π) π

lemma ann_compact (a₀ A : ℝ) : IsCompact (ann a₀ A) := isCompact_Icc.reProdIm isCompact_Icc

lemma ann_cover {a₀ A : ℝ} (hA0 : 0 < A) (hA : A < 2 * π) : ann a₀ A ⊆ cover := fun _ hσ =>
  lt_of_le_of_lt hσ.1.2 (Real.log_lt_log hA0 hA)

lemma log_mem_ann {a₀ A : ℝ} (ha₀ : 0 < a₀) {a : ℂ} (h1 : a₀ ≤ ‖a‖) (h2 : ‖a‖ ≤ A) : Complex.log a ∈ ann a₀ A := by
  refine ⟨?_, by rw [mem_preimage, Complex.log_im]; exact ⟨(neg_pi_lt_arg a).le, arg_le_pi a⟩⟩
  rw [mem_preimage, Complex.log_re]
  exact ⟨Real.log_le_log ha₀ h1, Real.log_le_log (ha₀.trans_le h1) h2⟩

set_option maxHeartbeats 800000 in
/-- The visit `u_J` is a new point, away from `a = 0`: the core of Lemma 16.4. -/
lemma visit_new (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) :
    ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ σ ∈ K, ∀ β : ℕ, β < J * Z.n →
      (f (Z.c (br (σ - Real.log J))))^[J * Z.n] 0 ≠ (f (Z.c (br (σ - Real.log J))))^[β] 0 := by
  by_contra hcon
  push Not at hcon
  choose Z hk J hJ σ hσ β hβ heq using fun ν : ℕ => hcon ν ν
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (Z ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hJ' : Tendsto J U atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hU
  have hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hJ'
  have hJ1 : ∀ᶠ ν in U, 0 < J ν := hJ'.eventually_gt_atTop 0
  obtain ⟨σ₀, hσ₀, hσl⟩ := exists_ulim_mem U hK (Eventually.of_forall hσ)
  have hσc : ∀ᶠ ν in U, σ ν ∈ cover := Eventually.of_forall fun ν => hKc (hσ ν)
  set s : ℕ → ℂ := fun ν => br (σ ν - Real.log (J ν)) with hs
  have hsb : Tendsto (fun ν => (s ν).re) U atBot := br_atBot hJ' hσc
  have hsΛ : ∀ᶠ ν in U, (s ν).re < Λ := hsb.eventually_lt_atBot Λ
  set a := exp σ₀ with ha
  have ha2 : ‖a‖ < 2 * π := Passage.norm_exp_lt (hKc hσ₀)
  have ha0 : a ≠ 0 := exp_ne_zero _
  have hJs : Tendsto (fun ν => (J ν : ℂ) * exp (s ν)) U (𝓝 a) := mul_param_lim hJ' hσc hσl
  have hlim : ∀ {j i : ℕ → ℕ} {d : ℝ}, 0 < d → d ≤ 1 → (∀ᶠ ν in U, j ν ≤ J ν) →
      Tendsto (fun ν => (j ν : ℝ) / J ν) U (𝓝 d) → (∀ᶠ ν in U, i ν ≤ (Z ν).n) →
      Tendsto (fun ν => vis (Z ν).toCyc (j ν) (i ν) (s ν)) U (𝓝 (X (σ₀ + Real.log d))) :=
    fun hd hd1 h1 h2 h3 => vis_lim (hReal := hReal) hC hS hK hKc hk' hJ' (Eventually.of_forall hσ) hσl (hKc hσ₀) hd hd1 h1 h2 h3
  -- `u_J`
  have hJJ : Tendsto (fun ν => (J ν : ℝ) / J ν) U (𝓝 1) := by
    refine tendsto_const_nhds.congr' (hJ1.mono fun ν h => ?_)
    have : (J ν : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    exact (div_self this).symm
  have huJ : Tendsto (fun ν => vis (Z ν).toCyc (J ν) 0 (s ν)) U (𝓝 (X σ₀)) := by
    have := hlim (j := J) (i := fun _ => 0) one_pos le_rfl (Eventually.of_forall fun _ => le_rfl) hJJ
      (Eventually.of_forall fun _ => Nat.zero_le _)
    simpa using this
  -- `z_β = u_{l,i}`
  let l : ℕ → ℕ := fun ν => β ν / (Z ν).n
  let i : ℕ → ℕ := fun ν => β ν % (Z ν).n
  have hli : ∀ ν, l ν * (Z ν).n + i ν = β ν := fun ν => by rw [mul_comm]; exact Nat.div_add_mod _ _
  have hiN : ∀ ν, i ν < (Z ν).n := fun ν => Nat.mod_lt _ (Z ν).n_pos
  have hlJ : ∀ ν, l ν < J ν := fun ν => Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hβ ν)
  obtain ⟨d, hd, hdl⟩ := exists_ulim_mem U (x := fun ν => (l ν : ℝ) / J ν) (K := Icc 0 1) isCompact_Icc
    (hJ1.mono fun ν h => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (hlJ ν).le) (by positivity)⟩)
  rcases eq_or_lt_of_le hd.1 with hd0 | hd0
  · -- `d = 0`: Proposition 15.5(c)
    rw [← hd0] at hdl
    obtain ⟨η, hη, h1⟩ := Cyc.prop_15_5_c (C := C) (Λ := Λ) hC hS (K := ‖X σ₀‖ + 1) (by positivity)
    have h2 := (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0) hk' hsb).eventually h1
    have h3 : Tendsto (fun ν => ((l ν : ℝ) + 3) * ‖exp (s ν)‖) U (𝓝 0) := by
      have h4 : Tendsto (fun ν => ((l ν : ℝ) / J ν + 3 / J ν) * ‖(J ν : ℂ) * exp (s ν)‖) U (𝓝 ((0 + 0) * ‖a‖)) :=
        (hdl.add (hJr.const_div_atTop 3)).mul hJs.norm
      rw [add_zero, zero_mul] at h4
      refine h4.congr' (hJ1.mono fun ν h => ?_)
      have : (J ν : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [norm_mul, Complex.norm_natCast]; field_simp
    obtain ⟨ν, h4, h5, h6⟩ := (h2.and ((h3.eventually_lt_const hη).and (ev_le huJ))).exists
    have h7 := h4 (l ν) h5.le (β ν) (by simp only; rw [← hli ν]; nlinarith [hiN ν])
    simp only at h7
    rw [vis, add_zero, heq ν] at h6
    exact absurd h6 (not_le.2 h7)
  -- `d > 0`
  have hul : Tendsto (fun ν => vis (Z ν).toCyc (l ν) (i ν) (s ν)) U (𝓝 (X (σ₀ + Real.log d))) :=
    hlim hd0 hd.2 (Eventually.of_forall fun ν => (hlJ ν).le) hdl (Eventually.of_forall fun ν => (hiN ν).le)
  set y₀ := X σ₀
  set y₁ := X (σ₀ + Real.log d)
  set A := ‖y₀‖ + ‖y₁‖ + 2 with hA
  have hA0 : 0 < A := by positivity
  have h1 := (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0) hk' hsb).eventually
    (Cyc.prop_15_6_c (C := C) (Λ := Λ) hC hS hA0)
  have h2 : ∀ᶠ ν in U, ∃ m : ℤ, m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ) ∣ i ν - (0 + m * (Z ν).h) := by
    filter_upwards [h1, ev_le huJ, ev_le hul, hsΛ] with ν h3 h4 h5 h6
    have hδ0 := norm_pos_iff.2 (Cyc.δ_ne (Z := (Z ν).toCyc) h6 0)
    have hδi := norm_pos_iff.2 (Cyc.δ_ne (Z := (Z ν).toCyc) h6 (i ν))
    rw [vis, hli ν, ← heq ν, norm_div, div_le_iff₀ hδi] at h5
    rw [vis, add_zero, norm_div] at h4
    rw [div_le_iff₀ (by exact hδ0)] at h4
    simp only [Nat.cast_zero] at h3 h4
    obtain ⟨m, hm, hdvd⟩ := h3 (i ν) (by
      set z := (f ((Z ν).c (s ν)))^[J ν * (Z ν).n] 0
      have h7 := norm_sub_le (z - (Z ν).w 0 (s ν)) (z - (Z ν).w (i ν) (s ν))
      rw [sub_sub_sub_cancel_left] at h7
      have h8 : (‖y₀‖ + 1) * ‖(Z ν).δ 0 (s ν)‖ < A * ‖(Z ν).δ 0 (s ν)‖ := by
        apply mul_lt_mul_of_pos_right _ hδ0; linarith [norm_nonneg y₁]
      have h9 : (‖y₁‖ + 1) * ‖(Z ν).δ (i ν) (s ν)‖ < A * ‖(Z ν).δ (i ν) (s ν)‖ := by
        apply mul_lt_mul_of_pos_right _ hδi; linarith [norm_nonneg y₀]
      linarith)
    refine ⟨m, ?_, hdvd⟩
    rw [mem_Icc, ← abs_le]
    exact_mod_cast hm.trans (Int.le_ceil _)
  have h3 : ∀ ν, ∃ m : ℤ, (∃ m : ℤ, m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ) ∣ i ν - (0 + m * (Z ν).h)) →
      m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ) ∣ i ν - (0 + m * (Z ν).h) := fun ν => by
    by_cases h : ∃ m : ℤ, m ∈ Icc (-⌈2 * A + 1⌉) ⌈2 * A + 1⌉ ∧ ((Z ν).n : ℤ) ∣ i ν - (0 + m * (Z ν).h)
    · obtain ⟨m, hm⟩ := h; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using h3
  have hm' := h2.mono fun ν h => hm ν h
  obtain ⟨r, -, hr⟩ := exists_ulim_mem U (x := m) (finite_Icc _ _).isCompact (hm'.mono fun ν h => h.1)
  rw [nhds_discrete, tendsto_pure] at hr
  have hdvd : ∀ᶠ ν in U, ((Z ν).n : ℤ) ∣ i ν - (0 + r * (Z ν).h) := by
    filter_upwards [hm', hr] with ν h4 h5
    rw [← h5]; exact h4.2
  -- `X(a) = r + X(da)`
  have hrel : y₀ = r + y₁ := by
    have hp := fun m : ℤ => (Cyc.pos_tendsto (C := C) (Λ := Λ) hC hS m).comp
      (tendsto_lim (𝓕 := (U : Filter ℕ)) (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0) hk' hsb)
    have h4 := (hp r).add (((hp (r + 1)).sub (hp r)).mul hul)
    have h5 : ((r : ℤ) : ℂ) + (((r + 1 : ℤ) : ℂ) - (r : ℤ)) * y₁ = r + y₁ := by push_cast; ring
    rw [h5] at h4
    refine tendsto_nhds_unique huJ (h4.congr' ?_)
    filter_upwards [hdvd, hsΛ] with ν h6 h7
    simp only [Function.comp_apply]
    have hδ0 := Cyc.δ_ne (Z := (Z ν).toCyc) h7 0
    have hδi := Cyc.δ_ne (Z := (Z ν).toCyc) h7 (0 + r * (Z ν).h)
    rw [vis, hli ν, ← heq ν, vis, add_zero, Cyc.w_congr h6, Cyc.δ_congr h6]
    simp only [Cyc.pos, Nat.cast_zero]
    rw [← sub_div, show (0 : ℤ) + (r + 1) * (Z ν).h = 0 + r * (Z ν).h + (Z ν).h by ring, sub_sub_sub_cancel_right]
    rw [show (Z ν).w (0 + r * (Z ν).h + (Z ν).h) (s ν) - (Z ν).w (0 + r * (Z ν).h) (s ν)
      = (Z ν).δ (0 + r * (Z ν).h) (s ν) from rfl]
    field_simp; ring
  -- `d = 1`
  have hE := congrArg E hrel
  rw [E_period, Passage.E_X (hKc hσ₀), Passage.E_X (cover_add_log (hKc hσ₀) hd0 hd.2), ← ha, exp_add,
    ← ofReal_exp, Real.exp_log hd0, ← ha] at hE
  have hd1 : d = 1 := by
    have h4 : exp (a * (1 - d : ℝ)) = 1 := by
      push_cast; rw [mul_sub, mul_one, exp_sub, hE, div_self (exp_ne_zero _)]
    have h5 := exp_eq_one_small (by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hd.2])]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by linarith)).trans_lt ha2) h4
    have h6 : (1 - d : ℝ) = 0 := by exact_mod_cast (mul_eq_zero.1 h5).resolve_left ha0
    linarith
  have hy : y₁ = y₀ := by simp only [y₁, y₀, hd1, Real.log_one, ofReal_zero, add_zero]
  have hr0 : r = 0 := by
    have h4 : (r : ℂ) = 0 := by rw [hy] at hrel; linear_combination -hrel
    exact_mod_cast h4
  have hi0 : ∀ᶠ ν in U, i ν = 0 := hdvd.mono fun ν h => by
    rw [hr0, zero_mul, add_zero, sub_zero, Int.natCast_dvd_natCast] at h
    exact Nat.eq_zero_of_dvd_of_lt h (hiN ν)
  -- the steps from `u_l` to `u_J`
  set b := a * V y₀ with hb
  have hb0 : b ≠ 0 := by
    refine mul_ne_zero ha0 fun h => ?_
    have h4 : exp (2 * π * I * y₀) = 1 := by
      have := Passage.tpi_ne
      unfold V at h
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right this)
    have h5 : E y₀ = 0 := by rw [E, exp_neg, h4]; simp
    rw [Passage.E_X (hKc hσ₀)] at h5
    exact exp_ne_zero _ h5
  have hstep : ∀ᶠ ν in U, ∀ q : ℕ, l ν ≤ q → q ≤ J ν →
      ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖ ≤ ‖b‖ / 2 := by
    by_contra hns
    rw [← Ultrafilter.eventually_not] at hns
    push Not at hns
    have h4 : ∀ ν, ∃ q : ℕ, (∃ q : ℕ, l ν ≤ q ∧ q ≤ J ν ∧ ‖b‖ / 2 <
        ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖) → l ν ≤ q ∧ q ≤ J ν ∧ ‖b‖ / 2 <
        ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖ := fun ν => by
      by_cases h : ∃ q : ℕ, l ν ≤ q ∧ q ≤ J ν ∧ ‖b‖ / 2 <
        ‖(J ν : ℂ) * (vis (Z ν).toCyc (q + 1) 0 (s ν) - vis (Z ν).toCyc q 0 (s ν)) - b‖
      · obtain ⟨q, hq⟩ := h; exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose q hq using h4
    have hq' := hns.mono fun ν h => hq ν h
    have hqd : Tendsto (fun ν => (q ν : ℝ) / J ν) U (𝓝 1) := by
      rw [hd1] at hdl
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdl tendsto_const_nhds ?_ ?_
      · filter_upwards [hq'] with ν h
        have : (l ν : ℝ) ≤ q ν := by exact_mod_cast h.1
        gcongr
      · filter_upwards [hq'] with ν h
        exact div_le_one_of_le₀ (by exact_mod_cast h.2.1) (by positivity)
    have h5 := hlim (j := q) (i := fun _ => 0) one_pos le_rfl (hq'.mono fun ν h => h.2.1) hqd
      (Eventually.of_forall fun _ => Nat.zero_le _)
    rw [Real.log_one, ofReal_zero, add_zero] at h5
    have h6 := V_lim (𝓕 := U) hC hS (Z := fun ν => (Z ν).toCyc) (s := s) (fun _ => 0) hk' hsb h5
    have h7 := ((hJs.mul h6).sub_const b).norm
    rw [← hb, sub_self, norm_zero] at h7
    obtain ⟨ν, h8, h9, h10⟩ := ((h7.eventually_lt_const (half_pos (norm_pos_iff.2 hb0))).and (hq'.and hsΛ)).exists
    refine absurd h8 (not_lt.2 ?_)
    have h11 := h9.2.2.le
    rw [vis_succ h10] at h11
    rw [Cyc.V, mul_assoc, mul_div_cancel₀ _ (exp_ne_zero _)]; exact h11
  obtain ⟨ν, h4, h5, h6⟩ := (hstep.and (hi0.and hsΛ)).exists
  have h7 : vis (Z ν).toCyc (J ν) 0 (s ν) = vis (Z ν).toCyc (l ν) 0 (s ν) := by
    have := hli ν
    rw [h5, add_zero] at this
    rw [vis, vis, add_zero, add_zero, heq ν, this]
  have h8 := Finset.sum_range_sub (fun q => vis (Z ν).toCyc (l ν + q) 0 (s ν)) (J ν - l ν)
  rw [Nat.add_sub_cancel' (hlJ ν).le, add_zero, h7, sub_self] at h8
  set N := J ν - l ν with hN
  have hN0 : 0 < N := Nat.sub_pos_of_lt (hlJ ν)
  have h9 : ∑ q ∈ Finset.range N, ((J ν : ℂ) * (vis (Z ν).toCyc (l ν + (q + 1)) 0 (s ν)
      - vis (Z ν).toCyc (l ν + q) 0 (s ν)) - b) = -(N * b) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h8]; simp
  have h10 := (norm_sum_le (Finset.range N) (fun q => (J ν : ℂ) * (vis (Z ν).toCyc (l ν + (q + 1)) 0 (s ν)
      - vis (Z ν).toCyc (l ν + q) 0 (s ν)) - b)).trans (Finset.sum_le_card_nsmul _ _ (‖b‖ / 2) fun q hq => by
        have := Finset.mem_range.1 hq
        exact h4 (l ν + q) (by omega) (by omega))
  rw [h9, norm_neg, norm_mul, Complex.norm_natCast, Finset.card_range, nsmul_eq_mul] at h10
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hbp := norm_pos_iff.2 hb0
  nlinarith [mul_pos hNr hbp]

/-- **Lemma 16.4** of [Jas26b], first assertion, away from the root -/
lemma distinct_annulus (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ cover) :
    ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ σ ∈ K,
      InjOn (fun l : ℕ => (f (Z.c (br (σ - Real.log J))))^[l] 0) (Iic (J * Z.n)) := by
  obtain ⟨k₀, J₀, h⟩ := visit_new (hReal := hReal) (C := C) (Λ := Λ) hC hS hK hKc
  refine ⟨k₀, J₀, fun Z hk J hJ σ hσ => ?_⟩
  have key : ∀ α α' : ℕ, α < α' → α' ≤ J * Z.n → (f (Z.c (br (σ - Real.log J))))^[α] 0
      ≠ (f (Z.c (br (σ - Real.log J))))^[α'] 0 := by
    intro α α' h1 h2 h3
    have h4 := congrArg (f (Z.c (br (σ - Real.log J))))^[J * Z.n - α'] h3
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel h2] at h4
    exact h Z hk J hJ σ hσ (J * Z.n - α' + α) (by omega) h4.symm
  intro α h1 α' h2 h3
  rcases lt_trichotomy α α' with h4 | h4 | h4
  · exact absurd h3 (key _ _ h4 h2)
  · exact h4
  · exact absurd h3.symm (key _ _ h4 h1)

end
end GeneralMultibrot.Visits
