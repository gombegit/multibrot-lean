/- Degree-d adaptation from Kaarel Kurik, mandelbrot-mlc (Apache-2.0),
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean
§17.14: full connector and bridge profiles. -/
module
public import GeneralMultibrot.ParamRayConnectorModel
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]
open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)
open GeneralMultibrot.ActualParamRayExterior
set_option maxHeartbeats 3500000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Full
variable {C Λ : ℝ}

/-- **Lemma 17.14 (the connector).** `n = X.n` is the period of `H`, `q` the number of Section 14, `γ` the smaller of the two angles of
the parameter rays that land at the root of `S`; of `γ` only (14.1) is used (`Sib.gam_bounds`, proved from the formula for `γ`). "For large
`p`" is: `k ≥ k₀` and `q ≥ K₀ U`, which holds for large `p` as `k ≥ q²`, `q → ∞` and `U = o(q)`. `T₀` is the coordinate of `c₀`; every
point `c` of the arc of the equipotential of depth `n(q-4)` through the angles in `[ϑ₀, γ]` has a coordinate `T` with
`|T - T₀| ≤ K₀ 2^{-3n}`. The constants depend on the class and on `C₂`, `C₀`, `R_T` only. -/
theorem lemma_17_14 (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀)
    (hRT : 0 < RT) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
      Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a → ∀ s : ℝ, Lem2 X s C₂ C₀ RT → ∀ q : ℕ, K₀ * X.U ≤ q → ∀ γ : ℝ, ϑ₀ < γ →
      γ - ϑ₀ < (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ)) →
      ∃ T₀ : ℂ, RT < ‖T₀‖ ∧ coord X.Y.ψ T₀ = rayPt Φ X.n ϑ₀ (q - 4) ∧ ‖T₀ - q‖ ≤ K₀ * X.U ∧
        ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n x (q - 4) ∧ ‖T - T₀‖ ≤ K₀ * (Deg.d : ℝ) ^ (-(3 * X.n : ℝ)) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hr := Visits.rad_pos (Λ := Λ)
  set K := 128 * π * C₂ ^ 2 * C₀ with hK
  have hK0 : 0 < K := by positivity
  set κ := min (rad Λ) (min (1 / C₀) (min (1 / (2 * RT)) (min (1 / (32 * K)) (Real.exp Λ / 8)))) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨k₁, K₁, hK₁, h1⟩ := (prop_17_13 hReal hC hS hE).1
  obtain ⟨k₂, K₂, hK₂, h2⟩ := vp_small hReal hC hS hE hκ0
  have hKp : 0 < 8 * π * K := by positivity
  refine ⟨max k₁ k₂, K₁ + K₂ + 5 + 8 * π * K, by linarith, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa s L q hq γ hγ hγ1 => ?_⟩
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have hKU : 0 ≤ 8 * π * K * X.U := by positivity
  have hq' : K₁ * X.U + K₂ * X.U + 5 ≤ q := by nlinarith
  have hK₁U : 0 ≤ K₁ * X.U := by positivity
  have hK₂U : 0 ≤ K₂ * X.U := by positivity
  obtain ⟨g1, g2⟩ := h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa (q - 4) (by linarith)
  have g3 := h2 X hX ((le_max_right _ _).trans hk) (q - 4) (by linarith) true
  set v := X.vp true ((q : ℝ) - 4) with hv
  simp only [hκ, lt_min_iff] at g3
  obtain ⟨v1, v2, v3, v4, v5⟩ := g3
  rw [lt_div_iff₀ hC₀] at v2
  rw [lt_div_iff₀ (by positivity)] at v3
  rw [lt_div_iff₀ (by positivity)] at v4
  have hn : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
  have hq1 : 1 ≤ (q : ℝ) - 4 := by linarith
  have hnq : 1 ≤ X.n * ((q : ℝ) - 4) := by nlinarith
  -- the potential
  set G₀ : ℝ := (Deg.d : ℝ) ^ (1 - X.n * ((q : ℝ) - 4)) with hG₀
  have hDeg : (0:ℝ)<Deg.d := by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  have hG0 : 0 < G₀ := by positivity
  have hG1 : G₀ ≤ 1 := by rw [hG₀]; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) (by linarith)
  have hc0 : X.Y.ψ (exp v) = rayG Φ ϑ₀ G₀ := g1
  have hM : X.Y.ψ (exp v) ∉ (multibrotSet Deg.d) := by rw [hc0]; exact rayG_notMem P.ext _ hG0
  have hv0 : v ≠ 0 := fun h => by
    rw [h, div_zero, zero_sub, norm_neg] at g2
    have : ‖(((q : ℝ) - 4 : ℝ) : ℂ)‖ = q - 4 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
    rw [this] at g2; linarith
  have hvn := norm_pos_iff.2 hv0
  have hT0n : ‖2 * π * I / v‖ = 2 * π / ‖v‖ := by simp [abs_of_pos Real.pi_pos]
  have hT0 : RT < ‖2 * π * I / v‖ := by rw [hT0n, lt_div_iff₀ hvn]; nlinarith
  have e0 : 2 * π * I / (2 * π * I / v) = v := by
    have h1 := I_ne_zero
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  obtain ⟨m, hm, hmc⟩ := near_M Wa L hC₂ hC₀ v1 hv0 hT0 (by linarith) hM
  have hre : 0 ≤ v.re := by
    by_contra! h
    exact hM (Wa.sub (mem_image_of_mem _ (by rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]; exact h)))
  set t : ℝ := (Deg.d : ℝ) ^ (-(3 * X.n : ℝ)) with ht
  have ht0 : 0 < t := by positivity
  have ht8 : t ≤ 1 / 8 := by
    have : t ≤ (Deg.d : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) (by linarith)
    refine this.trans ((Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) (by exact_mod_cast Deg.hd : (2:ℝ)≤Deg.d) (by norm_num : (-3:ℝ)≤0)).trans ?_)
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hGt : (Deg.d:ℝ) * (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ)) = t * G₀ := by
    have : (Deg.d:ℝ) * (Deg.d:ℝ) ^ (-(X.n * (q - 1) : ℝ)) = (Deg.d:ℝ) ^ (1 : ℝ) * (Deg.d:ℝ) ^ (-(X.n * (q - 1) : ℝ)) := by rw [Real.rpow_one]
    rw [this, ht, hG₀, ← Real.rpow_add hDeg, ← Real.rpow_add hDeg]; congr 1; ring
  refine ⟨2 * π * I / v, hT0, by rw [coord, e0]; exact g1, ?_, fun x hx => ?_⟩
  · have h3 : ‖(((q : ℝ) - 4 : ℝ) : ℂ) - q‖ = 4 := by
      rw [show (((q : ℝ) - 4 : ℝ) : ℂ) - q = -4 by push_cast; ring]; norm_num
    have h4 := norm_sub_le_norm_sub_add_norm_sub (2 * π * I / v) (((q : ℝ) - 4 : ℝ) : ℂ) q
    rw [h3] at h4
    have h5 : K₁ * X.U + 4 ≤ (K₁ + K₂ + 5 + 8 * π * K) * X.U := by nlinarith
    linarith
  · have hx0 : |x - ϑ₀| ≤ (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ)) := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h3 : 2 * π * |x - ϑ₀| ≤ π * t * G₀ := by
      have := mul_le_mul_of_nonneg_left hx0 (by positivity : (0 : ℝ) ≤ 2 * π)
      calc _ ≤ _ := this
        _ = π * (2 * (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ))) := by ring
        _ ≤ π * ((Deg.d:ℝ) * (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ))) := by
          gcongr
          exact_mod_cast Deg.hd
        _ = _ := by rw [hGt]; ring
    have h4 : π * t ≤ 1 / 2 := (mul_le_mul hpi4.le ht8 ht0.le (by norm_num)).trans (by norm_num)
    have h5 := koebe_ray P.ext hG0 hG1 (x₀ := ϑ₀) (x := x) (h3.trans (by linarith [mul_le_mul_of_nonneg_right h4 hG0.le])) hm
    have h6 : 2 * π * |x - ϑ₀| / G₀ ≤ π * t := by rw [div_le_iff₀ hG0]; exact h3
    rw [← hc0] at h5
    have h7 : ‖rayG Φ x G₀ - X.Y.ψ (exp v)‖ ≤ 16 * (π * t) * (C₂ * s * (C₀ * ‖v‖ ^ 2)) :=
      h5.trans (mul_le_mul (mul_le_mul_of_nonneg_left h6 (by norm_num)) hmc (norm_nonneg _) (by positivity))
    obtain ⟨T, t1, t2, t3⟩ := move_T P.inj L hC₂ hRT hv0 hre (by linarith) hK0 (by linarith) v5.le
      (v1.le.trans (min_le_left _ _)) ht0 (by linarith) (c := rayG Φ x G₀) (by
        have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ 8 * C₂)
        refine h8.trans (le_of_eq ?_)
        rw [hK]; ring)
    refine ⟨T, t1, t2, t3.trans (mul_le_mul_of_nonneg_right (by linarith) ht0.le)⟩

/-! ## Bridges: the forms in which the results are consumed -/

/-- **The fields `ray₀`, `ray₁`, `connector` of `Crossing.Inputs`** (`MLC/Crossing.lean`), from 17.13 and 17.14, with one constant `K₀`, which
may be replaced by any larger one. `ψ = ψ_H`, `n` the period, `U = 1 + log²(2p)`. -/
theorem crossing_fields (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀)
    (hRT : 0 < RT) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
      Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a →
      (∀ d : ℝ, K * X.U ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n ϑ₀ d ∧ ‖T - d‖ ≤ K * X.U) ∧
      (∀ d : ℝ, K * X.U ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n ϑ₁ d ∧ ‖T + d‖ ≤ d / 2) ∧
      ∀ s : ℝ, Lem2 X s C₂ C₀ RT → ∀ q : ℕ, K * X.U ≤ q → ∀ γ : ℝ, ϑ₀ < γ → γ - ϑ₀ < (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ)) →
        ∃ T₀ : ℂ, RT < ‖T₀‖ ∧ coord X.Y.ψ T₀ = rayPt Φ X.n ϑ₀ (q - 4) ∧ ‖T₀ - q‖ ≤ K * X.U ∧
          ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, RT < ‖T‖ ∧ coord X.Y.ψ T = rayPt Φ X.n x (q - 4) ∧ ‖T - T₀‖ ≤ K * (Deg.d : ℝ) ^ (-(3 * X.n : ℝ)) := by
  have hpi := Real.pi_gt_three
  obtain ⟨k₁, K₁, hK₁, h1⟩ := (prop_17_13 hReal hC hS hE).1
  obtain ⟨k₂, K₂, hK₂, h2⟩ := (prop_17_13 hReal hC hS hE).2 (1 / 2) (by norm_num)
  obtain ⟨k₃, K₃, hK₃, h3⟩ := lemma_17_14 hReal hC hS hE hC₂ hC₀ hRT
  obtain ⟨k₄, K₄, hK₄, h4⟩ := vp_small hReal hC hS hE (κ := 1 / RT) (by positivity)
  refine ⟨max (max k₁ k₂) (max k₃ k₄), K₁ + K₂ + K₃ + K₄, by linarith, fun K hK X hX hk Φ ϑ₀ ϑ₁ a P Wa => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have hU0 : 0 < X.U := by linarith
  have mul : ∀ t, t ≤ K → t * X.U ≤ K * X.U := fun t ht => mul_le_mul_of_nonneg_right ht hU0.le
  have big : ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 / RT → RT < ‖2 * π * I / v‖ ∧ 2 * π * I / (2 * π * I / v) = v := fun v hv h => by
    have hvn := norm_pos_iff.2 hv
    constructor
    · have : ‖2 * π * I / v‖ = 2 * π / ‖v‖ := by simp [abs_of_pos Real.pi_pos]
      rw [this, lt_div_iff₀ hvn]
      rw [lt_div_iff₀ hRT] at h
      nlinarith
    · have h1 := I_ne_zero
      have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun s L q hq γ hγ hγ1 => ?_⟩
  · obtain ⟨g1, g2⟩ := h1 X hX hk.1.1 Φ ϑ₀ ϑ₁ a P Wa d ((mul K₁ (by linarith)).trans hd)
    have g3 := h4 X hX hk.2.2 d ((mul K₄ (by linarith)).trans hd) true
    have hv0 : X.vp true d ≠ 0 := fun h => by
      have h5 := (h2 X hX hk.1.2 Φ ϑ₀ ϑ₁ a P Wa d ((mul K₂ (by linarith)).trans hd)).2
      have hd1 : (K₁ + K₂ + K₃ + K₄) * X.U ≤ d := (mul _ hK).trans hd
      have h6 : 0 < d := lt_of_lt_of_le (by positivity) hd1
      rw [h, div_zero, zero_sub, norm_neg, norm_real, Real.norm_of_nonneg h6.le] at g2
      nlinarith [mul_pos (by linarith : 0 < K₂ + K₃ + K₄) hU0]
    obtain ⟨b1, b2⟩ := big _ hv0 g3
    exact ⟨_, b1, by rw [coord, b2]; exact g1, g2.trans (mul K₁ (by linarith))⟩
  · obtain ⟨g1, g2⟩ := h2 X hX hk.1.2 Φ ϑ₀ ϑ₁ a P Wa d ((mul K₂ (by linarith)).trans hd)
    have g3 := h4 X hX hk.2.2 d ((mul K₄ (by linarith)).trans hd) false
    have hv0 : X.vp false d ≠ 0 := fun h => by
      have hd1 : (K₁ + K₂ + K₃ + K₄) * X.U ≤ d := (mul _ hK).trans hd
      have h6 : 0 < d := lt_of_lt_of_le (by positivity) hd1
      rw [h, div_zero, zero_add, norm_real, Real.norm_of_nonneg h6.le] at g2
      linarith
    obtain ⟨b1, b2⟩ := big _ hv0 g3
    exact ⟨_, b1, by rw [coord, b2]; exact g1, by linarith⟩
  · obtain ⟨T₀, a1, a2, a3, a4⟩ := h3 X hX hk.2.1 Φ ϑ₀ ϑ₁ a P Wa s L q ((mul K₃ (by linarith)).trans hq) γ hγ hγ1
    refine ⟨T₀, a1, a2, a3.trans (mul K₃ (by linarith)), fun x hx => ?_⟩
    obtain ⟨T, b1, b2, b3⟩ := a4 x hx
    exact ⟨T, b1, b2, b3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

/-- **The field `start` of `Chains.Ray`** (`MLC/Chains.lean`): the start `d = q - 4` of the ray of angle `γ` has the coordinate `q + τ` with
`|τ| ≤ K₀ U`. (`Chains.At R_T q (coord ψ_H) c (q-4) τ` is the first two conjuncts, with `c d = rayPt Φ n γ d`.) -/
theorem ray_start (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {C₂ C₀ RT : ℝ} (hC₂ : 1 ≤ C₂) (hC₀ : 0 < C₀)
    (hRT : 0 < RT) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ),
      Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a → ∀ s : ℝ, Lem2 X s C₂ C₀ RT → ∀ q : ℕ, K₀ * X.U ≤ q → ∀ γ : ℝ, ϑ₀ < γ →
      γ - ϑ₀ < (Deg.d : ℝ) ^ (-(X.n * (q - 1) : ℝ)) →
      ∃ τ : ℂ, (RT < ‖(q : ℂ) + τ‖ ∧ rayPt Φ X.n γ (q - 4) = coord X.Y.ψ (q + τ)) ∧ ‖τ‖ ≤ K₀ * X.U := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := lemma_17_14 hReal hC hS hE hC₂ hC₀ hRT
  refine ⟨k₀, 2 * K₀, by linarith, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa s L q hq γ hγ hγ1 => ?_⟩
  have hU := X.one_le
  have hKU : 0 ≤ K₀ * X.U := by positivity
  obtain ⟨T₀, -, -, h3, h4⟩ := H X hX hk Φ ϑ₀ ϑ₁ a P Wa s L q (by linarith) γ hγ hγ1
  obtain ⟨T, h5, h6, h7⟩ := h4 γ ⟨hγ.le, le_rfl⟩
  have h8 : (Deg.d : ℝ) ^ (-(3 * X.n : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) (by
    have : (0 : ℝ) ≤ X.n := Nat.cast_nonneg _
    linarith)
  refine ⟨T - q, ⟨by rwa [add_sub_cancel], by rw [add_sub_cancel, h6]⟩, ?_⟩
  have h9 := norm_sub_le_norm_sub_add_norm_sub T T₀ q
  have h10 : K₀ * (Deg.d : ℝ) ^ (-(3 * X.n : ℝ)) ≤ K₀ * X.U := mul_le_mul_of_nonneg_left (h8.trans hU) (by linarith)
  linarith

/-- **The field `tail` of `Chains.Ray`**: Proposition 17.11(b), (c) (with 17.12) applied to the satellite component `S = X`, of period `nq`.
`γ` is the smaller angle of `S`; the point of depth `nd` on its ray is the one of depth `(nq)(d/q)`. -/
theorem ray_tail (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (γ γ' : ℝ) (a : ℂ), Par X Φ γ γ' → Wk X Φ γ γ' a →
      ∀ n q : ℕ, X.n = n * q → 0 < q → ∀ d : ℝ, K₀ * X.U * q ≤ d →
        ∃ w : ℂ, ‖w‖ ≤ (π + 1 / 4) / ⌊d / q / 2⌋₊ ∧ rayPt Φ n γ d = X.Y.ψ (exp w) := by
  obtain ⟨k₁, K₁, hK₁, h1⟩ := prop_17_12 hReal hC hS hE
  obtain ⟨k₂, K₂, hK₂, h2⟩ := prop_17_11_ab hReal hC hS hE (δ := 1 / 4) (by norm_num)
  refine ⟨max k₁ k₂, max K₁ K₂, hK₁.trans (le_max_left _ _), fun X hX hk Φ γ γ' a P Wa n q hn hq d hd => ?_⟩
  have hU : 0 ≤ X.U := by linarith [X.one_le]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : max K₁ K₂ * X.U ≤ d / q := by rwa [le_div_iff₀ hq0]
  have m1 := (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU).trans hd'
  have m2 := (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU).trans hd'
  refine ⟨X.vp true (d / q), (h2 X hX ((le_max_right _ _).trans hk) _ m2 true _ rfl).2.2.2.1, ?_⟩
  have h3 := ((h1 X hX ((le_max_left _ _).trans hk) Φ γ γ' a P Wa).1 _ m1).1
  rw [← show X.cpt true (d / q) = X.Y.ψ (exp (X.vp true (d / q))) from rfl, h3, rayPt, rayPt, hn]
  congr 2
  push_cast; field_simp

/-- `SiblingPassage.posW` -/
noncomputable def posW (σ : ℝ) (a : ℂ) : ℂ := -(1 / 2) - 1 / (2 * π * I) * (Real.log σ + ell (-σ * a) - ell a)

/-- **The field `h1710` of `SiblingPassage.Fam`**: (17.2) for the point of depth `ns` on the external ray of angle `2^{n-1}ϑ₀`, which is `w⁺`
by 17.12. -/
theorem h1710 (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∀ K : Set (ℝ × ℂ), IsCompact K → K ⊆ {t | 0 < t.1 ∧ ‖t.2‖ * max 1 t.1 < 2 * π} → ∀ δ : ℝ, 0 < δ →
    ∃ k₀ : ℕ, ∃ K₀ : ℝ, ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ → Wk X Φ ϑ₀ ϑ₁ a →
      ∀ J : ℕ, K₀ * X.U ≤ J → ∀ (s : ℝ) (v : ℂ), (s / J, (J : ℂ) * v) ∈ K → X.G v 0 < (Deg.d : ℝ) ^ (-(X.n * s)) ∧
        ‖(X.B v (dp ((Deg.d : ℝ) ^ (X.n - 1) * ϑ₀) (X.n * s)) - (cp X.Y).u J v) / (cp X.Y).e J v - posW (s / J) (J * v)‖ ≤ δ := by
  intro K hK hKD δ hδ
  obtain ⟨k₁, K₁, hK₁, h1⟩ := prop_17_12 hReal hC hS hE
  obtain ⟨k₂, K₂, hK₂, h2⟩ := prop_17_10 hReal hC hS hE hK hKD hδ
  refine ⟨max k₁ k₂, K₂, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa J hJ s v hv => ?_⟩
  obtain ⟨m, hm⟩ := (h1 X hX ((le_max_left _ _).trans hk) Φ ϑ₀ ϑ₁ a P Wa).2.1
  obtain ⟨g1, g2, -, g4, -⟩ := h2 X hX ((le_max_right _ _).trans hk) J hJ true s v hv
  refine ⟨g2, ?_⟩
  have e : X.B v (dp ((Deg.d : ℝ) ^ (X.n - 1) * ϑ₀) (X.n * s)) = X.w true v s :=
    (X.bot v g1).congr rfl g2 ⟨-m, by rw [hm]; push_cast; ring⟩
  rw [e]
  exact g4

end Full
end GeneralMultibrot.ParamRays
