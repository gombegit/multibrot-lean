/- Degree-neutral actual root-turn estimates adapted from Kaarel Kurik, MLC/TwoCoords.lean,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.PassageFinal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.Passage
structure Base (c : Comp) (C : ℝ) (j₀ : ℕ) : Prop where
  C_pos : 0 < C
  big : 2000 * C0 ≤ j₀
  est : ∀ j, j₀ ≤ j → Est c j 0 (1 / 400)
  inn : ∀ j, j₀ ≤ j → ∀ x ∈ ball (0 : ℂ) (1 / 200),
    ‖c.A (j + 1) 0 (c.F 0 (c.ch j 0 x)) - c.Ax j 0 x‖ ≤ C / j ^ 2
  out : ∀ j, j₀ ≤ j → ∀ x ∈ ball (-1 / 2 : ℂ) (1 / 200),
    (∃ y ∈ ball (-1 / 2 : ℂ) (1 / 50), c.F 0 (c.ch (j + 1) 0 x) = c.ch j 0 y) ∧
      ‖c.b j 0 (c.F 0 (c.ch (j + 1) 0 x)) - c.bx (j + 1) 0 x‖ ≤ C / j ^ 2
  shift : ∀ j, j₀ ≤ j → ∀ x : ℂ, ‖x‖ < 1 / 50 ∨ ‖x - (-1 / 2)‖ < 1 / 50 →
    ‖c.A j 0 (c.ch j 0 x) - c.A (j + 1) 0 (c.ch j 0 x) - 1‖ ≤ C / j ^ 2
  contr : ∀ j, j₀ ≤ j → ∀ p : ℂ, p = 0 ∨ p = 1 → ∀ x : ℂ, ‖x - p‖ ≤ 1 / 50 →
    ∃ y, c.F 0 (c.ch j 0 x) = c.ch (j + 1) 0 y ∧ ‖y - p‖ ≤ (1 - 1 / (2 * j)) * ‖x - p‖

lemma C0_ge : 1 ≤ C0 := by unfold C0; linarith [Real.exp_pos (2 * π)]

lemma D_diff {c : Comp} {j : ℕ} (hF : Differentiable ℂ (c.F 0)) : Differentiable ℂ (c.D j 0) := by
  have h1 : Differentiable ℂ (c.ch j 0) := fun x => (c.ch_deriv j 0 x).differentiableAt
  exact ((hF.comp h1).sub h1).div_const _

lemma g_shift (s : ℂ) (hs : ‖s‖ ≤ 1 / 50) : ‖g 0 s - g 0 0 + s‖ ≤ 0.127 * ‖s‖ := by
  have h1 : ‖(2 * π * I * s : ℂ)‖ = 2 * π * ‖s‖ := by rw [norm_mul, norm_tpi]
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_three
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := 2 * π * I * s) (by rw [h1]; nlinarith [norm_nonneg s])
  have hne := tpi_ne
  have e : g 0 s - g 0 0 + s = -(exp (2 * π * I * s) - 1 - 2 * π * I * s) / (2 * π * I) := by
    rw [g_zero, g_zero, mul_zero, Complex.exp_zero]; field_simp; ring
  rw [e, norm_div, norm_neg, norm_tpi, div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  rw [h1]
  have : 2 * π * ‖s‖ ≤ 0.126 := by nlinarith [norm_nonneg s]
  nlinarith [norm_nonneg s, mul_nonneg Real.pi_pos.le (norm_nonneg s)]

lemma contr_aux {c : Comp} {j : ℕ} {δ : ℝ} (h : Est c j 0 δ) (hj : (1 : ℝ) ≤ j)
    (hD : ∀ x : ℂ, ‖x‖ ≤ 2 → ‖j * c.D j 0 x - g 0 x‖ ≤ 1 / 1000) {p : ℂ} (hp : p = 0 ∨ p = 1) {x : ℂ}
    (hx : ‖x - p‖ ≤ 1 / 50) :
    ∃ y, c.F 0 (c.ch j 0 x) = c.ch (j + 1) 0 y ∧ ‖y - p‖ ≤ (1 - 1 / (2 * j)) * ‖x - p‖ := by
  have hj0 : (0 : ℝ) < j := by linarith
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj0.ne'
  have hp1 : ‖p‖ ≤ 1 := by rcases hp with rfl | rfl <;> simp
  set D := c.D j 0 with hDdef
  set η := D 1 - D 0 with hη
  have hgper : g 0 1 = g 0 0 := by
    rw [g_zero, g_zero, mul_one, mul_zero, Complex.exp_two_pi_mul_I, Complex.exp_zero]
  -- the error term
  set E : ℂ → ℂ := fun x => j * D x - g 0 x with hE
  have hgd : Differentiable ℂ (g 0) := by unfold g; fun_prop
  have hEd : Differentiable ℂ E := ((D_diff h.diff).const_mul _).sub hgd
  have hEs : ‖E x - E p‖ ≤ 2 / 1000 * ‖x - p‖ := by
    have hm : MapsTo E (ball p 1) (closedBall (E p) (2 / 1000)) := fun z hz => by
      have h1 : ‖z‖ ≤ 2 := by
        rw [mem_ball, dist_eq_norm] at hz
        have := norm_le_norm_add_norm_sub' z p; linarith
      rw [mem_closedBall, dist_eq_norm]
      calc ‖E z - E p‖ ≤ ‖E z‖ + ‖E p‖ := norm_sub_le _ _
        _ ≤ 1 / 1000 + 1 / 1000 := add_le_add (hD z h1) (hD p (by linarith))
        _ = _ := by norm_num
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hEd.differentiableOn hm
      (z := x) (by rw [mem_ball, dist_eq_norm]; linarith)
    rwa [dist_eq_norm, dist_eq_norm, div_one] at this
  have hηs : ‖η‖ ≤ 2 / 1000 / j := by
    rw [le_div_iff₀ hj0]
    have e : (j : ℂ) * η = E 1 - E 0 := by simp only [hE, hη, hgper]; ring
    have e2 : ‖η‖ * j = ‖E 1 - E 0‖ := by rw [← e, norm_mul, Complex.norm_natCast, mul_comm]
    rw [e2]
    calc _ ≤ ‖E 1‖ + ‖E 0‖ := norm_sub_le _ _
      _ ≤ 1 / 1000 + 1 / 1000 := add_le_add (hD 1 (by simp)) (hD 0 (by simp))
      _ = _ := by norm_num
  set s := x - p with hs
  have hgs : g 0 x - g 0 p = g 0 s - g 0 0 := by
    rcases hp with rfl | rfl
    · rw [hs, sub_zero]
    · have : 2 * π * I * x = 2 * π * I * s + 2 * π * I := by rw [hs]; ring
      rw [hgper, g_zero, g_zero s, this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set θ := (g 0 s - g 0 0 + s) + (E x - E p) with hθ
  have hθs : ‖θ‖ ≤ 0.129 * ‖s‖ := by
    refine (norm_add_le _ _).trans ?_
    have := g_shift s hx
    linarith
  have hDx : D x - D p = (-s + θ) / j := by
    rw [eq_div_iff hjc]
    have : (j : ℂ) * (D x - D p) = (g 0 x - g 0 p) + (E x - E p) := by simp only [hE]; ring
    rw [mul_comm, this, hgs, hθ]; ring
  have hpη : D p - D 0 = p * η := by rcases hp with rfl | rfl <;> simp [hη]
  have h1η : (1 + η) ≠ 0 := by
    intro h0
    have h1 : η = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one, le_div_iff₀ hj0] at hηs
    linarith
  have hη1 : 1 - 2 / 1000 / j ≤ ‖1 + η‖ := by
    have := norm_sub_le (1 + η) η
    rw [add_sub_cancel_right, norm_one] at this; linarith
  refine ⟨(x + D x - D 0) / (1 + η), ?_, ?_⟩
  · rw [h.F_ch, h.ch_succ]
    congr 1
    have e : 1 + c.D j 0 1 - c.D j 0 0 = 1 + η := by rw [hη]; ring
    rw [e, mul_div_cancel₀ _ h1η]; ring
  · have e : (x + D x - D 0) / (1 + η) - p = (s * (1 - 1 / j) + θ / j) / (1 + η) := by
      rw [div_sub' h1η]
      congr 1
      have : D x = D p + (-s + θ) / j := by rw [← hDx]; ring
      have h2 : D p = D 0 + p * η := by rw [← hpη]; ring
      rw [this, h2]; field_simp; rw [hs]; ring
    have hji : 1 / (j : ℝ) ≤ 1 := by rw [div_le_iff₀ hj0]; linarith
    have hji0 : 0 < 1 / (j : ℝ) := by positivity
    have h3 : ‖s * (1 - 1 / j) + θ / j‖ ≤ (1 - 0.871 * (1 / j)) * ‖s‖ := by
      refine (norm_add_le _ _).trans ?_
      have e1 : (1 - 1 / j : ℂ) = ((1 - 1 / j : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, e1, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div, Complex.norm_natCast]
      have : ‖θ‖ / j ≤ 0.129 * ‖s‖ * (1 / j) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hθs hji0.le
      nlinarith
    have hη2 : 1 - 2 / 1000 * (1 / j) ≤ ‖1 + η‖ := by
      have : (2 / 1000 / j : ℝ) = 2 / 1000 * (1 / j) := by ring
      linarith
    have h4 : 0 < ‖1 + η‖ := by linarith
    rw [e, norm_div, div_le_iff₀ h4]
    refine h3.trans ?_
    have e5 : 1 - 1 / (2 * (j : ℝ)) = 1 - 1 / 2 * (1 / j) := by field_simp
    rw [e5]
    set q := 1 / (j : ℝ)
    have h6 : (1 - 0.871 * q) ≤ (1 - 1 / 2 * q) * ‖1 + η‖ := by
      have : (1 - 1 / 2 * q) * (1 - 2 / 1000 * q) ≤ (1 - 1 / 2 * q) * ‖1 + η‖ :=
        mul_le_mul_of_nonneg_left hη2 (by linarith)
      nlinarith
    calc _ ≤ ((1 - 1 / 2 * q) * ‖1 + η‖) * ‖s‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
      _ = _ := by ring

/-- The constants of `Base` are uniform over the family. -/
theorem exists_base {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r) :
    ∃ C : ℝ, ∃ j₀ k₀ : ℕ, 0 < C ∧ 2000 * C0 ≤ j₀ ∧ ∀ i, k₀ ≤ (S i).k → Base (S i) C j₀ := by
  obtain ⟨C, hC, h6⟩ := lemma_16_6
  obtain ⟨k₁, j₁, hj₁, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  obtain ⟨k₂, j₂, hj₂, h2⟩ := prop_16_5a H Real.pi_pos (by linarith [Real.pi_pos]) 2 (δ := 1 / 1000) (by norm_num)
  obtain ⟨j₃, hj₃⟩ := exists_nat_gt (2000 * C0)
  have hC0 := C0_ge
  have h3 : (2000 * C0 : ℝ) ≤ (max j₁ (max j₂ j₃) : ℕ) :=
    hj₃.le.trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨128 * C * C0 ^ 2, max j₁ (max j₂ j₃), max k₁ k₂, by positivity, h3, fun i hi => ?_⟩
  have hest : ∀ j, max j₁ (max j₂ j₃) ≤ j → Est (S i) j 0 (1 / 400) := fun j hj =>
    (h1 i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj) 0 (by simp [cw_pos.le])).2
  have hbig : ∀ j, max j₁ (max j₂ j₃) ≤ j → 2000 * C0 ≤ j := fun j hj => h3.trans (by exact_mod_cast hj)
  refine ⟨by positivity, h3, hest, fun j hj x hx => ?_, fun j hj x hx => ?_, fun j hj x hx => ?_, fun j hj p hp x hx => ?_⟩
  · have hb := hbig j hj
    exact ((hest j hj).step_in (hest (j + 1) (by omega)) h6 (by linarith) hb hx).2
  · have hb := hbig j hj
    exact (hest j hj).step_out h6 (by linarith) hb hx
  · have hb := hbig j hj
    have hj0 : (0 : ℝ) < j := by linarith
    have h := hest j hj
    obtain ⟨Φ, -, hΦ⟩ := h.exists_prim
    have hxN : x ∈ Nn := by rcases hx with hx | hx
                            · exact mem_zero (by linarith)
                            · exact mem_half (by linarith)
    have m1 : (S i).ch j 0 x ∈ (S i).ch j 0 '' Nn := mem_image_of_mem _ hxN
    have m3 : (S i).u (j + 1) 0 ∈ (S i).ch j 0 '' Nn := by
      rw [h.u_succ]; exact mem_image_of_mem _ (mem_zero (by linarith [h.small_D hj0 hb (x := 0) (by simp)]))
    have i2 := h.step_int h6 hj0 (by linarith) zero_mem_Nn
    have hFu : (S i).F 0 ((S i).ch j 0 0) = (S i).u (j + 1) 0 := by
      rw [Est.ch_zero, Comp.u, Comp.u, Function.iterate_succ_apply']
    rw [hFu, Est.ch_zero, hΦ _ Est.u_mem _ m3] at i2
    rw [Comp.A, Comp.A, hΦ _ Est.u_mem _ m1, hΦ _ m3 _ m1]
    have e : Φ ((S i).ch j 0 x) - Φ ((S i).u j 0) - (Φ ((S i).ch j 0 x) - Φ ((S i).u (j + 1) 0)) - 1
        = Φ ((S i).u (j + 1) 0) - Φ ((S i).u j 0) - 1 := by ring
    rw [e]
    refine i2.trans ?_
    gcongr; norm_num
  · have hb := hbig j hj
    refine contr_aux (hest j hj) (by linarith) (fun x hx => ?_) hp hx
    have := (h2 i ((le_max_right _ _).trans hi) j ((le_max_left _ _).trans ((le_max_right _ _).trans hj)) 0
      (by simp; linarith [Real.pi_pos])).2.2 x hx
    simpa using this

end GeneralMultibrot.SatelliteTwoCoords
