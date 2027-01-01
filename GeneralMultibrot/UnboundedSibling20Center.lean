/- General-degree adaptation of Kurik Sibling20 critical center, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedSibling20Sheets
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling20
open UnboundedNearRoot (f)
open UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp Est C0 cw Nn)
open GeneralMultibrot.SatelliteChains (ll JJ)
open ElementarySchottkyConsequences
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
lemma posU_small {σ : ℝ} (h0 : 999 / 1000 ≤ σ) (h1 : σ ≤ 1) : ‖posU σ 0‖ ≤ 1 / 1000 := by
  have hσ : 0 < σ := by linarith
  have e : posU σ 0 = -(1 / (2 * π * I) * (Real.log σ : ℂ)) := by
    simp only [posU, mul_zero, add_sub_cancel_right]
  rw [e, norm_neg, norm_mul, norm_div, norm_one, Passage.norm_tpi, Complex.norm_real, Real.norm_eq_abs]
  have h2 : Real.log σ ≤ 0 := Real.log_nonpos hσ.le h1
  have h3 : 1 - σ⁻¹ ≤ Real.log σ := Real.one_sub_inv_le_log_of_pos hσ
  have h4 : σ⁻¹ ≤ 1000 / 999 := by rw [inv_le_comm₀ hσ (by norm_num)]; linarith
  rw [abs_of_nonpos h2]
  have hπ := Real.pi_gt_three
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

lemma lv_small (hL : Lg S L) {x : ι → ℂ} (hx : ∀ᶠ i in L, ((S i).q : ℝ) * ‖x i‖ ≤ 8 * π) :
    Tendsto (fun i => (ll (S i).q : ℂ) * x i) L (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun i => 8 * π * ((S i).q : ℝ) ^ (-(9 / 10 : ℝ))) L (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp hL.qr).const_mul (8 * π)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h1
  filter_upwards [hx, hL.qr.eventually_gt_atTop 0] with i a1 a2
  have e : ((S i).q : ℝ) ^ (1 / 10 : ℝ) / (S i).q = ((S i).q : ℝ) ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_sub_one a2.ne']; norm_num
  rw [norm_mul, Complex.norm_natCast]
  have h2 := SibP.ll_le (S i).q
  calc (ll (S i).q : ℝ) * ‖x i‖ ≤ ((S i).q : ℝ) ^ (1 / 10 : ℝ) * ‖x i‖ := by gcongr
    _ = ((S i).q : ℝ) ^ (1 / 10 : ℝ) / (S i).q * ((S i).q * ‖x i‖) := by field_simp
    _ ≤ ((S i).q : ℝ) ^ (1 / 10 : ℝ) / (S i).q * (8 * π) := by gcongr
    _ = _ := by rw [e]; ring

/-- The origins `u_y`, `(1 - 1/1000) l ≤ y ≤ l`, in the chart at the turn `l`, by (16.3). -/
lemma chart_l (H : Fam S r) (hL : Lg S L) : ∀ᶠ i in L, ∀ (v : ℂ) (y : ℕ), ((S i).q : ℝ) * ‖v‖ ≤ 8 * π →
    (999 / 1000 : ℝ) * ll (S i).q ≤ y → y ≤ ll (S i).q →
    ‖pos (S i).comp (ll (S i).q) v ((S i).comp.u y v)‖ ≤ 1 / 500 ∧
    ‖(S i).comp.e y v / (S i).comp.e (ll (S i).q) v - 1‖ ≤ 1 / 1000 := by
  have key : ∀ᶠ i in L, ∀ x : ℂ × ℕ, (((S i).q : ℝ) * ‖x.1‖ ≤ 8 * π ∧ (999 / 1000 : ℝ) * ll (S i).q ≤ x.2 ∧
      x.2 ≤ ll (S i).q) →
      ‖pos (S i).comp (ll (S i).q) x.1 ((S i).comp.u x.2 x.1)‖ ≤ 1 / 500 ∧
      ‖(S i).comp.e x.2 x.1 / (S i).comp.e (ll (S i).q) x.1 - 1‖ ≤ 1 / 1000 := by
    refine by_ultra fun U hU x hx => ?_
    have hL' := hL.mono hU
    obtain ⟨σ, hσ, hlim⟩ := (isCompact_Icc (a := (999 / 1000 : ℝ)) (b := 1)).ultrafilter_le_nhds
      (U.map fun i => ((x i).2 : ℝ) / ll (S i).q) (by
        rw [le_principal_iff]
        show ∀ᶠ i in (U : Filter ι), ((x i).2 : ℝ) / ll (S i).q ∈ Icc (999 / 1000 : ℝ) 1
        filter_upwards [hx, hL'.l_top.eventually_gt_atTop 0] with i h1 h2
        have h3 : (0 : ℝ) < ll (S i).q := by exact_mod_cast h2
        exact ⟨by rw [le_div_iff₀ h3]; exact h1.2.1, by rw [div_le_one h3]; exact_mod_cast h1.2.2⟩)
    have hlv := lv_small hL' (hx.mono fun i h => h.1)
    obtain ⟨c1, c2⟩ := seq_posJ H hL' (j := fun i => (x i).2) (J := fun i => ll (S i).q) (by linarith [hσ.1]) hσ.2
      hL'.l_top hlim hlv
    have hp := posU_small hσ.1 hσ.2
    filter_upwards [Metric.tendsto_nhds.1 c1 (1 / 1000) (by norm_num),
      Metric.tendsto_nhds.1 c2 (1 / 1000) (by norm_num)] with i a1 a2
    rw [dist_eq_norm] at a1 a2
    have := norm_le_norm_add_norm_sub' (pos (S i).comp (ll (S i).q) (x i).1 ((S i).comp.u (x i).2 (x i).1)) (posU σ 0)
    exact ⟨by linarith, a1.le⟩
  filter_upwards [key] with i a1 v y b1 b2 b3 using a1 (v, y) ⟨b1, b2, b3⟩

lemma A_self {c : Comp} {j : ℕ} {v : ℂ} : c.A j v (c.ch j v 0) = 0 := by
  simp [Comp.A, Comp.ch, Passage.segInt]

set_option maxHeartbeats 800000 in
/-- **The critical points at the center.** At the center `c_q = ψ_H(e^{v_q})` of the sibling, `2πi/v_q = q + τ_q`,
`u_q = 0`, the points `u_{q-l+j}` with `F^{l-j}(u_{q-l+j}) = u_q = 0` lie within `1/100` of `-1/2` in the chart at `l` and
have `b_l = τ_q - j + O(1)`, for `1 ≤ j ≤ l/1000` (Proposition 16.9(a) with `j = l` and the outgoing turn `l - j`, and
Lemma 16.6 between the turns `l - j` and `l`). -/
lemma center_crit (H : Fam S r) (hL : Lg S L) {B : ℝ} {vq τq : ι → ℂ} (hT : ∀ i, Tq (S i).q (vq i) (τq i))
    (hτ : ∀ i, ‖τq i‖ ≤ B) : ∀ᶠ i in L, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ ll (S i).q / 1000 →
      pos (S i).comp (ll (S i).q) (vq i) ((S i).comp.u ((S i).q - ll (S i).q + j) (vq i)) ∈ ball (-1 / 2 : ℂ) (1 / 100) ∧
      ‖(S i).comp.b (ll (S i).q) (vq i) ((S i).comp.u ((S i).q - ll (S i).q + j) (vq i)) - (τq i - j)‖ ≤ 1 := by
  obtain ⟨c₂, C9, l₀, k₀, hc0, hc1, hC9, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, j₁, h7⟩ := Passage.lemma_16_7bc H.pass
  obtain ⟨k₂, J₂, hJ₂, hE⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  obtain ⟨C6, hC6, h6⟩ := Passage.lemma_16_6
  have hC0 := Passage.C0_pos
  have hcw := Passage.cw_pos
  have hl := hL.l_top
  have hlr : Tendsto (fun i => ((ll (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hl
  filter_upwards [hL.k_top H |>.eventually_ge_atTop (max k₀ (max k₁ k₂)), chart_l H hL,
    hlr.eventually_ge_atTop (2 * l₀ + 2 * j₁ + 2 * J₂ + 128 * C0 + 2 * B / c₂ + 4 * C9 + 2048 * C6 * C0 ^ 2 + 4),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show 0 < min (min c₂ (1 / 2)) (cw / (4 * π)) by positivity),
    hL.qr.eventually_ge_atTop (max (2 * B) (16 * π / cw)), hL.qr.eventually_gt_atTop 0] with i a0 a1 a2 a3 a4 a5 j hj1 hj2
  simp only [max_le_iff] at a0
  rw [Real.rpow_one] at a3
  have a4' := le_max_left (2 * B) (16 * π / cw)
  have a4'' := le_max_right (2 * B) (16 * π / cw)
  set l := ll (S i).q with hldef
  set q := (S i).q with hqdef
  set v := vq i
  set τ := τq i
  have hlq : (l : ℝ) ≤ q ^ (1 / 10 : ℝ) := SibP.ll_le q
  have hq0 : (0 : ℝ) < q := by exact_mod_cast a5
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hτ i)
  have hpos : 0 ≤ 2 * (l₀ : ℝ) + 2 * j₁ + 2 * J₂ + 128 * C0 + 2 * B / c₂ + 4 * C9 + 2048 * C6 * C0 ^ 2 := by positivity
  have p1 : (0 : ℝ) ≤ l₀ := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
  have p4 : 0 ≤ 2 * B / c₂ := by positivity
  have p5 : 0 ≤ 2048 * C6 * C0 ^ 2 := by positivity
  have hl0 : (4 : ℝ) ≤ l := by linarith
  have hjl : (j : ℝ) ≤ l := by linarith
  have hjl' : j ≤ l := by exact_mod_cast hjl
  set J := l - j with hJdef
  have hJr : (J : ℝ) = l - j := by rw [hJdef, Nat.cast_sub hjl']
  have hJl : (l : ℝ) / 2 ≤ J := by rw [hJr]; linarith
  -- the parameter
  have hτq : ‖τ‖ ≤ q / 2 := by have := hτ i; linarith
  obtain ⟨-, -, hqv, -⟩ := (hT i).bound hτq (by exact_mod_cast a5)
  have hlv : (l : ℝ) * ‖v‖ ≤ cw := by
    have h2 : (l : ℝ) * ‖v‖ ≤ q * ‖v‖ * (l / q) := by field_simp; rfl
    have h3 : (l : ℝ) / q ≤ cw / (4 * π) := by
      rw [div_le_iff₀ hq0]
      have := min_le_right (min c₂ (1 / 2)) (cw / (4 * π))
      nlinarith
    calc (l : ℝ) * ‖v‖ ≤ q * ‖v‖ * (l / q) := h2
      _ ≤ 4 * π * (cw / (4 * π)) := by gcongr
      _ = cw := by field_simp
  have hEst : ∀ k : ℕ, J₂ ≤ k → k ≤ l → Est (S i).comp k v (1 / 400) := fun k hk hkl => by
    refine (hE i a0.2.2 k hk v ?_).2
    have hk' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    rw [norm_mul, Complex.norm_natCast]; nlinarith [norm_nonneg v]
  have hJ₂J : J₂ ≤ J := by
    have : (J₂ : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJ₂l : J₂ ≤ l := hJ₂J.trans (Nat.sub_le _ _)
  have hEl := hEst l hJ₂l le_rfl
  have hEJ := hEst J hJ₂J (Nat.sub_le _ _)
  -- Proposition 16.9(a)
  have hqv' : (2 * π * I) / v = q + τ := hT i
  have hl₀J : l₀ ≤ J := by
    have : (l₀ : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hcq : (l : ℝ) ≤ c₂ * q := by
    have := (min_le_left (min c₂ (1 / 2)) (cw / (4 * π))).trans (min_le_left c₂ (1 / 2))
    nlinarith
  have hBl : B ≤ c₂ * (l / 2) := by
    have : 2 * B / c₂ ≤ l := by linarith
    rw [div_le_iff₀ hc0] at this; linarith
  have hτB := hτ i
  have hτJ : ‖τ - 0‖ ≤ c₂ * J := by
    rw [sub_zero]
    calc ‖τ‖ ≤ c₂ * (l / 2) := hτB.trans hBl
      _ ≤ c₂ * J := mul_le_mul_of_nonneg_left hJl hc0.le
  have hτl : ‖τ‖ ≤ c₂ * l := by
    calc ‖τ‖ ≤ c₂ * (l / 2) := hτB.trans hBl
      _ ≤ c₂ * l := mul_le_mul_of_nonneg_left (by linarith) hc0.le
  obtain ⟨x₀, ⟨⟨hx₀, hxA⟩, ⟨y₀, hy₀, hxy⟩, hb⟩, -⟩ := (h169 i a0.1 q l J hl₀J (Nat.sub_le _ _) hcq v τ hqv' hτl).1 0
    (by rw [norm_zero]; positivity) hτJ
  have hb := hb
  -- `x₀ = 0`
  have hx0 : x₀ = 0 := by
    have hj₁l : j₁ ≤ l := by
      have : (j₁ : ℝ) ≤ l := by linarith
      exact_mod_cast this
    obtain ⟨⟨hinj, -⟩, -⟩ := h7 i a0.2.1 l hj₁l v (by rw [norm_mul, Complex.norm_natCast]; linarith [hcw])
    refine hinj (ball_subset_ball (by norm_num) hx₀) (mem_ball_self (by norm_num)) ?_
    show (S i).comp.A l v ((S i).comp.ch l v x₀) = (S i).comp.A l v ((S i).comp.ch l v 0)
    rw [hxA, A_self]
  subst hx0
  have hq2l : l + l ≤ q := by
    have h1 : c₂ * q ≤ 1 / 100 / 4 * q := mul_le_mul_of_nonneg_right hc1 hq0.le
    have : (l : ℝ) + l ≤ q := by linarith
    exact_mod_cast this
  set P := (S i).comp.u (q - l + j) v with hPdef
  have hPeq : P = (S i).comp.ch J v y₀ := by
    rw [← hxy, Passage.Est.ch_zero, hPdef, Comp.u, Comp.u, ← Function.iterate_add_apply]
    congr 1; omega
  rw [hxy, ← hPeq] at hb
  have hJl' : (999 / 1000 : ℝ) * l ≤ J := by rw [hJr]; linarith
  have hq8 : (q : ℝ) * ‖v‖ ≤ 8 * π := by linarith [Real.pi_pos]
  obtain ⟨d1, d2⟩ := a1 v J hq8 hJl' (Nat.sub_le _ _)
  have hposJ : pos (S i).comp J v P = y₀ := by rw [hPeq]; exact SibP.pos_ch hEJ.he y₀
  have hposl : pos (S i).comp l v P = pos (S i).comp l v ((S i).comp.u J v) + (S i).comp.e J v / (S i).comp.e l v * y₀ := by
    rw [SibP.pos_change (J := l) hEJ.he P, hposJ]; rfl
  have hy₀' : ‖y₀ + 1 / 2‖ < 1 / 200 := by
    rw [mem_ball, dist_eq_norm] at hy₀; convert hy₀ using 2; ring
  have hy₀n : ‖y₀‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' y₀ (-1 / 2)
    have e : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have e2 : ‖y₀ - (-1 / 2)‖ = ‖y₀ + 1 / 2‖ := by ring_nf
    linarith
  have hPpos : pos (S i).comp l v P ∈ ball (-1 / 2 : ℂ) (1 / 100) := by
    rw [mem_ball, dist_eq_norm, hposl]
    have e : pos (S i).comp l v ((S i).comp.u J v) + (S i).comp.e J v / (S i).comp.e l v * y₀ - (-1 / 2)
        = pos (S i).comp l v ((S i).comp.u J v) + ((S i).comp.e J v / (S i).comp.e l v - 1) * y₀ + (y₀ + 1 / 2) := by ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_
    rw [norm_mul]
    have := mul_le_mul d2 hy₀n (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨hPpos, ?_⟩
  -- the step integrals from `u_J` to `u_l`
  have hNn : ∀ z : ℂ, ‖pos (S i).comp l v z‖ ≤ 1 / 500 → z ∈ (S i).comp.ch l v '' Nn := fun z hz =>
    ⟨pos (S i).comp l v z, Passage.ball_zero_sub (by rw [mem_ball_zero_iff]; linarith), SibP.ch_pos hEl.he z⟩
  have hPN : P ∈ (S i).comp.ch l v '' Nn :=
    ⟨pos (S i).comp l v P, Passage.ball_half_sub (ball_subset_ball (by norm_num) hPpos), SibP.ch_pos hEl.he P⟩
  have h64 : 64 * C0 ≤ (J : ℝ) := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hu : ∀ k, J ≤ k → k ≤ l → (S i).comp.u k v ∈ (S i).comp.ch l v '' Nn := fun k hk hkl => by
    have : (J : ℝ) ≤ k := by exact_mod_cast hk
    exact hNn _ (a1 v k hq8 (by linarith) hkl).1
  have hss := SibP.step_sum (C := C6) (δ' := 1 / 400) h6 hC6 (Nat.sub_le l j) hEl
    (fun k hk hkl => hEst k (hJ₂J.trans hk) hkl.le) h64 hJ0 hu hPN
  have ecast : ((l : ℕ) : ℂ) - ((J : ℕ) : ℂ) = (j : ℂ) := by rw [hJdef, Nat.cast_sub hjl']; ring
  have ecast' : ((l : ℕ) : ℝ) - ((J : ℕ) : ℝ) = (j : ℝ) := by rw [hJr]; ring
  rw [ecast, ecast'] at hss
  have e : (S i).comp.b l v P - (τ - j) = ((S i).comp.b J v P - (τ - 0)) + ((S i).comp.A J v P - (S i).comp.A l v P - j) := by
    simp only [Comp.b]; rw [show ((J : ℕ) : ℂ) = (l : ℂ) - j by rw [hJdef, Nat.cast_sub hjl']]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hb2 : C9 / J ≤ 1 / 2 := by
    rw [div_le_iff₀ hJ0]; linarith
  have hs2 : (j : ℝ) * (64 * C6 * C0 ^ 2 / (J : ℝ) ^ 2) ≤ 1 / 2 := by
    have hX : 0 ≤ 64 * C6 * C0 ^ 2 := by positivity
    have h1 : (j : ℝ) * (64 * C6 * C0 ^ 2 / (J : ℝ) ^ 2) ≤ l / 1000 * (64 * C6 * C0 ^ 2 / (l / 2) ^ 2) := by
      gcongr
    have h2 : (l : ℝ) / 1000 * (64 * C6 * C0 ^ 2 / (l / 2) ^ 2) = 256 * C6 * C0 ^ 2 / (1000 * l) := by
      field_simp; ring
    rw [h2] at h1
    have h3 : 256 * C6 * C0 ^ 2 / (1000 * l) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  linarith
end

end GeneralMultibrot.ActualSibling20
