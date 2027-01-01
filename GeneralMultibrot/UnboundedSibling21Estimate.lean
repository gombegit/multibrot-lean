/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling21Root
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.SatelliteTwoCoordsLoc
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot (f)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp Est C0 cw Nn)
open GeneralMultibrot.ActualSibling20
open GeneralMultibrot.FiniteRootSheets
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
open GeneralMultibrot.Passage (C0 cw)
open GeneralMultibrot.SatelliteTwoCoords (Loc Big Om cOm Root)
open GeneralMultibrot.SatelliteChains (JJ ll At Near)
open GeneralMultibrot.ElementarySchottkyConsequences
section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- `J²/q → 0` -/
lemma JJ_sq (hL : Lg S L) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in L, (JJ (S i).q : ℝ) ^ 2 ≤ δ * (S i).q := by
  filter_upwards [hL.rpow_small (show (4 / 5 : ℝ) < 1 by norm_num) hδ, hL.qr.eventually_gt_atTop 0] with i a1 a2
  rw [Real.rpow_one] at a1
  refine le_trans ?_ a1
  have h1 := SibP.J_le (S i).q
  calc (JJ (S i).q : ℝ) ^ 2 ≤ (((S i).q : ℝ) ^ (2 / 5 : ℝ)) ^ 2 := by gcongr
    _ = ((S i).q : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul a2.le]; norm_num

/-- `q^{1/3}/J → 0` -/
lemma q3_J (hL : Lg S L) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in L, ((S i).q : ℝ) ^ (1 / 3 : ℝ) ≤ δ * JJ (S i).q := by
  filter_upwards [hL.rpow_small (show (1 / 3 : ℝ) < 2 / 5 by norm_num) (half_pos hδ), hL.J_ge] with i a1 a2
  nlinarith

lemma JJ_le_sq (q : ℕ) : (JJ q : ℝ) ≤ (JJ q : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _

/-- the parameters of Section 20: `|τ| ≤ q^{1/3}` gives `q |v| ≤ 4π` -/
lemma qv_le (hL : Lg S L) : ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) →
    v ≠ 0 ∧ ((S i).q : ℝ) * ‖v‖ ≤ 4 * π := by
  filter_upwards [hL.rpow_small (show (1 / 3 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num), hL.q_top.eventually_gt_atTop 0]
    with i a1 a2 v τ hT hτ
  rw [Real.rpow_one] at a1
  have h := hT.bound (by linarith) a2
  exact ⟨h.1, h.2.2.1⟩

/-- `K J² |v| ≤ δ` for large `q` -/
lemma Jv_small (hL : Lg S L) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in L, ∀ v : ℂ, ((S i).q : ℝ) * ‖v‖ ≤ 4 * π → (JJ (S i).q : ℝ) ^ 2 * ‖v‖ ≤ δ := by
  have hπ := Real.pi_pos
  filter_upwards [JJ_sq hL (show 0 < δ / (4 * π) by positivity)] with i a1 v hv
  calc (JJ (S i).q : ℝ) ^ 2 * ‖v‖ ≤ δ / (4 * π) * (S i).q * ‖v‖ := by gcongr
    _ = δ / (4 * π) * ((S i).q * ‖v‖) := by ring
    _ ≤ δ / (4 * π) * (4 * π) := by gcongr
    _ = δ := by field_simp

/-- **The exit point** (first step of the proof of Lemma 20.2): for `P = z_{(aq+J)n}` with `β = A_J(P)`, `|β|, |τ| ≤ q^{1/3}`,
Proposition 16.9(a) with `j = l = J` gives `b_J(Q) = τ - β + O(1/J)` for `Q = F^{q-2J}(P) = z_{(aq+q-J)n}`. -/
lemma exit_pt (H : Fam S r) (hL : Lg S L) : ∃ C > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) → ∀ a : ℕ,
    ‖pos (S i).comp (JJ (S i).q) v ((S i).z v ((S i).n * (a * (S i).q + JJ (S i).q)))‖ < 1 / 50 →
    ‖(S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (a * (S i).q + JJ (S i).q)))‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) →
    pos (S i).comp (JJ (S i).q) v ((S i).z v ((S i).n * (a * (S i).q + (S i).q - JJ (S i).q))) ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧
    ‖(S i).comp.b (JJ (S i).q) v ((S i).z v ((S i).n * (a * (S i).q + (S i).q - JJ (S i).q))) -
      (τ - (S i).comp.A (JJ (S i).q) v ((S i).z v ((S i).n * (a * (S i).q + JJ (S i).q))))‖ ≤ C / JJ (S i).q := by
  obtain ⟨c₂, C, l₀, k₀, hc0, hc1, hC, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hcw := Passage.cw_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [(hL.k_top H).eventually_ge_atTop (max k₀ k₁), hL.J_top.eventually_ge_atTop (max l₀ (max J₁ 1)),
    q3_J hL (show 0 < c₂ / 2 by positivity), JJ_sq hL hc0, qv_le hL, Jv_small hL hcw, hL.qr.eventually_gt_atTop 0]
    with i a1 a2 a3 a4 a5 a6 a7 v τ hT hτ a hp hA
  simp only [max_le_iff] at a1 a2
  set q := (S i).q
  set J := JJ q with hJdef
  have hqv := (a5 v τ hT hτ).2
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast a2.2.2
  have hJJ := JJ_le_sq q
  have hJv : ‖(J : ℂ) * v‖ ≤ 2 * cw := by
    rw [norm_mul, Complex.norm_natCast]
    have := mul_le_mul_of_nonneg_right hJJ (norm_nonneg v)
    linarith [a6 v hqv]
  obtain ⟨-, E⟩ := hest i a1.2 J a2.2.1 v hJv
  set β := (S i).comp.A J v ((S i).z v ((S i).n * (a * q + J)))
  have hτJ : ‖τ‖ ≤ c₂ * J := by nlinarith
  have hβJ : ‖β‖ ≤ c₂ * J := by nlinarith
  have hτβ : ‖τ - β‖ ≤ c₂ * J := by have := norm_sub_le τ β; linarith
  obtain ⟨x, ⟨⟨hx1, hx2⟩, ⟨y, hy, hxy⟩, hb⟩, -⟩ := (h169 i a1.1 q J J a2.1 le_rfl (by linarith) v τ hT hτJ).1 β hβJ hτβ
  have hx : (S i).comp.ch J v x = (S i).z v ((S i).n * (a * q + J)) := by
    have : x = pos (S i).comp J v ((S i).z v ((S i).n * (a * q + J))) := by
      refine E.Ax_inj (by linarith) hJv (ball_subset_ball (by norm_num) hx1) (by rw [mem_ball_zero_iff]; exact hp) ?_
      show _ = (S i).comp.A J v _
      rw [SibP.ch_pos E.he]; exact hx2
    rw [this, SibP.ch_pos E.he]
  have h2J : J + J ≤ q := by
    have h1 : c₂ * q ≤ q / 2 := by nlinarith
    have : (J : ℝ) + J ≤ q := by linarith
    exact_mod_cast this
  have hF : ((S i).comp.F v)^[q - J - J] ((S i).comp.ch J v x) = (S i).z v ((S i).n * (a * q + q - J)) := by
    rw [hx, Rec.comp_F, ← Rec.F, Rec.F_iter_z, ← Nat.mul_add]; congr 2; omega
  rw [hF] at hxy
  have hb' : ‖(S i).comp.b J v (((S i).comp.F v)^[q - J - J] ((S i).comp.ch J v x)) - (τ - β)‖ ≤ C / J := hb
  rw [hF] at hb'
  exact ⟨by rw [hxy, pos_ch E.he]; exact hy, hb'⟩

/-- **The change of the coordinates from the parameter `v` to the root** (Lemma 16.7(b),(d)). -/
lemma shift_root (H : Fam S r) (hL : Lg S L) : ∃ C > 0, ∀ᶠ i in L, ∀ v : ℂ, ((S i).q : ℝ) * ‖v‖ ≤ 4 * π → ∀ x x₀ : ℂ,
    (x ∈ ball (0 : ℂ) (1 / 50) → x₀ ∈ ball (0 : ℂ) (1 / 50) →
      ‖(S i).comp.Ax (JJ (S i).q) 0 x₀ - (S i).comp.Ax (JJ (S i).q) v x‖ ≤
        3 * π * JJ (S i).q * ‖x₀ - x‖ + C * JJ (S i).q ^ 2 * ‖v‖) ∧
    (x ∈ ball (-1 / 2 : ℂ) (1 / 50) → x₀ ∈ ball (-1 / 2 : ℂ) (1 / 50) →
      ‖(S i).comp.bx (JJ (S i).q) 0 x₀ - (S i).comp.bx (JJ (S i).q) v x‖ ≤
        3 * π * JJ (S i).q * ‖x₀ - x‖ + C * JJ (S i).q ^ 2 * ‖v‖) := by
  obtain ⟨k₁, j₁, h7⟩ := Passage.lemma_16_7bc H.pass
  obtain ⟨C, hC, k₂, j₂, h8⟩ := Passage.lemma_16_7d H.pass
  have hcw := Passage.cw_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [(hL.k_top H).eventually_ge_atTop (max k₁ k₂), hL.J_top.eventually_ge_atTop (max j₁ (max j₂ 1)), Jv_small hL hcw]
    with i a1 a2 a3 v hqv x x₀
  simp only [max_le_iff] at a1 a2
  set J := JJ (S i).q with hJdef
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast a2.2.2
  have hJv : (J : ℝ) * ‖v‖ ≤ cw := by
    have := mul_le_mul_of_nonneg_right (JJ_le_sq (S i).q) (norm_nonneg v)
    linarith [a3 v hqv]
  have hmem : ∀ w ∈ closedBall (0 : ℂ) (cw / J), ‖(J : ℂ) * w‖ ≤ cw := fun w hw => by
    rw [mem_closedBall_zero_iff, le_div_iff₀ hJ0] at hw
    rw [norm_mul, Complex.norm_natCast]; linarith
  have hv : v ∈ closedBall (0 : ℂ) (cw / J) := by rw [mem_closedBall_zero_iff, le_div_iff₀ hJ0]; linarith
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (cw / J) := mem_closedBall_self (by positivity)
  obtain ⟨⟨-, -, l1, l2⟩, -⟩ := h7 i a1.1 J a2.1 v (by linarith [hmem v hv])
  have hd := fun w hw => (h8 i a1.2 J a2.2.1 w (hmem w hw)).1
  constructor
  · intro hx hx₀
    have hN : x₀ ∈ Passage.Nn := Passage.ball_zero_sub (ball_subset_ball (by norm_num) hx₀)
    have h1 := (l1 x₀ hx₀ x hx).2
    have h2 := (convex_closedBall (0 : ℂ) (cw / J)).norm_image_sub_le_of_norm_deriv_le (f := fun w => (S i).comp.Ax J w x₀)
      (C := C * J ^ 2) (fun w hw => (hd w hw x₀ hN).1) (fun w hw => (hd w hw x₀ hN).2.1) hv h0
    rw [zero_sub, norm_neg] at h2
    have := norm_add_le ((S i).comp.Ax J 0 x₀ - (S i).comp.Ax J v x₀) ((S i).comp.Ax J v x₀ - (S i).comp.Ax J v x)
    rw [sub_add_sub_cancel] at this
    linarith
  · intro hx hx₀
    have hN : x₀ ∈ Passage.Nn := Passage.ball_half_sub (ball_subset_ball (by norm_num) hx₀)
    have h1 := (l2 x₀ hx₀ x hx).2
    have h2 := (convex_closedBall (0 : ℂ) (cw / J)).norm_image_sub_le_of_norm_deriv_le (f := fun w => (S i).comp.bx J w x₀)
      (C := C * J ^ 2) (fun w hw => (hd w hw x₀ hN).2.2.1) (fun w hw => (hd w hw x₀ hN).2.2.2) hv h0
    rw [zero_sub, norm_neg] at h2
    have := norm_add_le ((S i).comp.bx J 0 x₀ - (S i).comp.bx J v x₀) ((S i).comp.bx J v x₀ - (S i).comp.bx J v x)
    rw [sub_add_sub_cancel] at this
    linarith

end


end GeneralMultibrot.ActualSibling21
