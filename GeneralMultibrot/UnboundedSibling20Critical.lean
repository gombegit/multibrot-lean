/- General-degree adaptation of Kurik Sibling20 critical center, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedSibling20Motion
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
lemma v_close {q : ℕ} {v w τ σ : ℂ} (h1 : Tq q v τ) (h2 : Tq q w σ) (hq : 0 < q) (hτ : ‖τ‖ ≤ q / 2)
    (hσ : ‖σ‖ ≤ q / 2) : ‖v - w‖ ≤ 8 * π * (‖τ‖ + ‖σ‖) / (q : ℝ) ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : ∀ τ : ℂ, ‖τ‖ ≤ q / 2 → (q : ℝ) / 2 ≤ ‖(q : ℂ) + τ‖ := fun τ hτ => by
    have := norm_sub_le ((q : ℂ) + τ) τ
    rw [add_sub_cancel_right, Complex.norm_natCast] at this; linarith
  have h1' := hn τ hτ
  have h2' := hn σ hσ
  have hne : ∀ τ : ℂ, (q : ℝ) / 2 ≤ ‖(q : ℂ) + τ‖ → (q : ℂ) + τ ≠ 0 := fun τ h h0 => by
    rw [h0, norm_zero] at h; linarith
  obtain ⟨hv0, -⟩ := h1.bound hτ hq
  obtain ⟨hw0, -⟩ := h2.bound hσ hq
  have ev : ∀ {v τ : ℂ}, Tq q v τ → v ≠ 0 → v = 2 * π * I / (q + τ) := fun {v τ} h h0 => by
    have : (q : ℂ) + τ = 2 * π * I / v := h.symm
    rw [this]; field_simp
  have e : v - w = 2 * π * I * (σ - τ) / (((q : ℂ) + τ) * ((q : ℂ) + σ)) := by
    rw [ev h1 hv0, ev h2 hw0]; field_simp [hne τ h1', hne σ h2']; ring
  rw [e, norm_div, norm_mul (2 * π * I : ℂ), Passage.norm_tpi, norm_mul ((q : ℂ) + τ)]
  have h3 : ‖σ - τ‖ ≤ ‖τ‖ + ‖σ‖ := by have := norm_sub_le σ τ; linarith
  have h4 : (q : ℝ) / 2 * (q / 2) ≤ ‖(q : ℂ) + τ‖ * ‖(q : ℂ) + σ‖ := mul_le_mul h1' h2' (by positivity) (by positivity)
  have hπ := Real.pi_pos
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h5 : 0 ≤ ‖τ‖ + ‖σ‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π * (q : ℝ) ^ 2),
    mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 8 * π * (‖τ‖ + ‖σ‖))]

set_option maxHeartbeats 800000 in
/-- One critical point near `ζ` (proof of Lemma 20.5, "Critical points"), at one record: the critical point `P` of `F^l` at the center
`v₀` is moved to `v` by `motion_root`, and its outgoing coordinate changes by `O(l² |v - v₀|)` (Lemma 16.7(b),(d)). -/
lemma crit_one (R : Rec) {l j : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) (hl : 1 ≤ l) {v₀ v τ₀ : ℂ} {B Sc Cd : ℝ}
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc) (hSc0 : 0 ≤ Sc) (hCd : 0 ≤ Cd)
    (hc : DifferentiableOn ℂ R.c (ball v₀ (1 / (100 * l)))) (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ w ∈ ball v₀ (1 / (100 * l)), ∀ a ≤ 2 * l * R.n, ∀ b ≤ 2 * l * R.n, R.z w a = R.z w b → a = b)
    {P : ℂ} (hP : (f (R.c v₀))^[(l - j) * R.n] P = 0) (hP1 : pos R.comp l v₀ P ∈ ball (-1 / 2 : ℂ) (1 / 100))
    (hb0 : ‖R.comp.b l v₀ P - (τ₀ - j)‖ ≤ 1) (hτ₀ : ‖τ₀‖ ≤ B) (he₀ : R.comp.e l v₀ ≠ 0)
    (hlip : ∀ x ∈ ball (-1 / 2 : ℂ) (1 / 50), ∀ y ∈ ball (-1 / 2 : ℂ) (1 / 50),
      ‖R.comp.bx l v x - R.comp.bx l v y‖ ≤ 3 * π * l * ‖x - y‖)
    (hder : ∀ w ∈ closedBall (0 : ℂ) (cw / l), DifferentiableAt ℂ (fun w => R.comp.bx l w (pos R.comp l v₀ P)) w ∧
      ‖deriv (fun w => R.comp.bx l w (pos R.comp l v₀ P)) w‖ ≤ Cd * l ^ 2)
    (hv₀ : v₀ ∈ closedBall (0 : ℂ) (cw / l)) (hv : v ∈ closedBall (0 : ℂ) (cw / l))
    (hsmall : (l : ℝ) ^ 2 * ‖v - v₀‖ * (1200 * π * Sc + Cd + 400 * Sc + 1) ≤ 1 / 400) :
    ∃ κ : ℂ, deriv (R.F v)^[l] κ = 0 ∧ pos R.comp l v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧ ‖R.comp.b l v κ + j‖ ≤ B + 2 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hπ := Real.pi_pos
  have hd0 := norm_nonneg (v - v₀)
  set E := (l : ℝ) ^ 2 * ‖v - v₀‖ with hE
  have hE0 : 0 ≤ E := by positivity
  have hlE : (l : ℝ) * ‖v - v₀‖ ≤ E := by
    rw [hE]; exact mul_le_mul_of_nonneg_right (by nlinarith) hd0
  have hK : 1 ≤ 1200 * π * Sc + Cd + 400 * Sc + 1 := by
    have : 0 ≤ 1200 * π * Sc := by positivity
    linarith
  have hE1 : E ≤ 1 / 400 := le_trans (le_mul_of_one_le_right hE0 hK) hsmall
  have hρ : (0 : ℝ) < 1 / (100 * l) := by positivity
  have hclose : ‖v - v₀‖ < 1 / (100 * l) / 2 := by
    rw [show (1 : ℝ) / (100 * l) / 2 = 1 / (200 * l) by ring, lt_div_iff₀ (by positivity)]
    have : ‖v - v₀‖ * (200 * l) = 200 * (l * ‖v - v₀‖) := by ring
    rw [this]; linarith
  have hP1' : ‖pos R.comp l v₀ P‖ ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hP1
    have := norm_le_norm_add_norm_sub' (pos R.comp l v₀ P) (-1 / 2)
    have e : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  obtain ⟨κ, hκ0, he, hd⟩ := motion_root R hj hjl hρ hSc hc hh hinj hP hP1' hclose
  set x₁ := pos R.comp l v κ
  set x₀ := pos R.comp l v₀ P
  have e4 : 4 * Sc / (1 / (100 * (l : ℝ))) * ‖v - v₀‖ = 400 * Sc * (l * ‖v - v₀‖) := by field_simp; ring
  rw [e4] at hd
  have hd' : ‖x₁ - x₀‖ ≤ 400 * Sc * E := hd.trans (mul_le_mul_of_nonneg_left hlE (by positivity))
  have hd2 : ‖x₁ - x₀‖ ≤ 1 / 200 := by
    have h1 : 400 * Sc * E ≤ E * (1200 * π * Sc + Cd + 400 * Sc + 1) := by
      have : 0 ≤ E * (1200 * π * Sc + Cd + 1) := by positivity
      nlinarith
    linarith
  have hx₀ : x₀ ∈ ball (-1 / 2 : ℂ) (1 / 50) := ball_subset_ball (by norm_num) hP1
  have hx₁ : x₁ ∈ ball (-1 / 2 : ℂ) (1 / 50) := by
    have hP1n := Metric.mem_ball.1 hP1
    rw [dist_eq_norm] at hP1n
    rw [mem_ball, dist_eq_norm]
    have e' : x₁ - (-1 / 2) = (x₁ - x₀) - (-1 / 2 - x₀) := by ring
    rw [e']
    have := norm_sub_le (x₁ - x₀) (-1 / 2 - x₀)
    have e : ‖-1 / 2 - x₀‖ = ‖x₀ - -1 / 2‖ := norm_sub_rev _ _
    linarith
  refine ⟨κ, ?_, hx₁, ?_⟩
  · rw [Rec.F, ← Function.iterate_mul]
    refine deriv_zero_of hκ0 ?_
    have : (l - j) * R.n < R.n * l := by
      rw [mul_comm R.n]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact this
  -- the coordinate
  have eb : R.comp.b l v κ = R.comp.bx l v x₁ := by rw [Comp.bx, SibP.ch_pos he]
  have eb₀ : R.comp.b l v₀ P = R.comp.bx l v₀ x₀ := by rw [Comp.bx, SibP.ch_pos he₀]
  have h1 := hlip x₁ hx₁ x₀ hx₀
  have h2 := (convex_closedBall (0 : ℂ) (cw / l)).norm_image_sub_le_of_norm_deriv_le
    (f := fun w => R.comp.bx l w x₀) (C := Cd * l ^ 2) (fun w hw => (hder w hw).1) (fun w hw => (hder w hw).2) hv₀ hv
  rw [eb]
  have e : R.comp.bx l v x₁ + j = (R.comp.bx l v x₁ - R.comp.bx l v x₀) + (R.comp.bx l v x₀ - R.comp.bx l v₀ x₀) +
      (R.comp.b l v₀ P - (τ₀ - j)) + τ₀ := by rw [eb₀]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 h2)) hb0)) hτ₀) |>.trans ?_
  have h3 : 3 * π * l * ‖x₁ - x₀‖ ≤ 1200 * π * Sc * E := by
    have : 3 * π * l * ‖x₁ - x₀‖ ≤ 3 * π * l * (400 * Sc * (l * ‖v - v₀‖)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    exact this.trans (le_of_eq (by rw [hE]; ring))
  have h4 : Cd * l ^ 2 * ‖v - v₀‖ = Cd * E := by rw [hE]; ring
  have h5 : 0 ≤ E * (400 * Sc + 1) := by positivity
  have h6 : E * (1200 * π * Sc + Cd + 400 * Sc + 1) = 1200 * π * Sc * E + Cd * E + E * (400 * Sc + 1) := by ring
  linarith

lemma u_back (R : Rec) {q l j : ℕ} (hjl : j ≤ l) (hlq : l ≤ q) (v : ℂ) :
    (f (R.c v))^[(l - j) * R.n] (R.comp.u (q - l + j) v) = R.comp.u q v := by
  rw [Rec.comp_u, Rec.comp_u, Rec.z, Rec.z, ← Function.iterate_add_apply]
  congr 1
  rw [mul_comm (l - j), ← mul_add]; congr 1; omega

lemma e_ne_of_inj (R : Rec) {l : ℕ} (hl : 1 ≤ l) {v : ℂ} (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ a ≤ 2 * l * R.n, ∀ b ≤ 2 * l * R.n, R.z v a = R.z v b → a = b) : R.comp.e l v ≠ 0 := fun h0 => by
  have h1 : R.z v (R.n * l + R.h) = R.z v (R.n * l) := by
    rw [Comp.e, Rec.comp_u, Rec.comp_uh, sub_eq_zero] at h0; exact h0
  have h2 : R.n ≤ l * R.n := Nat.le_mul_of_pos_left _ hl
  have h3 : R.n * l = l * R.n := mul_comm _ _
  have := hinj _ (by rw [h3]; linarith [hh.2]) _ (by rw [h3]; linarith) h1
  omega

set_option maxHeartbeats 1000000 in
/-- **The critical points of `F^l` in the outgoing chart at `l`** (the paragraph "Critical points" of the proof of Lemma 20.5,
`SibP`'s hypothesis `hcrit`). The paper takes them at the root of `H` from the zero `τ_*` of `Ψ` (Lemmas 18.4, 18.5) and moves
them by Lemma 20.1(b),(c); here they are taken at the center `c_q` of the sibling, where `F^l(u_{q-l}) = u_q = 0`
(Proposition 16.9(a), `center_crit`), and moved by `motion_root` (Lemma 20.1(b),(c) for one root, with Schottky's theorem).
The center is the input `hcen`: Lemma 2.4 for the sibling (`T(0) = q + τ_q`, `|τ_q| ≤ C₂₄`) and `f^{qn}(0) = 0` at the
center; Lemma 18.5 needs the same input (`TwoCoords.Centers`). -/
theorem hcrit_of {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι} (H : Fam S r) (hL : Lg S L) (hS : Schottky)
    (hc : ∀ i, DifferentiableOn ℂ (S i).c (ball 0 r)) (hh : ∀ i, 0 < (S i).h ∧ (S i).h < (S i).n)
    (hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (S i).q v τ ∧ ‖τ‖ ≤ B ∧ (S i).comp.u (S i).q v = 0) :
    ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ → ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧ ‖(S i).comp.b (ll (S i).q) v κ + j‖ ≤ Cκ := by
  obtain ⟨B, hB⟩ := hcen
  choose vq τq hT hτ hu using hB
  obtain ⟨Sc₀, hSc₀⟩ := hS 1
  set Sc := max Sc₀ 0 with hScdef
  have hSc0 : 0 ≤ Sc := le_max_right _ _
  have hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc := fun g a b c z hz => (hSc₀ g a b c z hz).trans (le_max_left _ _)
  obtain ⟨k₄, J₄, C₄, h164⟩ := H.h164 π Real.pi_pos (by linarith [Real.pi_pos])
  obtain ⟨Cd, hCd, k₅, j₅, h7d⟩ := Passage.lemma_16_7d H.pass
  obtain ⟨k₁, j₁, h7⟩ := Passage.lemma_16_7bc H.pass
  have hr := H.pass.r_pos
  have hcw := Passage.cw_pos
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set K := 1200 * π * Sc + Cd + 400 * Sc + 1 with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ 1200 * π * Sc := by positivity
                         linarith
  refine ⟨1 / 1000, by norm_num, B + 2, ?_⟩
  have hlr : Tendsto (fun i => ((ll (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hL.l_top
  filter_upwards [center_crit H hL hT hτ, SibP.On.basic H hL, (hL.k_top H).eventually_ge_atTop (max k₄ (max k₅ k₁)),
    hlr.eventually_ge_atTop ((J₄ + j₅ + j₁ + 1 : ℕ) + 1 / r),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show 0 < min cw 1 / (4 * π) by positivity),
    hL.rpow_small (show (9 / 20 : ℝ) < 2 by norm_num) (show 0 < 1 / (400 * K) / (16 * π) by positivity),
    (hL.rpow_top (a := 1 / 4) (by norm_num)).eventually_ge_atTop B,
    hL.rpow_small (show (1 / 4 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.qr.eventually_ge_atTop (8 * π / r + 1)] with i a1 a2 a3 a4 a5 a6 a7 a8 a9
  intro ρ v τ hOn j hj1 hj2
  simp only [max_le_iff] at a3
  rw [Real.rpow_one] at a5 a8
  set l := ll (S i).q with hldef
  set q := (S i).q with hqdef
  have hq0 : (0 : ℝ) < q := by
    have : 0 ≤ 8 * π / r := by positivity
    linarith
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hlq : (l : ℝ) ≤ q ^ (1 / 10 : ℝ) := SibP.ll_le q
  have hl1 : (1 : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ 1 / r := by positivity
    have : ((J₄ + j₅ + j₁ + 1 : ℕ) : ℝ) = J₄ + j₅ + j₁ + 1 := by push_cast; ring
    linarith [(Nat.cast_nonneg J₄ : (0 : ℝ) ≤ J₄), (Nat.cast_nonneg j₅ : (0 : ℝ) ≤ j₅), (Nat.cast_nonneg j₁ : (0 : ℝ) ≤ j₁)]
  have hl1' : 1 ≤ l := by exact_mod_cast hl1
  have hjl : j ≤ l := by
    have : (j : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hlqn : l ≤ q := by
    have : (l : ℝ) ≤ q := by
      have := min_le_right cw 1
      have : min cw 1 / (4 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    exact_mod_cast this
  obtain ⟨hρ0, hτρ, hτq4, hv0, hqv, hvr, -⟩ := a2 _ ρ v τ (by norm_num) hOn
  obtain ⟨hP1, hb0⟩ := a1 j hj1 (by linarith)
  have hτq : ‖τq i‖ ≤ q / 2 := by linarith [hτ i]
  obtain ⟨-, -, hqvq, -⟩ := (hT i).bound hτq hq0'
  -- the scales
  have hlv : ∀ w : ℂ, (q : ℝ) * ‖w‖ ≤ 4 * π → (l : ℝ) * ‖w‖ ≤ min cw 1 := fun w hw => by
    have h1 : (l : ℝ) ≤ min cw 1 / (4 * π) * q := hlq.trans a5
    have h2 : (l : ℝ) * ‖w‖ ≤ min cw 1 / (4 * π) * (q * ‖w‖) := by
      calc (l : ℝ) * ‖w‖ ≤ min cw 1 / (4 * π) * q * ‖w‖ := by gcongr
        _ = _ := by ring
    calc (l : ℝ) * ‖w‖ ≤ min cw 1 / (4 * π) * (4 * π) := h2.trans (by gcongr)
      _ = min cw 1 := by field_simp
  have hlvq := hlv _ hqvq
  have hlvv := hlv _ hqv
  have hmin1 := min_le_left cw 1
  have hmin2 := min_le_right cw 1
  have hball : ∀ w : ℂ, (l : ℝ) * ‖w‖ ≤ cw → w ∈ closedBall (0 : ℂ) (cw / l) := fun w hw => by
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by linarith)]; linarith
  -- the disk of the motion
  have hvqr : ‖vq i‖ ≤ r / 2 := by
    have h1 : 8 * π / r ≤ q := by linarith
    rw [div_le_iff₀ hr] at h1
    nlinarith
  have hD : ∀ w ∈ ball (vq i) (1 / (100 * l)), ‖w‖ ≤ ‖vq i‖ + 1 / (100 * l) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_le_norm_add_norm_sub' w (vq i)
    linarith
  have hlr' : 1 / (100 * (l : ℝ)) ≤ r / 2 := by
    have h1 : 1 / r ≤ l := by
      have : ((J₄ + j₅ + j₁ + 1 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ hr] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hcD : DifferentiableOn ℂ (S i).c (ball (vq i) (1 / (100 * l))) :=
    (hc i).mono fun w hw => by
      rw [mem_ball_zero_iff]
      have := hD w hw
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_le_norm_add_norm_sub' w (vq i)
      linarith
  have hinj : ∀ w ∈ ball (vq i) (1 / (100 * l)), ∀ a ≤ 2 * l * (S i).n, ∀ b ≤ 2 * l * (S i).n,
      (S i).z w a = (S i).z w b → a = b := by
    intro w hw
    have hJ : J₄ ≤ 2 * l := by
      have : (J₄ : ℝ) ≤ l := by
        have : ((J₄ + j₅ + j₁ + 1 : ℕ) : ℝ) = J₄ + j₅ + j₁ + 1 := by push_cast; ring
        have : (0 : ℝ) ≤ 1 / r := by positivity
        linarith [(Nat.cast_nonneg j₅ : (0 : ℝ) ≤ j₅), (Nat.cast_nonneg j₁ : (0 : ℝ) ≤ j₁)]
      have : J₄ ≤ l := by exact_mod_cast this
      omega
    refine (h164 i a3.1 (2 * l) hJ w ?_).1
    have h1 := hD w hw
    rw [norm_mul]
    have e : ‖((2 * l : ℕ) : ℂ)‖ = 2 * l := by push_cast; rw [Complex.norm_mul, Complex.norm_natCast]; norm_num
    rw [e]
    have h2 : (2 * l : ℝ) * ‖w‖ ≤ 2 * (l * ‖vq i‖) + 2 * l * (1 / (100 * l)) := by nlinarith
    have h3 : (2 * l : ℝ) * (1 / (100 * l)) = 1 / 50 := by field_simp; ring
    linarith
  have he₀ := e_ne_of_inj (S i) hl1' (hh i) (hinj (vq i) (mem_ball_self (by positivity)))
  have hP := u_back (S i) hjl hlqn (vq i)
  rw [hu i] at hP
  -- Lemma 16.7(b),(d)
  have hj₁ : j₁ ≤ l := by
    have : (j₁ : ℝ) ≤ l := by
      have : ((J₄ + j₅ + j₁ + 1 : ℕ) : ℝ) = J₄ + j₅ + j₁ + 1 := by push_cast; ring
      have : (0 : ℝ) ≤ 1 / r := by positivity
      linarith [(Nat.cast_nonneg j₅ : (0 : ℝ) ≤ j₅), (Nat.cast_nonneg J₄ : (0 : ℝ) ≤ J₄)]
    exact_mod_cast this
  have hj₅ : j₅ ≤ l := by
    have : (j₅ : ℝ) ≤ l := by
      have : ((J₄ + j₅ + j₁ + 1 : ℕ) : ℝ) = J₄ + j₅ + j₁ + 1 := by push_cast; ring
      have : (0 : ℝ) ≤ 1 / r := by positivity
      linarith [(Nat.cast_nonneg j₁ : (0 : ℝ) ≤ j₁), (Nat.cast_nonneg J₄ : (0 : ℝ) ≤ J₄)]
    exact_mod_cast this
  have hlip := (h7 i a3.2.2 l hj₁ v (by rw [norm_mul, Complex.norm_natCast]; linarith)).1.2.2.2
  have hx₀N : pos (S i).comp l (vq i) ((S i).comp.u (q - l + j) (vq i)) ∈ Nn :=
    Passage.ball_half_sub (ball_subset_ball (by norm_num) hP1)
  have hder : ∀ w ∈ closedBall (0 : ℂ) (cw / l),
      DifferentiableAt ℂ (fun w => (S i).comp.bx l w (pos (S i).comp l (vq i) ((S i).comp.u (q - l + j) (vq i)))) w ∧
      ‖deriv (fun w => (S i).comp.bx l w (pos (S i).comp l (vq i) ((S i).comp.u (q - l + j) (vq i)))) w‖ ≤ Cd * l ^ 2 := by
    intro w hw
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by linarith)] at hw
    have hlw : ‖(l : ℂ) * w‖ ≤ cw := by rw [norm_mul, Complex.norm_natCast]; linarith
    have := ((h7d i a3.2.1 l hj₅ w hlw).1 (pos (S i).comp l (vq i) ((S i).comp.u (q - l + j) (vq i))) hx₀N)
    exact ⟨this.2.2.1, this.2.2.2⟩
  -- the distance of the parameters
  have hτv : ‖τ‖ ≤ q / 2 := by linarith
  have hvv := v_close hOn.T (hT i) hq0' hτv hτq
  have hsmall : (l : ℝ) ^ 2 * ‖v - vq i‖ * K ≤ 1 / 400 := by
    have h1 : ‖τ‖ + ‖τq i‖ ≤ 2 * q ^ (1 / 4 : ℝ) := by linarith [hτ i]
    have h2 : (l : ℝ) ^ 2 ≤ q ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) := by
      rw [sq]; exact mul_le_mul hlq hlq (by linarith) (by positivity)
    have h3 : (q : ℝ) ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) * q ^ (1 / 4 : ℝ) = q ^ (9 / 20 : ℝ) := by
      rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; norm_num
    have h4 : (l : ℝ) ^ 2 * ‖v - vq i‖ ≤ 16 * π * q ^ (9 / 20 : ℝ) / q ^ 2 := by
      calc (l : ℝ) ^ 2 * ‖v - vq i‖ ≤ q ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) * (8 * π * (2 * q ^ (1 / 4 : ℝ)) / q ^ 2) := by
            refine mul_le_mul h2 (hvv.trans ?_) (norm_nonneg _) (by positivity)
            gcongr
        _ = 16 * π * (q ^ (1 / 10 : ℝ) * q ^ (1 / 10 : ℝ) * q ^ (1 / 4 : ℝ)) / q ^ 2 := by ring
        _ = _ := by rw [h3]
    have h5 : 16 * π * q ^ (9 / 20 : ℝ) / q ^ 2 ≤ 1 / (400 * K) := by
      rw [div_le_iff₀ (by positivity)]
      have : (q : ℝ) ^ (2 : ℝ) = q ^ 2 := by norm_cast
      rw [this] at a6
      calc 16 * π * q ^ (9 / 20 : ℝ) ≤ 16 * π * (1 / (400 * K) / (16 * π) * q ^ 2) := by gcongr
        _ = _ := by field_simp
    calc (l : ℝ) ^ 2 * ‖v - vq i‖ * K ≤ 1 / (400 * K) * K := by gcongr; exact h4.trans h5
      _ = 1 / 400 := by field_simp
  have key := crit_one (S i) hj1 hjl hl1' hSc hSc0 hCd.le hcD (hh i) hinj hP hP1 hb0 (hτ i) he₀
    (fun x hx y hy => (hlip x hx y hy).2) hder (hball _ (by linarith)) (hball _ (by linarith)) hsmall
  exact key


end GeneralMultibrot.ActualSibling20
