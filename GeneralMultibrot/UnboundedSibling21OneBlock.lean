/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling21Estimate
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

/-- the points of the critical orbit up to `z_{4Jn}` are distinct for `|w| < 1/J` (Lemma 16.4) -/
lemma inj_J (H : Fam S r) (hL : Lg S L) : ∀ᶠ i in L, ∀ w ∈ ball (0 : ℂ) (1 / JJ (S i).q),
    ∀ a ≤ 4 * JJ (S i).q * (S i).n, ∀ b ≤ 4 * JJ (S i).q * (S i).n, (S i).z w a = (S i).z w b → a = b := by
  obtain ⟨k₀, J₀, C, h⟩ := H.h164 1 one_pos (by linarith [Real.pi_gt_three])
  filter_upwards [(hL.k_top H).eventually_ge_atTop k₀, hL.J_top.eventually_ge_atTop (max J₀ 1)] with i a1 a2 w hw
  simp only [max_le_iff] at a2
  have hJ0 : (0 : ℝ) < JJ (S i).q := by exact_mod_cast a2.2
  refine (h i a1 (4 * JJ (S i).q) (by omega) w ?_).1
  rw [mem_ball_zero_iff, lt_div_iff₀ hJ0] at hw
  rw [norm_mul, Complex.norm_natCast]
  push_cast
  nlinarith [Real.pi_gt_three]

/-- outside of the filled Julia set the critical orbit is injective -/
lemma z_inj {R : Rec} {v : ℂ} (T : ParamRays.Bot (R.c v) (R.Bo v) (R.G v)) (h0 : 0 < R.G v 0) {a b : ℕ} (h : R.z v a = R.z v b) : a = b := by
  have h1 := T.G_iter 0 a
  have h2 := T.G_iter 0 b
  rw [show (f (R.c v))^[a] 0 = (f (R.c v))^[b] 0 from h, h2] at h1
  have h3 : (Deg.d : ℝ) ^ b = (Deg.d:ℝ) ^ a := mul_right_cancel₀ h0.ne' h1
  exact (Nat.pow_right_injective Deg.hd (by exact_mod_cast h3)).symm

set_option maxHeartbeats 1000000 in
/-- **Lemma 20.2, one block**, on an interval of parameters, for the family of records with the root coordinates `Loc` of
Section 18. The errors are `≤ 1`, so `C₁₂ = 1` for large `q` (the paper only claims an absolute constant). -/
theorem lem202_one (H : Fam S r) (hL : Lg S L) (hS : Schottky)
    (hc : ∀ i, DifferentiableOn ℂ (S i).c (ball 0 r)) (hh : ∀ i, 0 < (S i).h ∧ (S i).h < (S i).n)
    {Rt : ι → Root} {c : ι → Comp} (hloc : ∃ (C : ℝ) (j₀ k₀ : ℕ), ∀ i, k₀ ≤ (S i).k → Loc (Rt i) (c i) C j₀)
    (hcF : ∀ i, (c i).F 0 = (S i).comp.F 0) (hc0 : ∀ i, (c i).z0 0 = (S i).comp.z0 0) (hch : ∀ i, (c i).zh 0 = (S i).comp.zh 0) :
    ∀ᶠ i in L, ∀ s t : ℝ, s ≤ t → ∀ v τ : ℝ → ℂ, ContinuousOn v (Icc s t) →
      (∀ d ∈ Icc s t, Tq (S i).q (v d) (τ d) ∧ ‖τ d‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) ∧ 0 < (S i).G (v d) 0) → ∀ a : ℕ,
      (∀ d ∈ Icc s t, ∀ b, b = a ∨ b = a + 1 →
        ‖pos (S i).comp (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * (b * (S i).q + JJ (S i).q)))‖ < 1 / 50 ∧
        ‖(S i).comp.A (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * (b * (S i).q + JJ (S i).q)))‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ)) →
      ∃ x : ℝ → ℂ, ContinuousOn x (Icc s t) ∧ ∀ d ∈ Icc s t,
        (Rt i).F^[JJ (S i).q] ((c i).psi (x d)) ∈ Om ((Rt i).D 0) (c i) (JJ (S i).q) (cOm * JJ (S i).q) ∧
        ‖x d - τ d + (S i).comp.A (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * (a * (S i).q + JJ (S i).q)))‖ ≤ 1 ∧
        ‖(c i).phi ((Rt i).F^[JJ (S i).q] ((c i).psi (x d))) - JJ (S i).q -
          (S i).comp.A (JJ (S i).q) (v d) ((S i).z (v d) ((S i).n * ((a + 1) * (S i).q + JJ (S i).q)))‖ ≤ 1 := by
  obtain ⟨CL, j₀, k₀, hloc⟩ := hloc
  obtain ⟨Sc, hSc⟩ := hS 1
  have hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ max Sc 1 := fun g h1 h2 h3 z hz => (hSc g h1 h2 h3 z hz).trans (le_max_left _ _)
  set Sm := max Sc 1 with hSm
  have hSm1 : 1 ≤ Sm := le_max_right _ _
  obtain ⟨Ce, hCe, h1⟩ := exit_pt H hL
  obtain ⟨Cs, hCs, h2⟩ := shift_root H hL
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hπ := Real.pi_gt_three
  have hcO := SatelliteTwoCoords.cOm_pos
  have hcO1 := SatelliteTwoCoords.cOm_le
  have hcw := Passage.cw_pos
  have hr := H.pass.r_pos
  set K := 24 * π * Sm + Cs + 8 * Sm + 1 with hK
  have hK0 : 0 < K := by positivity
  have hJr : Tendsto (fun i => ((JJ (S i).q : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hL.J_top
  filter_upwards [h1, h2, inj_J H hL, (hL.k_top H).eventually_ge_atTop (max k₀ k₁), hL.J_top.eventually_ge_atTop (max J₁ (2 * j₀)),
    hJr.eventually_ge_atTop (32000 * |CL| + 4 * Ce + 1 / r + 8 * |CL| / cOm + 40000 / cOm), q3_J hL (show 0 < cOm / 4000 by positivity),
    qv_le hL, Jv_small hL (show 0 < 1 / (1000 * K) by positivity), JJ_sq hL (show (0 : ℝ) < 1 / 4 by norm_num),
    hL.qr.eventually_gt_atTop 0, Jv_small hL hcw]
    with i b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 s t hst v τ hv hvτ a hab
  simp only [max_le_iff] at b4 b5
  set q := (S i).q with hq
  set J := JJ q with hJ
  set n := (S i).n with hn
  have L0 := hloc i b4.1
  have hu1 : 0 < 1 / r := by positivity
  have hu2 : 0 ≤ 8 * |CL| / cOm := by positivity
  have hu3 : 0 < 40000 / cOm := by positivity
  have hu4 := abs_nonneg CL
  have hu5 := le_abs_self CL
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : 1 ≤ J := by exact_mod_cast hJ0
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hBig : Big CL j₀ J := ⟨b5.2, by linarith⟩
  have hJc : 40000 ≤ cOm * J := by
    have : 40000 / cOm ≤ J := by linarith
    rw [div_le_iff₀ hcO] at this; linarith
  have hJCL : 8 * |CL| ≤ cOm * J := by
    have : 8 * |CL| / cOm ≤ J := by linarith
    rw [div_le_iff₀ hcO] at this; linarith
  have hρr : (1 : ℝ) / J ≤ r := by
    rw [div_le_iff₀ hJ0]
    have : 1 / r ≤ J := by linarith
    rw [div_le_iff₀ hr] at this; linarith
  have hJJ : (J : ℝ) ≤ J ^ 2 := JJ_le_sq q
  have h2J : J ≤ q := by
    have : (J : ℝ) ≤ q := by linarith
    exact_mod_cast this
  -- extension of the parameter to the real line
  set pr : ℝ → ℝ := fun d => (projIcc s t hst d : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprm : ∀ d, pr d ∈ Icc s t := fun d => (projIcc s t hst d).2
  have hpre : ∀ d ∈ Icc s t, pr d = d := fun d hd => by simp [hpr, projIcc_of_mem hst hd]
  set V : ℝ → ℂ := fun d => v (pr d) with hV
  have hVc : Continuous V := hv.comp_continuous hprc hprm
  have hqV : ∀ d, (q : ℝ) * ‖V d‖ ≤ 4 * π := fun d => (b8 _ _ (hvτ _ (hprm d)).1 (hvτ _ (hprm d)).2.1).2
  have hE : ∀ d, (J : ℝ) ^ 2 * ‖V d‖ ≤ 1 / (1000 * K) := fun d => b9 _ (hqV d)
  have hKE : ∀ d, K * ((J : ℝ) ^ 2 * ‖V d‖) ≤ 1 / 1000 := fun d => by
    calc K * ((J : ℝ) ^ 2 * ‖V d‖) ≤ K * (1 / (1000 * K)) := by gcongr; exact hE d
      _ = 1 / 1000 := by field_simp
  have hEn : ∀ d, 0 ≤ (J : ℝ) ^ 2 * ‖V d‖ := fun d => by positivity
  have hJV : ∀ d, (J : ℝ) * ‖V d‖ ≤ (J : ℝ) ^ 2 * ‖V d‖ := fun d => by gcongr
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 24 * π * Sm := by positivity
    linarith
  have hE1 : ∀ d, (J : ℝ) ^ 2 * ‖V d‖ ≤ 1 / 1000 := fun d => (le_mul_of_one_le_left (hEn d) hK1).trans (hKE d)
  have hVρ : ∀ d, ‖V d‖ < 1 / J / 4 := fun d => by
    rw [div_div, lt_div_iff₀ (by positivity)]
    linarith [hJV d, hE1 d]
  have hcJ : DifferentiableOn ℂ (S i).c (ball 0 (1 / J)) := (hc i).mono (ball_subset_ball hρr)
  have hVD : ∀ d, V d ∈ ball (0 : ℂ) (1 / J) := fun d => by
    rw [mem_ball_zero_iff]; have := hVρ d; have : 0 < 1 / (J : ℝ) := by positivity
    linarith [norm_nonneg (V d)]
  -- the two points
  set Q : ℝ → ℂ := fun d => (S i).z (V d) (n * (a * q + q - J)) with hQ
  set P : ℝ → ℂ := fun d => (S i).z (V d) (n * ((a + 1) * q + J)) with hP
  set β : ℝ → ℂ := fun d => (S i).comp.A J (V d) ((S i).z (V d) (n * (a * q + J))) with hβ
  have hPQ : ∀ d, (f ((S i).c (V d)))^[n * (2 * J)] (Q d) = P d := fun d => by
    simp only [hQ, hP, Rec.z]
    rw [← Function.iterate_add_apply, ← Nat.mul_add]
    congr 2
    have : a * q + q = (a + 1) * q := by ring
    omega
  have hQc : Continuous Q :=
    (ActualSibling20.iter_diffOn hcJ (differentiableOn_const 0) (n * (a * q + q - J))).continuousOn.comp_continuous hVc hVD
  have hPz : ∀ d, ∀ m ≤ 4 * J * n, P d ≠ (S i).z (V d) m := fun d m hm he => by
    have hVr : ‖V d‖ < r := by have := mem_ball_zero_iff.1 (hVD d); linarith
    have h3 := z_inj (H.bot i _ hVr) (hvτ _ (hprm d)).2.2 he
    have h5 : 4 * J < (a + 1) * q + J := by
      have h6 : (3 : ℝ) * J < q := by nlinarith
      have h7 : 3 * J < q := by exact_mod_cast h6
      nlinarith [Nat.zero_le (a * q)]
    have h8 : 0 < n := by have := hh i; omega
    have h9 : 4 * J * n < ((a + 1) * q + J) * n := Nat.mul_lt_mul_of_pos_right h5 h8
    rw [← h3, mul_comm n] at hm
    omega
  obtain ⟨hpa, hpb⟩ : (∀ d, _) ∧ (∀ d, _) := ⟨fun d => hab _ (hprm d) a (Or.inl rfl), fun d => hab _ (hprm d) (a + 1) (Or.inr rfl)⟩
  have hex := fun d => b1 (V d) (τ (pr d)) (hvτ _ (hprm d)).1 (hvτ _ (hprm d)).2.1 a (hpa d).1 (hpa d).2
  have hest' : ∀ w : ℂ, (J : ℝ) * ‖w‖ ≤ 2 * cw → Est (S i).comp J w (1 / 400) := fun w hw =>
    (hest i b4.2 J b5.1 w (by rw [norm_mul, Complex.norm_natCast]; exact hw)).2
  have EV : ∀ d, Est (S i).comp J (V d) (1 / 400) := fun d => hest' _ (by linarith [hJV d, b12 _ (hqV d)])
  have hJVn : ∀ d, ‖(J : ℂ) * V d‖ ≤ 2 * cw := fun d => by
    rw [norm_mul, Complex.norm_natCast]; linarith [hJV d, b12 _ (hqV d)]
  have hQpos : ∀ d, pos (S i).comp J (V d) (Q d) ∈ ball (-1 / 2 : ℂ) (1 / 200) := fun d => (hex d).1
  have hQb : ∀ d, ‖(S i).comp.b J (V d) (Q d) - (τ (pr d) - β d)‖ ≤ Ce / J := fun d => (hex d).2
  have hPp : ∀ d, ‖pos (S i).comp J (V d) (P d)‖ < 1 / 50 := fun d => (hpb d).1
  have hPA : ∀ d, ‖(S i).comp.A J (V d) (P d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := fun d => (hpb d).2
  have hPpos : ∀ d, ‖pos (S i).comp J (V d) (P d)‖ ≤ 1 / 1000 := fun d => by
    refine (SibP.pos_of_A (EV d) hJ0 (hJVn d) (by rw [mem_ball_zero_iff]; exact hPp d) (hPA d)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : cOm / 4000 * (J : ℝ) ≤ 1 / 1000 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0.le
    nlinarith
  have hQ1 : ∀ d, ‖pos (S i).comp J (V d) (Q d)‖ ≤ 1 := fun d => by
    have h3 := mem_ball_iff_norm.1 (hQpos d)
    have h4 := norm_le_norm_add_norm_sub' (pos (S i).comp J (V d) (Q d)) (-1 / 2)
    have h5 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  obtain ⟨Q0, P0, hQ0c, he0, hcar⟩ := carry (S i) hJ1 (show (0 : ℝ) < 1 / J by positivity) hSc hcJ (hh i) b3 hVc hVρ hQc hPQ hPz hQ1
    (fun d => (hPpos d).trans (by norm_num))
  have hdE : ∀ d, 8 * Sm / (1 / (J : ℝ)) * ‖V d‖ = 8 * Sm * (J * ‖V d‖) := fun d => by field_simp
  have hq0 : ∀ d, ‖pos (S i).comp J 0 (Q0 d) - pos (S i).comp J (V d) (Q d)‖ ≤ 8 * Sm * (J * ‖V d‖) := fun d => by
    rw [← hdE]; exact (hcar d).2.2.1
  have hp0 : ∀ d, ‖pos (S i).comp J 0 (P0 d) - pos (S i).comp J (V d) (P d)‖ ≤ 8 * Sm * (J * ‖V d‖) := fun d => by
    rw [← hdE]; exact (hcar d).2.2.2
  have hsm : ∀ d, 8 * Sm * (J * ‖V d‖) ≤ 1 / 1000 := fun d => by
    have h3 : 8 * Sm * (J * ‖V d‖) ≤ 8 * Sm * ((J : ℝ) ^ 2 * ‖V d‖) := mul_le_mul_of_nonneg_left (hJV d) (by positivity)
    have h4 : 8 * Sm * ((J : ℝ) ^ 2 * ‖V d‖) ≤ K * ((J : ℝ) ^ 2 * ‖V d‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (hEn d)
      have : 0 ≤ 24 * π * Sm := by positivity
      linarith
    linarith [hKE d]
  have hshift : ∀ d (y : ℝ), y ≤ 8 * Sm * (J * ‖V d‖) → 3 * π * J * y + Cs * (J : ℝ) ^ 2 * ‖V d‖ ≤ 1 / 1000 := fun d y hy => by
    have h3 : 3 * π * J * y ≤ 3 * π * J * (8 * Sm * (J * ‖V d‖)) := mul_le_mul_of_nonneg_left hy (by positivity)
    have h4 : 3 * π * J * (8 * Sm * (J * ‖V d‖)) = 24 * π * Sm * ((J : ℝ) ^ 2 * ‖V d‖) := by ring
    have h5 : K * ((J : ℝ) ^ 2 * ‖V d‖) = 24 * π * Sm * ((J : ℝ) ^ 2 * ‖V d‖) + Cs * (J : ℝ) ^ 2 * ‖V d‖
        + (8 * Sm + 1) * ((J : ℝ) ^ 2 * ‖V d‖) := by rw [hK]; ring
    have h6 : 0 ≤ (8 * Sm + 1) * ((J : ℝ) ^ 2 * ‖V d‖) := mul_nonneg (by linarith) (hEn d)
    linarith [hKE d]
  have hQ0pos : ∀ d, pos (S i).comp J 0 (Q0 d) ∈ ball (-1 / 2 : ℂ) (1 / 50) := fun d => by
    rw [mem_ball_iff_norm]
    have h3 := mem_ball_iff_norm.1 (hQpos d)
    have h4 := norm_add_le (pos (S i).comp J 0 (Q0 d) - pos (S i).comp J (V d) (Q d)) (pos (S i).comp J (V d) (Q d) - -1 / 2)
    rw [sub_add_sub_cancel] at h4
    linarith [hq0 d, hsm d]
  have hP0pos : ∀ d, ‖pos (S i).comp J 0 (P0 d)‖ < 1 / 400 := fun d => by
    have h4 := norm_le_norm_add_norm_sub' (pos (S i).comp J 0 (P0 d)) (pos (S i).comp J (V d) (P d))
    linarith [hp0 d, hsm d, hPpos d]
  have hbQ : ∀ d, ‖(S i).comp.b J 0 (Q0 d) - (S i).comp.b J (V d) (Q d)‖ ≤ 1 / 1000 := fun d => by
    have h3 := (b2 (V d) (hqV d) (pos (S i).comp J (V d) (Q d)) (pos (S i).comp J 0 (Q0 d))).2
      (ball_subset_ball (by norm_num) (hQpos d)) (hQ0pos d)
    rw [Comp.bx, Comp.bx, SibP.ch_pos he0, SibP.ch_pos (EV d).he] at h3
    exact h3.trans (hshift d _ (hq0 d))
  have hAP : ∀ d, ‖(S i).comp.A J 0 (P0 d) - (S i).comp.A J (V d) (P d)‖ ≤ 1 / 1000 := fun d => by
    have h3 := (b2 (V d) (hqV d) (pos (S i).comp J (V d) (P d)) (pos (S i).comp J 0 (P0 d))).1
      (by rw [mem_ball_zero_iff]; exact hPp d) (by rw [mem_ball_zero_iff]; linarith [hP0pos d])
    rw [Comp.Ax, Comp.Ax, SibP.ch_pos he0, SibP.ch_pos (EV d).he] at h3
    exact h3.trans (hshift d _ (hp0 d))
  have hCeJ : Ce / J ≤ 1 / 4 := by rw [div_le_iff₀ hJ0]; linarith
  have hbτ : ∀ d, ‖(S i).comp.b J 0 (Q0 d) - (τ (pr d) - β d)‖ ≤ 1 / 4 + 1 / 1000 := fun d => by
    have h4 := norm_add_le ((S i).comp.b J 0 (Q0 d) - (S i).comp.b J (V d) (Q d)) ((S i).comp.b J (V d) (Q d) - (τ (pr d) - β d))
    rw [sub_add_sub_cancel] at h4
    linarith [hbQ d, hQb d]
  obtain ⟨-, -, -, eA, eb⟩ := comp_congr (hcF i) (hc0 i) (hch i) J
  have epos : ∀ z, pos (c i) J 0 z = pos (S i).comp J 0 z := fun z => by
    obtain ⟨e1, e2, -⟩ := comp_congr (hcF i) (hc0 i) (hch i) J
    rw [pos, pos, e1, e2]
  have hRF : (Rt i).F = (f ((S i).c 0))^[n] := by rw [← L0.F_eq, hcF i]; rfl
  have hc4 : cOm / 4000 * (J : ℝ) ≤ J / 16000 := by
    have : cOm / 4000 * (J : ℝ) ≤ 1 / 16000 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0.le
    linarith
  have hJbig : (40000 : ℝ) ≤ J := by
    have : cOm * (J : ℝ) ≤ 1 * J := by gcongr; linarith
    linarith
  obtain ⟨x, hxc, hx⟩ := at_root L0 hBig hQ0c (P0 := P0) (fun d => by rw [hRF, ← Function.iterate_mul]; exact (hcar d).1)
    (fun d => by rw [epos]; exact hQ0pos d) (fun d => by
      rw [eb]
      have h3 := norm_le_norm_add_norm_sub' ((S i).comp.b J 0 (Q0 d)) (τ (pr d) - β d)
      have h4 := norm_sub_le (τ (pr d)) (β d)
      have h5 := (hvτ _ (hprm d)).2.1
      have h6 : ‖β d‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := (hpa d).2
      linarith [hbτ d]) (fun d => by rw [epos]; exact hP0pos d) (fun d => by
      rw [eA]
      have h3 := norm_le_norm_add_norm_sub' ((S i).comp.A J 0 (P0 d)) ((S i).comp.A J (V d) (P d))
      linarith [hAP d, hPA d]) (by
      have h3 : 2 * CL / J ≤ 2 * |CL| := by
        rw [div_le_iff₀ hJ0]; nlinarith
      linarith)
  have hCL : 8 * CL / J ≤ 1 / 4 := by rw [div_le_iff₀ hJ0]; linarith
  have hCL2 : 2 * CL / J ≤ 1 / 4 := by rw [div_le_iff₀ hJ0]; linarith
  refine ⟨x, hxc.continuousOn, fun d hd => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := hx d
  have ed := hpre d hd
  have eV : V d = v d := by rw [hV]; simp only [ed]
  rw [eb] at x3
  rw [eA] at x4
  have y1 := hbτ d
  have y2 := hAP d
  simp only [hβ, hP, eV, ed] at y1 y2
  rw [x1]
  refine ⟨x2, ?_, ?_⟩
  · have h4 := norm_add_le (x d - (S i).comp.b J 0 (Q0 d)) ((S i).comp.b J 0 (Q0 d) -
      (τ d - (S i).comp.A J (v d) ((S i).z (v d) (n * (a * q + J)))))
    rw [sub_add_sub_cancel, ← sub_add] at h4
    linarith
  · have h4 := norm_add_le ((c i).phi (P0 d) - J - (S i).comp.A J 0 (P0 d)) ((S i).comp.A J 0 (P0 d) -
      (S i).comp.A J (v d) ((S i).z (v d) (n * ((a + 1) * q + J))))
    rw [sub_add_sub_cancel] at h4
    linarith

end


end GeneralMultibrot.ActualSibling21
