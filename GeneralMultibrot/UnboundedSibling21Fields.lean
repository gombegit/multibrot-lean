/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling21Objects
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.SatelliteTwoCoordsLoc
public import GeneralMultibrot.UnboundedSibling20Final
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
open GeneralMultibrot.ParamRays (rayG rayPt dp Full)
open GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualSibling19 (Sb)
section fields
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι} (H : Fam S r) (hL : Lg S L)
  {RT : ℝ} {chart : ι → ℂ → ℂ} {c : ι → ℝ → ℂ}
include H hL

/-- the chart at `J` at the parameters with `|τ| ≤ q^{1/3}` -/
lemma near_est : ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) →
    ‖v‖ < r ∧ Est (S i).comp (JJ (S i).q) v (1 / 400) ∧ ‖(JJ (S i).q : ℂ) * v‖ ≤ 2 * cw ∧ (0 : ℝ) < JJ (S i).q := by
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hcw := Passage.cw_pos
  filter_upwards [(hL.k_top H).eventually_ge_atTop k₁, hL.J_top.eventually_ge_atTop J₁, qv_le hL, Jv_small hL hcw]
    with i a1 a2 a3 a4 v τ hT hτ
  have hqv := (a3 v τ hT hτ).2
  have hJ0 : (0 : ℝ) < JJ (S i).q := by exact_mod_cast hJ₁.trans a2
  have hJv : ‖(JJ (S i).q : ℂ) * v‖ ≤ 2 * cw := by
    rw [norm_mul, Complex.norm_natCast]
    have := mul_le_mul_of_nonneg_right (JJ_le_sq (S i).q) (norm_nonneg v)
    linarith [a4 v hqv]
  obtain ⟨h1, h2⟩ := hest i a1 _ a2 v hJv
  exact ⟨h1, h2, hJv, hJ0⟩

variable (hRT : 0 ≤ RT) (hi : ∀ i, InjOn (chart i) {T | RT < ‖T‖}) (hd : ∀ i, DifferentiableOn ℂ (chart i) {T | RT < ‖T‖})
  (hc : ∀ i, ContinuousOn (c i) (Ici (((S i).q : ℝ) - 4)))
include hRT hi hd hc

omit hRT hi hd hc in
lemma near_est' : ∀ᶠ i in L, ∀ d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)),
    ‖vF RT (S i).q (chart i) (c i) d‖ < r ∧ Est (S i).comp (JJ (S i).q) (vF RT (S i).q (chart i) (c i) d) (1 / 400) ∧
    ‖(JJ (S i).q : ℂ) * vF RT (S i).q (chart i) (c i) d‖ ≤ 2 * cw ∧ (0 : ℝ) < JJ (S i).q := by
  filter_upwards [near_est H hL] with i h d hdN using h _ _ (vF_Tq d) (tauF_spec hdN).2

/-- the field `pos_cont` -/
theorem f_pos_cont : ∀ᶠ i in L, ∀ j : ℕ, ContinuousOn (posF (S i) RT (chart i) (c i) j)
    (Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ))) := by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h j d hdN
  obtain ⟨hr, E, -, -⟩ := h d hdN
  have hv := vF_cont hRT (hi i) (hd i) (hc i) d hdN
  set J := JJ (S i).q
  set N := j * (S i).q + J
  have hmem : vF RT (S i).q (chart i) (c i) d ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hr
  have hg : ContinuousAt (fun v => ((S i).comp.u N v - (S i).comp.u J v) / (S i).comp.e J v) (vF RT (S i).q (chart i) (c i) d) :=
    (((Passage.u_an H.pass i N _ hmem).continuousAt.sub (Passage.u_an H.pass i J _ hmem).continuousAt).div
      (Passage.e_an H.pass i J _ hmem).continuousAt E.he)
  have e : posF (S i) RT (chart i) (c i) j = fun d => ((S i).comp.u N (vF RT (S i).q (chart i) (c i) d) -
      (S i).comp.u J (vF RT (S i).q (chart i) (c i) d)) / (S i).comp.e J (vF RT (S i).q (chart i) (c i) d) := by
    funext d; rw [posF, pos, Rec.comp_u, Rec.comp_u]
  rw [e]
  exact hg.comp_continuousWithinAt hv

/-- the field `AJ_cont` -/
theorem f_AJ_cont : ∀ᶠ i in L, ContinuousOn (Function.uncurry (AJF (S i) RT (chart i) (c i)))
    (Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)) ×ˢ ball 0 (1 / 50)) := by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h
  rintro ⟨d, x⟩ ⟨hdN, hx⟩
  obtain ⟨hr, E, -, -⟩ := h d hdN
  set J := JJ (S i).q
  set N := Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ))
  set V := vF RT (S i).q (chart i) (c i)
  have hv := vF_cont hRT (hi i) (hd i) (hc i) d hdN
  have hmem : V d ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hr
  have hz : (S i).comp.ch J (V d) x ∈ (S i).comp.ch J (V d) '' Nn :=
    ⟨x, Passage.ball_zero_sub (ball_subset_ball (by norm_num) hx), rfl⟩
  have hA := (Passage.A_joint H.pass i hr E hz).continuousAt
  have hV : ContinuousWithinAt (fun p : ℝ × ℂ => V p.1) (N ×ˢ ball 0 (1 / 50)) (d, x) :=
    ContinuousWithinAt.comp (g := V) (f := fun p : ℝ × ℂ => p.1) hv continuousWithinAt_fst fun p hp => hp.1
  have hu : ContinuousWithinAt (fun p : ℝ × ℂ => (S i).comp.u J (V p.1)) (N ×ˢ ball 0 (1 / 50)) (d, x) :=
    ContinuousAt.comp_continuousWithinAt (g := (S i).comp.u J) (f := fun p : ℝ × ℂ => V p.1)
      (Passage.u_an H.pass i J _ hmem).continuousAt hV
  have he : ContinuousWithinAt (fun p : ℝ × ℂ => (S i).comp.e J (V p.1)) (N ×ˢ ball 0 (1 / 50)) (d, x) :=
    ContinuousAt.comp_continuousWithinAt (g := (S i).comp.e J) (f := fun p : ℝ × ℂ => V p.1)
      (Passage.e_an H.pass i J _ hmem).continuousAt hV
  have hin : ContinuousWithinAt (fun p : ℝ × ℂ => ((V p.1, (S i).comp.ch J (V p.1) p.2) : ℂ × ℂ)) (N ×ˢ ball 0 (1 / 50)) (d, x) :=
    hV.prodMk (hu.add (he.mul continuousWithinAt_snd))
  exact ContinuousAt.comp_continuousWithinAt (g := fun p : ℂ × ℂ => (S i).comp.A J p.1 p.2)
    (f := fun p : ℝ × ℂ => ((V p.1, (S i).comp.ch J (V p.1) p.2) : ℂ × ℂ)) hA hin

omit hRT hi hd hc in
/-- the field `AJ_lower` (Lemma 16.7(b)) -/
theorem f_AJ_lower : ∀ᶠ i in L, ∀ d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)), ∀ x ∈ ball (0 : ℂ) (1 / 50),
    π * JJ (S i).q * ‖x‖ ≤ ‖AJF (S i) RT (chart i) (c i) d x‖ := by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h d hdN x hx
  obtain ⟨-, E, hJv, hJ0⟩ := h d hdN
  have h1 := (E.Ax_lips hJ0 hJv hx (mem_ball_self (by norm_num))).1
  rw [Passage.Est.Ax_zero, sub_zero, sub_zero] at h1
  exact h1

omit hRT hd hc in
/-- the field `passage` (Proposition 16.9(a) with `j = l`, `β = 0`) -/
theorem f_passage : ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∀ᶠ i in L, ∀ d : ℝ, ((S i).q : ℝ) - 4 ≤ d → d ≤ 2 * (S i).q →
    ∀ τ, At RT (S i).q (chart i) (c i) d τ → ‖τ‖ ≤ c₂ * ll (S i).q →
    ‖bF (S i) RT (chart i) (c i) d - τ‖ ≤ C / ll (S i).q := by
  obtain ⟨c₂, C, hc2, hC, h⟩ := SibP.ray_passage H hL
  refine ⟨min c₂ 1, C, by positivity, hC, ?_⟩
  filter_upwards [h, hL.qr.eventually_ge_atTop 1] with i a1 a2 d _ _ τ hA hτ
  have hl : (ll (S i).q : ℝ) ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) :=
    (SibP.ll_le _).trans (Real.rpow_le_rpow_of_exponent_le a2 (by norm_num))
  have hl0 : (0 : ℝ) ≤ ll (S i).q := Nat.cast_nonneg _
  have hτ1 : ‖τ‖ ≤ ll (S i).q := hτ.trans (by have := min_le_right c₂ 1; nlinarith)
  have e := tauF_eq (hi i) hA (hτ1.trans hl)
  have hT := vF_Tq (RT := RT) (chart := chart i) (c := c i) (q := (S i).q) d
  rw [e] at hT
  have := a1 _ τ hT (hτ.trans (by gcongr; exact min_le_left _ _))
  rw [bF]; exact this

end fields
section fields
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι} (H : Fam S r) (hL : Lg S L)
  {RT : ℝ} {chart : ι → ℂ → ℂ} {c : ι → ℝ → ℂ}
  (hRT : 0 ≤ RT) (hi : ∀ i, InjOn (chart i) {T | RT < ‖T‖}) (hd : ∀ i, DifferentiableOn ℂ (chart i) {T | RT < ‖T‖})
  (hc : ∀ i, ContinuousOn (c i) (Ici (((S i).q : ℝ) - 4)))
  (hchart : ∀ i T, chart i T = (S i).c (2 * π * I / T)) (honray : ∀ i (d : ℝ) (v : ℂ), c i d = (S i).c v → (S i).OnRay v d)
include H hL hRT hi hd hc hchart honray

omit H hL hRT hi hd hc in
lemma onRay_vF {i : ι} {d : ℝ} (hdN : d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ))) :
    (S i).OnRay (vF RT (S i).q (chart i) (c i) d) d :=
  honray i d _ (by rw [(tauF_spec hdN).1.2, hchart]; rfl)

omit hRT hi hd hc hchart honray in
lemma AJF_posF' : ∀ᶠ i in L, ∀ d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)), ∀ j : ℕ,
    AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) j d) =
      (S i).comp.A (JJ (S i).q) (vF RT (S i).q (chart i) (c i) d)
        ((S i).z (vF RT (S i).q (chart i) (c i) d) ((S i).n * (j * (S i).q + JJ (S i).q))) := by
  filter_upwards [near_est' H hL (RT := RT) (chart := chart) (c := c)] with i h d hdN j
  rw [AJF, posF, Comp.Ax, SibP.ch_pos (h d hdN).2.1.he]

omit H hRT hd hc in
/-- the field `lem205` (Lemma 20.5), from `Sib20.lemma_20_5_act` -/
theorem f_lem205 {η : ℝ} (hη1 : η ≤ 1)
    (h : ∀ κ > 0, ∀ᶠ i in L, ∀ ρ : ℝ, ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) → ∀ d : ℝ,
      ((S i).q : ℝ) - 4 ≤ d → d ≤ 2 * (S i).q - ρ → ∀ v τ : ℂ, (S i).OnRay v d → Tq (S i).q v τ → ‖τ‖ ≤ η * ρ →
      ‖(S i).comp.b (ll (S i).q) v ((S i).z v ((S i).n * ((S i).q - ll (S i).q)))‖ ≤ κ * ll (S i).q)
    {η' : ℝ} (hη' : η' ≤ η) :
    ∀ κ > 0, ∀ᶠ i in L, ∀ ρ : ℝ, ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) → ∀ d : ℝ,
      ((S i).q : ℝ) - 4 ≤ d → d ≤ 2 * (S i).q - ρ → ∀ τ, At RT (S i).q (chart i) (c i) d τ → ‖τ‖ ≤ η' * ρ →
      ‖bF (S i) RT (chart i) (c i) d‖ ≤ κ * ll (S i).q := by
  intro κ hκ
  filter_upwards [h κ hκ, hL.qr.eventually_ge_atTop 1] with i a1 a2 ρ hρ1 hρ2 d hd1 hd2 τ hA hτ
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ1
  have h3 : ((S i).q : ℝ) ^ (1 / 4 : ℝ) ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le a2 (by norm_num)
  have hτ3 : ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
  have hN : d ∈ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)) := ⟨hd1, τ, hA, hτ3⟩
  have e := tauF_eq (hi i) hA hτ3
  have hT := vF_Tq (RT := RT) (chart := chart i) (c := c i) (q := (S i).q) d
  rw [e] at hT
  exact a1 ρ hρ1 hρ2 d hd1 hd2 _ τ (onRay_vF hchart honray hN) hT (hτ.trans (by nlinarith))

/-- the field `lem206` (Lemma 20.6), from `Sib20.lemma_20_6_act`, with `C₇ = 2` -/
theorem f_lem206 {η : ℝ} (hη1 : η ≤ 1)
    (h : ∀ᶠ i in L, ∀ (m : ℕ) (ρ' ρ s₁ : ℝ) (v τ : ℝ → ℂ), 1 ≤ m →
      ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) → s₁ ≤ (S i).q - ρ →
      ContinuousOn v (Icc (-ρ') s₁) →
      (∀ t ∈ Icc (-ρ') s₁, (S i).OnRay (v t) ((m + 1) * (S i).q + t) ∧ Tq (S i).q (v t) (τ t) ∧ ‖τ t‖ ≤ η * ρ) →
      ∀ t ∈ Icc (-ρ') s₁,
        ‖pos (S i).comp (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q)))‖ < 1 / 50 ∧
        ‖(S i).comp.A (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q))) - τ t‖ ≤ 2 * ρ' ∧
        |((S i).comp.A (JJ (S i).q) (v t) ((S i).z (v t) ((S i).n * (m * (S i).q + JJ (S i).q))) - τ t).im| ≤ ll (S i).q)
    {η' : ℝ} (hη' : η' ≤ η) :
    ∀ᶠ i in L, ∀ m : ℕ, 1 ≤ m → ∀ ρ' ρ, ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ d₁, (m + 1) * (S i).q - ρ' ≤ d₁ → d₁ ≤ (m + 2) * (S i).q - ρ →
      (∀ d ∈ Icc ((m + 1) * (S i).q - ρ') d₁, ∃ τ, At RT (S i).q (chart i) (c i) d τ ∧ ‖τ‖ ≤ η' * ρ) →
      ∀ d ∈ Icc ((m + 1) * (S i).q - ρ') d₁, ∀ τ, At RT (S i).q (chart i) (c i) d τ →
        ‖posF (S i) RT (chart i) (c i) m d‖ < 1 / 50 ∧
        ‖AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) m d) - τ‖ ≤ 2 * ρ' ∧
        |(AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) m d) - τ).im| ≤ ll (S i).q := by
  filter_upwards [h, AJF_posF' H hL (RT := RT) (chart := chart) (c := c), hL.qr.eventually_ge_atTop 1] with i a1 a3 a2
    m hm ρ' ρ hρ'1 hρ' hρ2 d₁ hd₁ hd₁' hall d hdI τ hA
  set q := (S i).q
  have hq1 : (1 : ℝ) ≤ q := a2
  have h3 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le a2 (by norm_num)
  have h4 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ q := by
    have := Real.rpow_le_rpow_of_exponent_le a2 (show (1 / 4 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have hρ0 : 0 ≤ ρ := le_trans (le_trans (by positivity) hρ'1) hρ'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : ∀ τ : ℂ, ‖τ‖ ≤ η' * ρ → ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := fun τ hτ => by nlinarith
  have hIN : ∀ d ∈ Icc ((m + 1) * (q : ℝ) - ρ') d₁, d ∈ Near RT q (chart i) (c i) ((q : ℝ) ^ (1 / 3 : ℝ)) := fun d hd => by
    obtain ⟨τ, h5, h6⟩ := hall d hd
    refine ⟨?_, τ, h5, hsmall τ h6⟩
    have : (2 : ℝ) * q ≤ (m + 1) * q := by nlinarith
    linarith [hd.1]
  set v : ℝ → ℂ := fun t => vF RT q (chart i) (c i) ((m + 1) * q + t) with hv
  set τt : ℝ → ℂ := fun t => tauF RT q (chart i) (c i) ((m + 1) * q + t) with hτt
  set s₁ := d₁ - (m + 1) * q
  have hmap : ∀ t ∈ Icc (-ρ') s₁, (m + 1) * (q : ℝ) + t ∈ Icc ((m + 1) * (q : ℝ) - ρ') d₁ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvc : ContinuousOn v (Icc (-ρ') s₁) :=
    (vF_cont hRT (hi i) (hd i) (hc i)).comp (by fun_prop) fun t ht => hIN _ (hmap t ht)
  have key := a1 m ρ' ρ s₁ v τt hm hρ'1 hρ' hρ2 (by simp only [s₁]; linarith) hvc (fun t ht => by
    have hN := hIN _ (hmap t ht)
    obtain ⟨τ', h5, h6⟩ := hall _ (hmap t ht)
    refine ⟨onRay_vF hchart honray hN, vF_Tq _, ?_⟩
    rw [hτt]; dsimp only; rw [tauF_eq (hi i) h5 (hsmall τ' h6)]
    exact h6.trans (by nlinarith)) (d - (m + 1) * q) ⟨by linarith [hdI.1], by linarith [hdI.2]⟩
  have ed : (m + 1) * (q : ℝ) + (d - (m + 1) * q) = d := by ring
  simp only [hv, hτt, ed] at key
  have hN := hIN d hdI
  rw [(tauF_spec hN).1.uniq (hi i) hA] at key
  rw [a3 d hN m]
  exact ⟨key.1, key.2.1, key.2.2⟩

/-- **the field `lem202` (Lemma 20.2)**, with `C₁₂ = 1`, from `lem202_one` -/
theorem f_lem202 (hS : Schottky)
    (hcd : ∀ i, DifferentiableOn ℂ (S i).c (ball 0 r)) (hh : ∀ i, 0 < (S i).h ∧ (S i).h < (S i).n)
    {Rt : ι → Root} {cc : ι → Comp} (hloc : ∃ (C : ℝ) (j₀ k₀ : ℕ), ∀ i, k₀ ≤ (S i).k → Loc (Rt i) (cc i) C j₀)
    (hcF : ∀ i, (cc i).F 0 = (S i).comp.F 0) (hc0 : ∀ i, (cc i).z0 0 = (S i).comp.z0 0) (hch : ∀ i, (cc i).zh 0 = (S i).comp.zh 0)
    {F : ι → ℂ → ℂ} (hF : ∀ i, (Rt i).F = F i) :
    ∀ᶠ i in L, ∀ m : ℕ, 1 ≤ m → ∀ s t, s ≤ t → Icc s t ⊆ Near RT (S i).q (chart i) (c i) (((S i).q : ℝ) ^ (1 / 3 : ℝ)) →
      (∀ d ∈ Icc s t, ∀ j ≤ m, ‖posF (S i) RT (chart i) (c i) j d‖ < 1 / 50 ∧
        ‖AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) j d)‖ ≤ ((S i).q : ℝ) ^ (1 / 3 : ℝ)) →
      ∃ x : ℕ → ℝ → ℂ, ∀ j, 1 ≤ j → j ≤ m → ContinuousOn (x j) (Icc s t) ∧ ∀ d ∈ Icc s t,
        (F i)^[JJ (S i).q] ((cc i).psi (x j d)) ∈
          (fun (a : ℤ) (r : ℝ) => Om ((Rt i).D 0) (cc i) a.toNat r) (JJ (S i).q) (cOm * JJ (S i).q) ∧
        ∀ τ, At RT (S i).q (chart i) (c i) d τ →
          ‖x j d - τ + AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) (j - 1) d)‖ ≤ 1 ∧
          ‖SatelliteChains.Phi (F i) (cc i).psi (cc i).phi (JJ (S i).q) (x j d) -
            AJF (S i) RT (chart i) (c i) d (posF (S i) RT (chart i) (c i) j d)‖ ≤ 1 := by
  filter_upwards [lem202_one H hL hS hcd hh hloc hcF hc0 hch, AJF_posF' H hL (RT := RT) (chart := chart) (c := c)] with i a1 a2
    m hm s t hst hsub hβ
  set q := (S i).q
  have hv := (vF_cont hRT (hi i) (hd i) (hc i)).mono hsub
  have hvτ : ∀ d ∈ Icc s t, Tq q (vF RT q (chart i) (c i) d) (tauF RT q (chart i) (c i) d) ∧
      ‖tauF RT q (chart i) (c i) d‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) ∧ 0 < (S i).G (vF RT q (chart i) (c i) d) 0 := fun d hd => by
    refine ⟨vF_Tq d, (tauF_spec (hsub hd)).2, ?_⟩
    rw [(onRay_vF hchart honray (hsub hd)).1]; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _
  have ex : ∀ j : ℕ, ∃ x : ℝ → ℂ, 1 ≤ j → j ≤ m → ContinuousOn x (Icc s t) ∧ ∀ d ∈ Icc s t,
      (Rt i).F^[JJ q] ((cc i).psi (x d)) ∈ Om ((Rt i).D 0) (cc i) (JJ q) (cOm * JJ q) ∧
      ‖x d - tauF RT q (chart i) (c i) d + (S i).comp.A (JJ q) (vF RT q (chart i) (c i) d)
        ((S i).z (vF RT q (chart i) (c i) d) ((S i).n * ((j - 1 : ℕ) * q + JJ q)))‖ ≤ 1 ∧
      ‖(cc i).phi ((Rt i).F^[JJ q] ((cc i).psi (x d))) - JJ q - (S i).comp.A (JJ q) (vF RT q (chart i) (c i) d)
        ((S i).z (vF RT q (chart i) (c i) d) ((S i).n * (((j - 1 : ℕ) + 1) * q + JJ q)))‖ ≤ 1 := fun j => by
    by_cases hj : 1 ≤ j ∧ j ≤ m
    · obtain ⟨x, hx1, hx2⟩ := a1 s t hst _ _ hv hvτ (j - 1) (fun d hd b hb => by
        have hbm : b ≤ m := by rcases hb with rfl | rfl <;> omega
        obtain ⟨b1, b2⟩ := hβ d hd b hbm
        rw [a2 d (hsub hd) b] at b2
        exact ⟨b1, b2⟩)
      exact ⟨x, fun _ _ => ⟨hx1, hx2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose x hx using ex
  refine ⟨x, fun j hj1 hj2 => ⟨(hx j hj1 hj2).1, fun d hd => ?_⟩⟩
  obtain ⟨b1, b2, b3⟩ := (hx j hj1 hj2).2 d hd
  have ej : (j - 1 : ℕ) + 1 = j := by omega
  rw [ej] at b3
  rw [hF] at b1 b3
  refine ⟨by simpa using b1, fun τ hA => ?_⟩
  have e : tauF RT q (chart i) (c i) d = τ := (tauF_spec (hsub hd)).1.uniq (hi i) hA
  rw [e] at b2
  rw [a2 d (hsub hd), a2 d (hsub hd)]
  exact ⟨b2, b3⟩

end fields

end GeneralMultibrot.ActualSibling21
