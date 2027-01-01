/-
Private GeneralMultibrot research development.
General-degree A.2 second case: Steps 1--4 (cost vanishing, separation,
limit domain, and return identity on that domain). Adapted from Kurik,
MLC/LemmaA2.lean lines 2703--3354, and the degree-neutral Schwarz-Pick
portion of MLC/DiskGeom.lean; pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
The only dynamical substitutions in this segment are the actual degree-d
factor and 2d log K in Lemma 2.4; metric squares remain unchanged.
-/
module
public import GeneralMultibrot.UnboundedA2CaseGeometry
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
namespace Pick

/-- `|1 - ā z|² = |z - a|² + (1 - |z|²)(1 - |a|²)` -/
lemma sq_one_sub (a z : ℂ) : ‖1 - conj a * z‖ ^ 2 = ‖z - a‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]; ring

/-- the automorphism of the disk that takes `a` to `0` -/
noncomputable def φ (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

lemma pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]

lemma den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 := sq_one_sub a z
  rw [h, norm_zero] at h1
  nlinarith [mul_pos (pos hz) (pos ha), sq_nonneg ‖z - a‖]

lemma φ_sq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖φ a z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  have h := norm_pos_iff.2 (den_ne ha hz)
  rw [φ, norm_div, div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), sq_one_sub]; ring

lemma φ_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖φ a z‖ < 1 := by
  have h := norm_pos_iff.2 (den_ne ha hz)
  have h1 := φ_sq ha hz
  have h2 : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := div_pos (mul_pos (pos hz) (pos ha)) (by positivity)
  nlinarith [norm_nonneg (φ a z)]

lemma φ_diff {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (φ a) (ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => z - a) (ball 0 1) := differentiableOn_id.sub_const a
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1 - conj a * z) (ball 0 1) :=
    (differentiableOn_id.const_mul (conj a)).const_sub 1
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, (fun z : ℂ => 1 - conj a * z) z ≠ 0 := fun z hz => den_ne ha (mem_ball_zero_iff.1 hz)
  exact h1.div h2 h3

lemma φ_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : φ (-a) (φ a z) = z := by
  have h := den_ne ha hz
  have h1 : (1 : ℂ) - conj a * a ≠ 0 := den_ne ha ha
  have h2 : (1 : ℂ) - conj (-a) * φ a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [φ, map_neg]; field_simp; ring
  rw [show φ (-a) (φ a z) = (φ a z - -a) / (1 - conj (-a) * φ a z) from rfl, h2]
  have h3 : φ a z - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [φ, sub_neg_eq_add, div_add' _ _ _ h]; congr 1; ring
  rw [h3, div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ h1]

/-- Schwarz-Pick, pseudo-hyperbolic form -/
theorem φ_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {u v : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖φ (f v) (f u)‖ ≤ ‖φ v u‖ := by
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  set g := fun w => φ (f v) (f (φ (-v) w)) with hg
  have h0 : φ (-v) 0 = v := by simp [φ]
  have hg0 : g 0 = 0 := by simp only [hg, h0]; simp [φ]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (φ_diff (hm v hv)).comp
    (hf.comp (φ_diff hv') fun w hw => by simpa using φ_lt hv' (by simpa using hw))
    fun w hw => by simpa using hm _ (φ_lt hv' (by simpa using hw))
  have hmaps : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun w hw => by
    rw [hg0, mem_closedBall_zero_iff]; exact (φ_lt (hm v hv) (hm _ (φ_lt hv' (by simpa using hw)))).le
  have h1 := dist_le_div_mul_dist_of_mapsTo_ball hgd hmaps (z := φ v u) (by simpa using φ_lt hv hu)
  rw [hg0, dist_zero_right, dist_zero_right, div_one, one_mul] at h1
  simpa only [hg, φ_neg hv hu] using h1


end Pick

variable [Deg : CuspDegree]

section one
variable {T : CuspTheory} {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {K ε : ℝ}

lemma window {g : ZMod p → ℝ} (hg : ∀ i, 0 ≤ g i) (i₀ : ZMod p) {k : ℕ} (hk : k ≤ p) :
    ∑ j ∈ Finset.range k, g (i₀ + j) ≤ ∑ i, g i := by
  have hinj : InjOn (fun j : ℕ => i₀ + (j : ZMod p)) (Finset.range k : Set ℕ) := fun a ha b hb hab => by
    have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have h1 := add_left_cancel hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  rw [← Finset.sum_image (f := g) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

open Classical in
/-- `E ⊇ B` and `E' ⊇ E ∪ f(E) ∪ {c}`: the situation of (2.3) and (A.2). -/
structure Step (B : Cycle c p) (E E' : Finset ℂ) : Prop where
  sub : bfin B ⊆ E
  le : E ⊆ E'
  crit : c ∈ E'
  inv : ∀ e ∈ E, f c e ∈ E'

lemma Step.mem {E E' : Finset ℂ} (h : Step B E E') (i : ZMod p) : B.b i ∈ E := h.sub ((mem_bfin B).2 (mem_range_self i))

lemma Step.two {E E' : Finset ℂ} (h : Step B E E') (hp : 2 ≤ p) : 2 ≤ E.card :=
  hp.trans ((card_bfin B).symm.le.trans (Finset.card_le_card h.sub))

lemma Step.pre {E E' : Finset ℂ} (h : Step B E E') : E ⊆ preim c E' := fun e he => mem_preim.2 (h.inv e he)

/-- One step along the cycle for the cusp radii (the second identity of (A.2)). -/
lemma Step.log_R (N : CuspLemmas T) (hp : 2 ≤ p) (hμ : B.mult ≠ 0) {E E' : Finset ℂ} (h : Step B E E') (i : ZMod p) :
    Real.log (T.R E (B.b (i + 1))) - T.cost E E' (B.b (i + 1)) =
      Real.log ‖factor Deg.d (B.b i)‖ + Real.log (T.R E (B.b i)) - T.cost E (preim c E') (B.b i) := by
  have hE := h.two hp
  have hE' : 2 ≤ E'.card := hE.trans (Finset.card_le_card h.le)
  have hP : 2 ≤ (preim c E').card := hE.trans (Finset.card_le_card h.pre)
  have h0 : B.b i ≠ 0 := B.b_ne hμ i
  have h1 : f c (B.b i) = B.b (i + 1) := (B.step i).symm
  have h2 := N.cover c E' hE' h.crit _ h0 (h.inv _ (h.mem i))
  rw [h1] at h2
  have r1 := CuspTheory.R_pos (T := T) hE (h.mem (i + 1))
  have r2 := CuspTheory.R_pos (T := T) hE' (h.le (h.mem (i + 1)))
  have r3 := CuspTheory.R_pos (T := T) hE (h.mem i)
  have r4 := CuspTheory.R_pos (T := T) hP (h.pre (h.mem i))
  have h3 : 0 < ‖factor Deg.d (B.b i)‖ := norm_pos_iff.2 (factor_ne_zero Deg.hd h0)
  rw [CuspTheory.cost, CuspTheory.cost, Real.log_div r1.ne' r2.ne', Real.log_div r3.ne' r4.ne', ← h2,
    Real.log_mul h3.ne' r4.ne']
  ring

lemma sum_log (hμ : B.mult ≠ 0) : ∑ i, Real.log ‖factor Deg.d (B.b i)‖ = Real.log ‖B.mult‖ := by
  rw [Cycle.mult, norm_prod, Real.log_prod]
  exact fun i _ => (norm_pos_iff.2 (factor_ne_zero Deg.hd (B.b_ne hμ i))).ne'

/-- The costs of the full preimage add up to `log |μ|` plus the costs of `E'`. -/
lemma Step.sum_pre (N : CuspLemmas T) (hp : 2 ≤ p) (hμ : B.mult ≠ 0) {E E' : Finset ℂ} (h : Step B E E') :
    ∑ i, T.cost E (preim c E') (B.b i) = Real.log ‖B.mult‖ + ∑ i, T.cost E E' (B.b i) := by
  have h1 : ∑ i : ZMod p, (Real.log (T.R E (B.b (i + 1))) - T.cost E E' (B.b (i + 1))) =
      ∑ i, (Real.log ‖factor Deg.d (B.b i)‖ + Real.log (T.R E (B.b i)) - T.cost E (preim c E') (B.b i)) :=
    Finset.sum_congr rfl fun i _ => h.log_R N hp hμ i
  have h2 : ∑ i : ZMod p, (Real.log (T.R E (B.b (i + 1))) - T.cost E E' (B.b (i + 1))) =
      ∑ i, (Real.log (T.R E (B.b i)) - T.cost E E' (B.b i)) :=
    _root_.Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun i => Real.log (T.R E (B.b i)) - T.cost E E' (B.b i)
  rw [h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_log hμ] at h1
  linarith

/-- **Step 2**, for one member: (A.7) with an explicit constant. -/
theorem separation (N : CuspLemmas T) (hp : 2 ≤ p) (hμ : B.mult ≠ 0) (hμ2 : ‖B.mult‖ ≤ 2) (hK : 1 ≤ K)
    (hL : RatioLe B K) {C₀ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (h21 : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e)
    (h24 : ∑ i, (T.cost (bfin B) (insert c (bfin B)) (B.b i) +
      T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) ≤ Real.log ‖B.mult‖ + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)
    {Y Y' : Finset ℂ} (h : Step B Y Y') (hcost : ∑ i, T.cost Y Y' (B.b i) ≤ 1) (hε : 0 < ε) (hap : Apart B Y ε) (m : ℕ) :
    min 1 ε / C₀ ^ 2 * Real.exp (-(2 * Real.log 2 + 1 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)) * sp B m ≤ esp Y (pt B m) := by
  classical
  have h0 : Step B (bfin B) (insert c (bfin B)) := ⟨subset_rfl, Finset.subset_insert _ _, Finset.mem_insert_self _ _,
    fun e he => Finset.mem_insert_of_mem ((mem_bfin B).2 (iter_mem ((mem_bfin B).1 he) 1))⟩
  have hE := h.two hp
  have hE0 := h0.two hp
  have hC : 0 < C₀ := by linarith
  have hlog : Real.log ‖B.mult‖ ≤ Real.log 2 := Real.log_le_log (norm_pos_iff.2 hμ) hμ2
  set d : ZMod p → ℝ := fun i => Real.log (T.R Y (B.b i)) - Real.log (T.R (bfin B) (B.b i))
  set C' : ZMod p → ℝ := fun i => T.cost Y (preim c Y') (B.b i)
  set κ : ZMod p → ℝ := fun i => T.cost (bfin B) (insert c (bfin B)) (B.b i)
  have p1 : ∀ i, 0 ≤ C' i := fun i => CuspTheory.cost_nonneg hE (h.mem i) h.pre
  have p2 : ∀ i, 0 ≤ κ i := fun i => CuspTheory.cost_nonneg hE0 (h0.mem i) h0.le
  have p3 : ∀ i, 0 ≤ T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i) := fun i =>
    CuspTheory.cost_nonneg hE0 (h0.mem i) h0.pre
  have p4 : ∀ i, 0 ≤ T.cost Y Y' (B.b i) := fun i => CuspTheory.cost_nonneg hE (h.mem i) h.le
  have hstep : ∀ i, d i - C' i - κ (i + 1) ≤ d (i + 1) := fun i => by
    have a1 := h.log_R N hp hμ i
    have a2 := h0.log_R N hp hμ i
    have := p3 i
    have := p4 (i + 1)
    simp only [d, C', κ]; linarith
  obtain ⟨m₀, hm₀⟩ := hap
  have hchain : ∀ k : ℕ, d m₀ - ∑ j ∈ Finset.range k, C' (m₀ + j) - ∑ j ∈ Finset.range k, κ (m₀ + 1 + j) ≤ d (m₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (m₀ + k)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show (m₀ : ZMod p) + ((k + 1 : ℕ) : ZMod p) = m₀ + k + 1 by push_cast; ring,
        show (m₀ : ZMod p) + 1 + k = m₀ + k + 1 by ring]
      linarith
  obtain ⟨k, hk, hkm⟩ : ∃ k ≤ p, (m₀ : ZMod p) + k = m := by
    refine ⟨((m : ZMod p) - m₀).val, (ZMod.val_lt _).le, ?_⟩
    rw [ZMod.natCast_zmod_val]; ring
  have h1 := hchain k
  rw [hkm] at h1
  have h2 := window p1 (m₀ : ZMod p) hk
  have h3 := window p2 ((m₀ : ZMod p) + 1) hk
  have h4 : ∑ i, C' i ≤ Real.log 2 + 1 := by
    have := h.sum_pre N hp hμ
    simp only [C']; linarith
  have h5 : ∑ i, κ i ≤ Real.log 2 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂ := by
    rw [Finset.sum_add_distrib] at h24
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p3 i
    simp only [κ]; linarith
  -- the start
  have hs := sp_pos (B := B) hp m₀
  have hmem : ∀ m : ℕ, pt B m ∈ Y := fun m => h.mem _
  have h6 : min 1 ε * sp B m₀ ≤ esp Y (pt B m₀) := le_esp hE fun y hy hyb => by
    rw [norm_sub_rev]
    by_cases hyB : y ∈ pts B
    · exact (mul_le_of_le_one_left hs.le (min_le_left _ _)).trans (sp_le hyB hyb)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans (hm₀ y hy hyB)
  have hm1 : 0 < min 1 ε := lt_min one_pos hε
  have b1 := (h21 Y _ hE (hmem m₀)).1
  have b2 := (h21 (bfin B) _ hE0 (h0.mem (m₀ : ZMod p))).2
  have b3 := (h21 Y _ hE (hmem m)).2
  have b4 := (h21 (bfin B) _ hE0 (h0.mem (m : ZMod p))).1
  change T.R (bfin B) (pt B m₀) ≤ C₀ * esp (bfin B) (pt B m₀) at b2
  change esp (bfin B) (pt B m) ≤ T.R (bfin B) (pt B m) at b4
  rw [esp_bfin] at b2 b4
  have r1 : 0 < T.R Y (pt B m₀) := CuspTheory.R_pos hE (hmem m₀)
  have r2 : 0 < T.R (bfin B) (pt B m₀) := CuspTheory.R_pos hE0 (h0.mem (m₀ : ZMod p))
  have r3 : 0 < T.R Y (pt B m) := CuspTheory.R_pos hE (hmem m)
  have r4 : 0 < T.R (bfin B) (pt B m) := CuspTheory.R_pos hE0 (h0.mem (m : ZMod p))
  set A := 2 * Real.log 2 + 1 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂
  have h7 : Real.log (min 1 ε / C₀) ≤ d m₀ := by
    change _ ≤ Real.log (T.R Y (pt B m₀)) - Real.log (T.R (bfin B) (pt B m₀))
    rw [← Real.log_div r1.ne' r2.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hC r2]
    calc min 1 ε * T.R (bfin B) (pt B m₀) ≤ min 1 ε * (C₀ * sp B m₀) := by gcongr
      _ = C₀ * (min 1 ε * sp B m₀) := by ring
      _ ≤ C₀ * T.R Y (pt B m₀) := by gcongr; exact h6.trans b1
      _ = _ := by ring
  have h8 : Real.log (min 1 ε / C₀) + -A ≤ Real.log (T.R Y (pt B m) / T.R (bfin B) (pt B m)) := by
    rw [Real.log_div r3.ne' r4.ne']
    change _ ≤ d m
    simp only [A]; linarith
  have h9 := Real.exp_le_exp.2 h8
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity), le_div_iff₀ r4] at h9
  have hsm := sp_pos (B := B) hp m
  have h10 : min 1 ε / C₀ * Real.exp (-A) * sp B m ≤ C₀ * esp Y (pt B m) :=
    (mul_le_mul_of_nonneg_left b4 (by positivity)).trans (h9.trans b3)
  rw [show min 1 ε / C₀ ^ 2 * Real.exp (-A) * sp B m = min 1 ε / C₀ * Real.exp (-A) * sp B m / C₀ by
    field_simp, div_le_iff₀ hC]
  linarith

end one

section seq
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}

open Classical in
/-- What Steps 1 and 2 give: sets `Y ⊇ B` in which the points of `B` keep a definite share of their spacing, and for
which the iterates of `f` are close to rotations in the cusp charts, (A.6). -/
structure Second (T : CuspTheory) (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (Y : ℕ → Finset ℂ) (c₃ : ℝ) : Prop where
  pos : 0 < c₃
  sub : ∀ᶠ n in 𝒰, bfin (B n) ⊆ Y n ∧ (Y n).card ≤ 2 * p n
  sep : ∀ᶠ n in 𝒰, ∀ m, c₃ * sp (B n) m ≤ esp (Y n) (pt (B n) m)
  rot : ∀ h ε : ℝ, 0 < h → h < 1 → 0 < ε → ∀ᶠ n in 𝒰, ∀ m l, 1 ≤ l → l ≤ p n → ∃ (Φ : ℂ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧ MapsTo Φ (ball 0 h) (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) h, (f (c n))^[l] (T.χ (Y n) (pt (B n) m) t) = T.χ (Y n) (pt (B n) (m + l)) (Φ t)) ∧
      (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧
      (l = p n → ζ = (B n).mult / ‖(B n).mult‖)

theorem second_of_case {T : CuspTheory} (N : CuspLemmas T) (hp : ∀ n, 2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n) K)
    (h : SecondCase T 𝒰 B) : ∃ Y c₃, Second T 𝒰 B Y c₃ := by
  classical
  obtain ⟨ε, hε, Y, v, h1, h2⟩ := h
  obtain ⟨C₀, u, hC₀, -, -, h21⟩ := N.l21
  obtain ⟨C₂, h24⟩ := N.l24
  have hμ0 : ∀ᶠ n in 𝒰, (B n).mult ≠ 0 := hμ.eventually_ne one_ne_zero
  have hμn : Tendsto (fun n => ‖(B n).mult‖) 𝒰 (𝓝 1) := by simpa using hμ.norm
  have hstep : ∀ᶠ n in 𝒰, Step (B n) (Y n) (insert (v n) (Y n)) := h1.mono fun n ⟨g, _⟩ =>
    ⟨g.sub, Finset.subset_insert _ _, by rcases g.crit with h | h <;> simp [h], fun e he => by
      rcases g.inv e he with h | h <;> simp [h]⟩
  -- Step 1: the costs vanish
  have hcost : ∀ τ > 0, ∀ᶠ n in 𝒰, ∑ i, T.cost (Y n) (insert (v n) (Y n)) ((B n).b i) ≤ τ := fun τ hτ => by
    rcases h2 with h2 | ⟨h2, h3⟩
    · filter_upwards [h2, hstep] with n h4 h5
      rw [Finset.insert_eq_of_mem h4]
      refine (Finset.sum_eq_zero fun i _ => ?_).le.trans hτ.le
      rw [CuspTheory.cost, div_self (CuspTheory.R_pos (h5.two (hp n)) (h5.mem i)).ne', Real.log_one]
    · obtain ⟨a, ha0, ha1, h4⟩ := N.p32 τ hτ
      filter_upwards [h2, h3 a ha1, hstep] with n h5 h6 h7
      have h8 := h4 (Y n) (bfin (B n)) (v n) (h7.two (hp n)) h7.sub h5 fun e he t ht => by
        obtain ⟨m, -, rfl⟩ := exists_pt (B n) ((mem_bfin (B n)).1 he)
        exact h6 m t ht
      rw [bfin, Finset.sum_image fun i _ k _ hik => (B n).inj hik] at h8
      exact h8
  refine ⟨Y, min 1 ε / C₀ ^ 2 * Real.exp (-(2 * Real.log 2 + 1 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)), ?_, ?_, ?_, ?_⟩
  · have : 0 < min 1 ε := lt_min one_pos hε
    have : 0 < C₀ := by linarith
    positivity
  · exact h1.mono fun n h => ⟨h.1.sub, h.1.card⟩
  · filter_upwards [hμ0, hμn.eventually_le_const one_lt_two, hstep, hcost 1 one_pos, h1] with n g0 g2 g3 g4 g5 m
    exact separation N (hp n) g0 g2 hK (hL n) hC₀ (fun E e a b => ⟨(h21 E e a b).1, (h21 E e a b).2.1⟩)
      (h24 _ _ (B n) K (hp n) g0 hK (hL n)) g3 g4 hε g5.2 m
  · intro h e hh hh1 he
    obtain ⟨τ, hτ, h34⟩ := N.p34 h e hh hh1 he
    filter_upwards [hstep, hcost τ hτ, hμn.eventually (ball_mem_nhds _ hτ)] with n g1 g2 g3 m l hl hlp
    exact h34 _ _ (B n) (Y n) _ (hp n) (by rw [← Real.dist_eq]; exact g3) g1.sub g1.le g1.crit g1.inv g2 m l hl hlp

end seq

/-! ## 14. The second case, Steps 3 and 4: the limit domain and the return on it -/

/-- A holomorphic map between disks that is not close to the boundary at one point is not close to it nearby
(Schwarz-Pick). -/
lemma away {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : ∃ a' : ℝ, 0 < a' ∧ a' < 1 ∧ ∀ (σ : ℂ → ℂ) (x : ℂ) (r : ℝ), 0 < r →
    DifferentiableOn ℂ σ (ball x r) → MapsTo σ (ball x r) (ball 0 1) → ∀ x' ∈ ball x (r / 4), ‖σ x'‖ ≤ a →
    ∀ y ∈ ball x (r / 4), ‖σ y‖ ≤ a' := by
  have h00 : 0 < 1 - a := by linarith
  have h0 : 0 < (1 - a) ^ 2 := by positivity
  have hs : 0 < 1 - 16 / 25 * (1 - a) ^ 2 := by nlinarith
  refine ⟨√(1 - 16 / 25 * (1 - a) ^ 2), Real.sqrt_pos.2 hs, ?_, fun σ x r hr hd hm x' hx' hσ y hy => ?_⟩
  · rw [Real.sqrt_lt' one_pos]; linarith
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmem : ∀ w : ℂ, ‖w‖ < 1 → x + r * w ∈ ball x r := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  have hsc : ∀ z ∈ ball x (r / 4), ‖(z - x) / r‖ < 1 / 4 ∧ x + r * ((z - x) / r) = z := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    constructor
    · rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]; linarith
    · field_simp; ring
  obtain ⟨hu, hu'⟩ := hsc y hy
  obtain ⟨hv, hv'⟩ := hsc x' hx'
  set u := (y - x) / r
  set v := (x' - x) / r
  have h1 := Pick.φ_le (f := fun w => σ (x + r * w)) (hd.comp (by fun_prop) fun w hw => hmem w (by simpa using hw))
    (fun z hz => by simpa using hm (hmem z hz)) (u := u) (v := v) (by linarith) (by linarith)
  simp only [hu', hv'] at h1
  have h2 : ‖Pick.φ v u‖ ≤ 3 / 5 := by
    have h3 : 1 - ‖v‖ * ‖u‖ ≤ ‖1 - (starRingEnd ℂ) v * u‖ := by
      have := norm_sub_norm_le 1 ((starRingEnd ℂ) v * u)
      rwa [norm_one, norm_mul, RCLike.norm_conj] at this
    have h4 : ‖v‖ * ‖u‖ ≤ 1 / 16 := by nlinarith [norm_nonneg v, norm_nonneg u]
    have h5 := norm_sub_le u v
    rw [Pick.φ, norm_div, div_le_iff₀ (by linarith)]
    linarith
  have hσ1 : ‖σ x'‖ < 1 := by linarith
  have hσy : ‖σ y‖ < 1 := by simpa using hm (ball_subset_ball (by linarith) hy)
  have h6 := Pick.φ_sq hσ1 hσy
  have h7 := norm_pos_iff.2 (Pick.den_ne hσ1 hσy)
  have h8 : 1 - a ≤ ‖1 - (starRingEnd ℂ) (σ x') * σ y‖ := by
    have := norm_sub_norm_le 1 ((starRingEnd ℂ) (σ x') * σ y)
    rw [norm_one, norm_mul, RCLike.norm_conj] at this
    have : ‖σ x'‖ * ‖σ y‖ ≤ ‖σ x'‖ := mul_le_of_le_one_right (norm_nonneg _) hσy.le
    linarith
  have h9 := h1.trans h2
  have h10 : 16 / 25 ≤ (1 - ‖σ y‖ ^ 2) * (1 - ‖σ x'‖ ^ 2) / ‖1 - (starRingEnd ℂ) (σ x') * σ y‖ ^ 2 := by
    rw [← h6]; nlinarith [norm_nonneg (Pick.φ (σ x') (σ y))]
  rw [le_div_iff₀ (by positivity)] at h10
  have h11 : (1 - a) ^ 2 ≤ ‖1 - (starRingEnd ℂ) (σ x') * σ y‖ ^ 2 := by
    have : 0 ≤ 1 - a := by linarith
    gcongr
  refine Real.le_sqrt_of_sq_le ?_
  have h12 := Pick.pos hσy
  nlinarith [sq_nonneg ‖σ x'‖, mul_nonneg h12.le (sq_nonneg ‖σ x'‖)]

/-- A punctured disk is connected. -/
lemma punct_connected {r : ℝ} (hr : 0 < r) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h1 : ball (0 : ℂ) r \ {0} = Complex.exp '' {z | z.re < Real.log r} := by
    ext z
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.2 h2) h1, Complex.exp_log h2⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]; exact hw, Complex.exp_ne_zero _⟩
  rw [h1]
  exact ((convex_halfSpace_re_lt _).isPreconnected).image _ Complex.continuous_exp.continuousOn

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

/-- The data of the second case. -/
structure Setting (T : CuspTheory) (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ)
    (c₃ : ℝ) : Prop where
  N : CuspLemmas T
  hp : ∀ n, 2 ≤ p n
  hμ : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)
  hj : ∀ n, ell (B n) (j n) ≠ 0
  hcl : ∀ n, Closest (B n) (j n)
  tr : ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 1 ≤ C ∧ ∀ᶠ n in 𝒰, Transport (B n) ρ₀ C
  hG : IdAt 𝒰 (fun n => GG (B n) (j n)) 0
  sec : Second T 𝒰 B Y c₃

/-- The normalized cusp chart at `b_0`. -/
noncomputable def Qc (T : CuspTheory) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  PsiI (B n) (j n) 0 (T.χ (Y n) (pt (B n) 0) t)

/-- `Y_∞`, the limit of the sets `Ψ⁻¹(Y)` along the ultrafilter. -/
def Yinf (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ) : Set ℂ :=
  {x | ∀ r > 0, ∀ᶠ n in 𝒰, ∃ y ∈ Y n, ‖PsiI (B n) (j n) 0 y - x‖ < r}

lemma notMem_Yinf {x : ℂ} : x ∉ Yinf 𝒰 B j Y ↔ ∃ r > 0, ∀ᶠ n in 𝒰, ∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖ := by
  rw [Yinf, mem_ofPred_eq]
  push Not
  rfl

lemma isClosed_Yinf : IsClosed (Yinf 𝒰 B j Y) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr, h⟩ := notMem_Yinf.1 hx
  refine ⟨r / 2, by positivity, fun x' hx' => notMem_Yinf.2 ⟨r / 2, by positivity, h.mono fun n hn y hy => ?_⟩⟩
  have h1 := hn y hy
  have h2 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 y) x' x
  rw [mem_ball_iff_norm] at hx'
  linarith

lemma compact_free {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ (Yinf 𝒰 B j Y)ᶜ) : ∃ r > 0, ∀ᶠ n in 𝒰, ∀ x ∈ K,
    ∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have h1 := fun x (hx : x ∈ K) => notMem_Yinf.1 (h hx)
  choose! r hr hF using h1
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x / 2)) fun x hx => ball_mem_nhds _ (half_pos (hr x hx))
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (htK hx)
    exact ⟨y, hy⟩
  refine ⟨t.inf' htn fun x => r x / 2, (Finset.lt_inf'_iff _).2 fun x hx => half_pos (hr x (ht x hx)), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hF x (ht x hx)] with n hn x hx y hy
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htK hx)
  have h1 := hn z hz y hy
  have h2 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 y) x z
  rw [mem_ball_iff_norm] at hxz
  have h3 := Finset.inf'_le (fun x => r x / 2) hz
  linarith

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

lemma ev : ∀ᶠ n in 𝒰, (∀ m, pt (B n) m ∈ Y n) ∧ 2 ≤ (Y n).card ∧ (B n).mult ≠ 0 := by
  filter_upwards [S.sec.sub, S.hμ.eventually_ne one_ne_zero] with n h1 h2
  exact ⟨fun m => h1.1 ((mem_bfin _).2 (pt_mem _ _)), (S.hp n).trans ((card_bfin (B n)).symm.le.trans
    (Finset.card_le_card h1.1)), h2⟩

lemma ell_pos (n : ℕ) : 0 < ‖ell (B n) (j n)‖ := norm_pos_iff.2 (S.hj n)

lemma ptj_ne (n : ℕ) : pt (B n) (j n) ≠ pt (B n) 0 := fun h => S.hj n (sub_eq_zero.2 h)

lemma ell_le_sp (n m : ℕ) : ‖ell (B n) (j n)‖ ≤ sp (B n) m := by
  obtain ⟨w, hw, hwm⟩ := exists_other (B := B n) (S.hp n) m
  refine (le_infDist (show (pts (B n) \ {pt (B n) m}).Nonempty from ⟨w, hw, hwm⟩)).2 fun z hz => ?_
  rw [dist_comm, dist_eq_norm]; exact (S.hcl n).sep hz.1 (pt_mem _ _) hz.2

omit S in
lemma norm_PsiI0 (n : ℕ) (z : ℂ) : ‖PsiI (B n) (j n) 0 z‖ = ‖z - pt (B n) 0‖ / ‖ell (B n) (j n)‖ := by
  rw [norm_PsiI, lm_zero]

/-- `0` is isolated in the sets `Ψ⁻¹(Y)`, uniformly. -/
lemma isolated : ∀ᶠ n in 𝒰, ∀ y ∈ Y n, y ≠ pt (B n) 0 → c₃ ≤ ‖PsiI (B n) (j n) 0 y‖ := by
  filter_upwards [S.sec.sep] with n h y hy hne
  rw [norm_PsiI0, le_div_iff₀ (S.ell_pos n), norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (S.ell_le_sp n 0) S.sec.pos.le).trans ((h 0).trans (esp_le hy hne))

lemma zero_mem : (0 : ℂ) ∈ Yinf 𝒰 B j Y := fun r hr => S.ev.mono fun n h =>
  ⟨_, h.1 0, by rw [PsiI_pt]; simpa using hr⟩

lemma le_of_mem {x : ℂ} (hx : x ∈ Yinf 𝒰 B j Y) (h0 : x ≠ 0) : c₃ ≤ ‖x‖ := by
  by_contra hcon
  push Not at hcon
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 h0
  obtain ⟨n, ⟨y, hy, hyx⟩, h2⟩ := ((hx (min ‖x‖ (c₃ - ‖x‖)) (lt_min h1 (by linarith))).and S.isolated).exists
  by_cases h3 : y = pt (B n) 0
  · rw [h3, PsiI_pt, zero_sub, norm_neg] at hyx
    exact absurd (min_le_left _ _) (not_le.2 hyx)
  · have h4 := h2 y hy h3
    have h5 := norm_sub_norm_le (PsiI (B n) (j n) 0 y) x
    have := min_le_right ‖x‖ (c₃ - ‖x‖)
    linarith

lemma Qc_zero : ∀ᶠ n in 𝒰, Qc T B j Y n 0 = 0 := S.ev.mono fun n h => by
  rw [Qc, T.zero _ _ h.2.1 (h.1 0), PsiI_pt]

lemma Qc_diff : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (Qc T B j Y n) (ball 0 1) := S.ev.mono fun n h =>
  (differentiable_PsiI (B n) 0).comp_differentiableOn (T.diff _ _ h.2.1 (h.1 0))

/-- Lemma 2.3 for the normalized charts: they are uniformly bounded on smaller disks and keep away from the other
points of `Ψ⁻¹(Y)`. -/
lemma bdd {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : ∃ C k : ℝ, 1 ≤ C ∧ 0 < k ∧ ∀ᶠ n in 𝒰, ∀ t : ℂ, ‖t‖ ≤ a →
    ‖Qc T B j Y n t‖ ≤ C ∧ ∀ y ∈ Y n, y ≠ pt (B n) 0 → k ≤ ‖Qc T B j Y n t - PsiI (B n) (j n) 0 y‖ := by
  obtain ⟨C, k, hC, hk, h⟩ := S.N.l23 a ha ha1
  have hc₃ := S.sec.pos
  refine ⟨C, k * c₃, hC, by positivity, ?_⟩
  filter_upwards [S.ev, S.isolated] with n h1 h2 t ht
  obtain ⟨h3, h4⟩ := h (Y n) (pt (B n) 0) h1.2.1 (h1.1 0) t ht
  have hl := S.ell_pos n
  constructor
  · rw [Qc, norm_PsiI0, div_le_iff₀ hl]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact (esp_le (h1.1 (j n)) (S.ptj_ne n)).trans (by rw [norm_sub_rev, ell])
  · intro y hy hne
    have h5 := h4 y hy hne
    have h6 := h2 y hy hne
    rw [norm_PsiI0, norm_sub_rev] at h6
    rw [Qc, PsiI_sub, lm_zero, norm_div, le_div_iff₀ hl]
    calc k * c₃ * ‖ell (B n) (j n)‖ = k * (c₃ * ‖ell (B n) (j n)‖) := by ring
      _ ≤ k * ‖pt (B n) 0 - y‖ := by gcongr; exact (le_div_iff₀ hl).1 h6
      _ ≤ _ := h5

/-- Inverse branches of the normalized chart on disks that avoid `Ψ⁻¹(Y)`. -/
lemma lift : ∀ᶠ n in 𝒰, ∀ (x : ℂ) (r : ℝ), (∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖) → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
    Qc T B j Y n t ∈ ball x r → ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball x r) ∧ MapsTo σ (ball x r) (ball 0 1) ∧
      σ (Qc T B j Y n t) = t ∧ ∀ y ∈ ball x r, Qc T B j Y n (σ y) = y := by
  filter_upwards [S.ev] with n h1 x r hr t ht ht0 htx
  have hl := S.ell_pos n
  have hP : ∀ z, PsiI (B n) (j n) 0 (Psi (B n) (j n) 0 z) = z := PsiI_Psi (B n) h1.2.2 (S.hj n) 0
  have hP' : ∀ z, Psi (B n) (j n) 0 (PsiI (B n) (j n) 0 z) = z := Psi_PsiI (B n) h1.2.2 (S.hj n) 0
  have key : ∀ z, z ∈ ball x r → Psi (B n) (j n) 0 z ∈ ball (Psi (B n) (j n) 0 x) (r * ‖ell (B n) (j n)‖) := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    rw [show Psi (B n) (j n) 0 z - Psi (B n) (j n) 0 x = ell (B n) (j n) * (z - x) by simp only [Psi, lm_zero]; ring,
      norm_mul, mul_comm]
    gcongr
  obtain ⟨σ, h2, h3, h4, h5⟩ := T.lift (Y n) (pt (B n) 0) h1.2.1 (h1.1 0) (Psi (B n) (j n) 0 x) (r * ‖ell (B n) (j n)‖)
    (by
      rw [Set.disjoint_left]
      intro y hy hyY
      have h6 := hr y hyY
      rw [mem_ball_iff_norm] at hy
      have h7 : y - Psi (B n) (j n) 0 x = ell (B n) (j n) * (PsiI (B n) (j n) 0 y - x) := by
        conv_lhs => rw [← hP' y]
        simp only [Psi, lm_zero]; ring
      rw [h7, norm_mul, mul_comm] at hy
      exact absurd (lt_of_mul_lt_mul_right hy hl.le) (not_lt.2 h6)) t ht ht0 (by
      have := key _ htx
      rwa [Qc, hP'] at this)
  refine ⟨fun z => σ (Psi (B n) (j n) 0 z), h2.comp (differentiable_Psi (B n) 0).differentiableOn key,
    fun z hz => h3 (key z hz), ?_, fun y hy => ?_⟩
  · simp only [Qc, hP']; exact h4
  · rw [Qc, h5 _ (key y hy), hP]

/-- A disk about `0` of fixed size is covered by the charts on a smaller disk. -/
lemma small : ∃ ρ a : ℝ, 0 < ρ ∧ 0 < a ∧ a < 1 ∧ ∀ᶠ n in 𝒰, ∀ x ∈ ball (0 : ℂ) ρ, ∃ t : ℂ, ‖t‖ ≤ a ∧ Qc T B j Y n t = x := by
  obtain ⟨C₀, u, hC₀, hu, hu1, h21⟩ := S.N.l21
  have hc₃ := S.sec.pos
  refine ⟨c₃ * u / 80, u / 20, by positivity, by positivity, by linarith, ?_⟩
  filter_upwards [S.ev, S.sec.sep, S.Qc_zero, S.Qc_diff] with n h1 h2 h0 hd
  have hl := S.ell_pos n
  obtain ⟨h3, -, h4, -⟩ := h21 (Y n) (pt (B n) 0) h1.2.1 (h1.1 0)
  have hsub : ball (0 : ℂ) u ⊆ ball 0 1 := ball_subset_ball hu1.le
  have hinj : InjOn (Qc T B j Y n) (ball 0 u) := fun x hx y hy hxy => h4 hx hy (by
    have := congrArg (Psi (B n) (j n) 0) hxy
    simpa only [Qc, Psi_PsiI (B n) h1.2.2 (S.hj n)] using this)
  have hD : ‖deriv (Qc T B j Y n) 0‖ = T.R (Y n) (pt (B n) 0) / ‖ell (B n) (j n)‖ := by
    have h5 : HasDerivAt (T.χ (Y n) (pt (B n) 0)) (deriv (T.χ (Y n) (pt (B n) 0)) 0) 0 :=
      ((T.diff _ _ h1.2.1 (h1.1 0)).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h6 : HasDerivAt (Qc T B j Y n) (deriv (T.χ (Y n) (pt (B n) 0)) 0 / lm (B n) (j n) 0) 0 :=
      (h5.sub_const _).div_const _
    rw [h6.deriv, norm_div, lm_zero, CuspTheory.R]
  have hD3 : c₃ ≤ ‖deriv (Qc T B j Y n) 0‖ := by
    rw [hD, le_div_iff₀ hl]
    exact (mul_le_mul_of_nonneg_left (S.ell_le_sp n 0) hc₃.le).trans ((h2 0).trans h3)
  have h5 : ball (Qc T B j Y n 0) (c₃ * u / 40 / 2) ⊆ Qc T B j Y n '' closedBall 0 (u / 20) := by
    refine DiffContOnCl.ball_subset_image_closedBall ?_ (by positivity) (fun z hz => ?_) ?_
    · refine (hd.mono ?_).diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact closedBall_subset_ball (by linarith)
    · rw [mem_sphere_zero_iff_norm] at hz
      have h6 := near_affine hu (hd.mono hsub) hinj h0 (x := z) (by linarith)
      rw [h0, sub_zero]
      have h7 := norm_sub_norm_le (deriv (Qc T B j Y n) 0 * z) (deriv (Qc T B j Y n) 0 * z - Qc T B j Y n z)
      rw [sub_sub_cancel, norm_sub_rev, norm_mul, hz] at h7
      have h8 : 10 * ‖deriv (Qc T B j Y n) 0‖ * ‖z‖ ^ 2 / u = ‖deriv (Qc T B j Y n) 0‖ * (u / 40) := by
        rw [hz]; field_simp; ring
      rw [h8] at h6
      nlinarith
    · have h6 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Qc T B j Y n z ≠ Qc T B j Y n 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hu)] with z hz hzu h7
        exact hz (hinj hzu (mem_ball_self hu) h7)
      exact h6.frequently.filter_mono nhdsWithin_le_nhds
  intro x hx
  obtain ⟨t, ht, htx⟩ := h5 (by rw [h0]; rwa [show c₃ * u / 40 / 2 = c₃ * u / 80 by ring])
  exact ⟨t, by simpa using ht, htx⟩

end Setting

/-- `x` has a neighborhood that is covered by the normalized charts on one smaller disk. -/
def LiftAt (T : CuspTheory) (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ) (x : ℂ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ r > 0, ∀ᶠ n in 𝒰, ∀ y ∈ ball x r, ∃ t : ℂ, ‖t‖ ≤ a ∧ Qc T B j Y n t = y

lemma LiftAt.isOpen : IsOpen {x | LiftAt T 𝒰 B j Y x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨a, h1, h2, r, hr, h⟩
  exact ⟨r / 2, by positivity, fun y hy => ⟨a, h1, h2, r / 2, by positivity, h.mono fun n hn w hw => hn w (by
    rw [mem_ball] at *; linarith [dist_triangle w y x])⟩⟩

lemma LiftAt.compact {K : Set ℂ} (hK : IsCompact K) (h : ∀ x ∈ K, LiftAt T 𝒰 B j Y x) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ᶠ n in 𝒰, ∀ y ∈ K, ∃ t : ℂ, ‖t‖ ≤ a ∧ Qc T B j Y n t = y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  choose! a h1 h2 r hr hF using h
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds _ (hr x hx)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (htK hx)
    exact ⟨y, hy⟩
  refine ⟨t.sup' htn a, ?_, (Finset.sup'_lt_iff _).2 fun x hx => h2 x (ht x hx), ?_⟩
  · obtain ⟨x, hx⟩ := htn
    exact (h1 x (ht x hx)).trans_le (Finset.le_sup' a hx)
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hF x (ht x hx)] with n hn y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (htK hy)
  obtain ⟨s, hs, hsy⟩ := hn z hz y hyz
  exact ⟨s, hs.trans (Finset.le_sup' a hz), hsy⟩

/-- `Ω`, the component of `ℂ \ Y_∞` that contains a punctured neighborhood of `0`. -/
noncomputable def Om (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ) (c₃ : ℝ) : Set ℂ :=
  connectedComponentIn (Yinf 𝒰 B j Y)ᶜ ((c₃ / 2 : ℝ) : ℂ)

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

omit S in
lemma isOpen_Om : IsOpen (Om 𝒰 B j Y c₃) := isClosed_Yinf.isOpen_compl.connectedComponentIn

omit S in
lemma Om_sub : Om 𝒰 B j Y c₃ ⊆ (Yinf 𝒰 B j Y)ᶜ := connectedComponentIn_subset _ _

lemma punct_sub : ball (0 : ℂ) c₃ \ {0} ⊆ Om 𝒰 B j Y c₃ := by
  have hc₃ := S.sec.pos
  refine IsPreconnected.subset_connectedComponentIn ?_ ?_ fun x hx hxY => ?_
  · exact punct_connected hc₃
  · refine ⟨?_, by simp [hc₃.ne']⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · exact absurd (S.le_of_mem hxY hx.2) (not_le.2 (mem_ball_zero_iff.1 hx.1))

/-- Every point of `Ω` is covered by the charts, uniformly on compact sets. -/
theorem Om_lift : ∀ x ∈ Om 𝒰 B j Y c₃, LiftAt T 𝒰 B j Y x := by
  have hc₃ := S.sec.pos
  obtain ⟨ρ, a, hρ, ha, ha1, hsm⟩ := S.small
  have hpre : IsPreconnected (Om 𝒰 B j Y c₃) := isPreconnected_connectedComponentIn
  refine hpre.subset_of_closure_inter_subset (LiftAt.isOpen (T := T)) ?_ ?_
  · set s := min ρ c₃ / 2
    have hs : 0 < s := by positivity
    have hs1 : s < ρ := by have := min_le_left ρ c₃; simp only [s]; linarith
    have hs2 : s < c₃ := by have := min_le_right ρ c₃; simp only [s]; linarith
    have hns : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg hs.le]
    refine ⟨(s : ℂ), S.punct_sub ⟨by rw [mem_ball_zero_iff, hns]; exact hs2, by simp [hs.ne']⟩, a, ha, ha1, ρ - s,
      by linarith, hsm.mono fun n hn y hy => hn y ?_⟩
    rw [mem_ball_iff_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_add_le (y - s) (s : ℂ)
    rw [sub_add_cancel, hns] at this; linarith
  · rintro x ⟨hxc, hxΩ⟩
    obtain ⟨r, hr, hfree⟩ := notMem_Yinf.1 (Om_sub hxΩ)
    obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.1 hxc (r / 4) (by positivity)
    obtain ⟨b, hb, hb1, s, hs, h1⟩ := hx'
    obtain ⟨a', ha', ha'1, h2⟩ := away hb.le hb1
    refine ⟨a', ha', ha'1, r / 4, by positivity, ?_⟩
    have hx'r : x' ∈ ball x (r / 4) := by rw [mem_ball, dist_comm]; exact hxx'
    filter_upwards [h1, hfree, S.lift, S.Qc_zero, S.ev] with n g1 g2 g3 g4 g5 y hy
    obtain ⟨t, ht, htx⟩ := g1 x' (mem_ball_self hs)
    have hsub : ball x (r / 4) ⊆ ball x r := ball_subset_ball (by linarith)
    have ht0 : t ≠ 0 := fun h => by
      have h3 := g2 _ (g5.1 0)
      rw [h, g4] at htx
      rw [PsiI_pt, htx, ← dist_eq_norm] at h3
      have := mem_ball.1 hx'r
      linarith
    obtain ⟨σ, h3, h4, h5, h6⟩ := g3 x r g2 t (by rw [mem_ball_zero_iff]; linarith) ht0 (by rw [htx]; exact hsub hx'r)
    rw [htx] at h5
    exact ⟨σ y, h2 σ x r hr h3 h4 x' hx'r (by rw [h5]; exact ht) y hy, h6 y (hsub hy)⟩

/-- **Step 4: the return on `Ω`.** -/
theorem Om_idAt : ∀ x ∈ Om 𝒰 B j Y c₃, IdAt 𝒰 (fun n => GG (B n) (j n)) x := by
  intro x hx
  obtain ⟨a, ha, ha1, r, hr, h1⟩ := S.Om_lift x hx
  set a₁ := (1 + a) / 2
  set a₂ := (1 + a₁) / 2
  have h01 : a < a₁ := by simp only [a₁]; linarith
  have h11 : a₁ < 1 := by simp only [a₁]; linarith
  have h12 : a₁ < a₂ := by simp only [a₂]; linarith
  have h21 : a₂ < 1 := by simp only [a₂]; linarith
  obtain ⟨C, k, hC, -, hb⟩ := S.bdd (show 0 < a₂ by linarith) h21
  refine ⟨r, hr, fun ε hε => ?_⟩
  set M := C / (a₂ - a₁)
  have hM : 0 < M := div_pos (by linarith) (by linarith)
  set ε' := min (ε / (2 * M)) ((a₁ - a) / 4)
  have hε' : 0 < ε' := lt_min (by positivity) (by linarith)
  have hζ : Tendsto (fun n => (B n).mult / ‖(B n).mult‖) 𝒰 (𝓝 1) := by
    have h3 : Tendsto (fun n => ((‖(B n).mult‖ : ℝ) : ℂ)) 𝒰 (𝓝 1) := by
      have := (continuous_ofReal.tendsto _).comp S.hμ.norm
      rw [norm_one, ofReal_one] at this
      exact this
    have := S.hμ.div h3 one_ne_zero
    rw [div_one] at this
    exact this
  filter_upwards [h1, hb, S.sec.rot a₁ ε' (by linarith) h11 hε', S.ev, S.Qc_diff,
    hζ.eventually (ball_mem_nhds _ hε')] with n g1 g2 g3 g4 g5 g6 w hw
  obtain ⟨t, ht, rfl⟩ := g1 w hw
  obtain ⟨Φ, ζ, -, -, -, -, e1, e2, e3⟩ := g3 0 (p n) (by have := S.hp n; omega) le_rfl
  have hta : t ∈ ball (0 : ℂ) a₁ := by rw [mem_ball_zero_iff]; linarith
  have h2 : GG (B n) (j n) (Qc T B j Y n t) = Qc T B j Y n (Φ t) := by
    rw [GG, Qc, Psi_PsiI (B n) g4.2.2 (S.hj n), e1 t hta, zero_add, pt_p, Qc]
  have h3 : ‖Φ t - t‖ ≤ 2 * ε' := by
    have h4 := (le_add_of_nonneg_right (norm_nonneg _)).trans (e2 t hta)
    rw [e3 rfl] at h4
    have g6 : dist ((B n).mult / ‖(B n).mult‖) 1 < ε' := g6
    rw [dist_eq_norm] at g6
    have h5 : Φ t - t = (Φ t - (B n).mult / ‖(B n).mult‖ * t) + ((B n).mult / ‖(B n).mult‖ - 1) * t := by ring
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have : ‖(B n).mult / ‖(B n).mult‖ - 1‖ * ‖t‖ ≤ ε' * 1 := by gcongr; linarith
    linarith
  have h4 : ‖Φ t‖ < a₁ := by
    have := norm_add_le (Φ t - t) t
    rw [sub_add_cancel] at this
    have := min_le_right (ε / (2 * M)) ((a₁ - a) / 4)
    simp only [ε'] at h3
    linarith
  -- the charts are Lipschitz on the disk of radius `a₁`
  have h5 : ∀ s ∈ ball (0 : ℂ) a₁, ‖deriv (Qc T B j Y n) s‖ ≤ M := fun s hs => by
    have hs := mem_ball_zero_iff.1 hs
    have hsub : closedBall s (a₂ - a₁) ⊆ closedBall 0 a₂ := closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ fun z hz =>
      (g2 z (by simpa using hsub (sphere_subset_closedBall hz))).1
    refine (g5.mono ?_).diffContOnCl
    rw [closure_ball _ (by linarith)]
    exact hsub.trans (closedBall_subset_ball h21)
  have h6 := (convex_ball (0 : ℂ) a₁).norm_image_sub_le_of_norm_deriv_le (f := Qc T B j Y n) (C := M)
    (fun s hs => g5.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball h11.le hs))) h5 hta (mem_ball_zero_iff.2 h4)
  rw [h2]
  refine h6.trans ?_
  calc M * ‖Φ t - t‖ ≤ M * (2 * (ε / (2 * M))) := by gcongr; exact h3.trans (by gcongr; exact min_le_left _ _)
    _ = ε := by field_simp

end Setting

end seq

end GeneralMultibrot.UnboundedA2
