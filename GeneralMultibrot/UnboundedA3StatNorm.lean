/-
Private GeneralMultibrot research development.
Degree-neutral stationary overlap and normalized Levin extraction,
adapted from Kurik MLC/PropositionA3.lean §§polar,stat,nrm,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Stationarity means actual invariant d-degree cyclic data with
canonical residue coefficients, proved by the preceding bridge.
-/
module
public import GeneralMultibrot.UnboundedA3LevinBridge
public import GeneralMultibrot.UnboundedNearNeutralExtraction
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearNeutralExtraction (pfr diff_term exists_plim tlu_tendsto zero_of_integral bdd_or_atTop PLim)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
section A3Affine
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
/-- Levin's differential in an affine coordinate -/
lemma Q_pfr (β : ℂ) {lam : ℂ} (hl : lam ≠ 0) (ω x : ℂ) : ω * (B.Q (β + lam * x) * lam ^ 2) =
    pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) x := by
  rw [Cycle.Q, pfr, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : β + lam * x - B.b i = lam * (x - (B.b i - β) / lam) := by field_simp; ring
  rw [h1]
  set y := x - (B.b i - β) / lam
  by_cases hy : y = 0
  · rw [hy]; simp
  · field_simp


end A3Affine
section polar
open MeasureTheory

/-- integration in polar coordinates over an annulus (or a punctured disk) -/
lemma integral_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {x : ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hf : ContinuousOn f {z | a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b}) :
    ∫ z in {z | a < ‖z - x‖ ∧ ‖z - x‖ < b}, f z = ∫ s in Ioo a b, (2 * π * s) • Real.circleAverage f x s := by
  set D : Set ℂ := {z | a < ‖z - x‖ ∧ ‖z - x‖ < b}
  have hcn : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  have hD : MeasurableSet D := ((isOpen_lt continuous_const hcn).inter (isOpen_lt hcn continuous_const)).measurableSet
  have e1 : ∫ z in D, f z = ∫ w, D.indicator f (x + w) := by
    rw [← integral_indicator hD, ← integral_add_left_eq_self (D.indicator f) x]
  have e2 := Complex.integral_comp_polarCoord_symm fun w => D.indicator f (x + w)
  have hsymm : ∀ p : ℝ × ℝ, x + Complex.polarCoord.symm p = circleMap x p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
  rw [e1, ← e2]
  have hT : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have e3 : ∫ p in polarCoord.target, p.1 • D.indicator f (x + Complex.polarCoord.symm p) =
      ∫ p in Ioo a b ×ˢ Ioo (-π) π, p.1 • f (circleMap x p.1 p.2) := by
    have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp => ⟨ha.trans_lt hp.1.1, hp.2⟩
    have e4 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun p : ℝ × ℝ => p.1 • D.indicator f (x + Complex.polarCoord.symm p))
      (polarCoord.open_target.measurableSet) hsub (by
        rintro p ⟨hp, hp'⟩
        have hp0 : 0 < p.1 := hp.1
        have : circleMap x p.1 p.2 ∉ D := fun h => hp' ⟨by
          have h : a < ‖_ - x‖ ∧ ‖_ - x‖ < b := h
          rwa [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp0] at h, hp.2⟩
        show p.1 • D.indicator f (x + Complex.polarCoord.symm p) = 0
        rw [hsymm, indicator_of_notMem this, smul_zero])
    rw [e4]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have hp0 : 0 < p.1 := ha.trans_lt hp.1.1
    have : circleMap x p.1 p.2 ∈ D := by
      show a < ‖_ - x‖ ∧ ‖_ - x‖ < b
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp0]; exact hp.1
    show p.1 • D.indicator f (x + Complex.polarCoord.symm p) = _
    rw [hsymm, indicator_of_mem this]
  rw [e3]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 • f (circleMap x p.1 p.2)) (Icc a b ×ˢ Icc (-π) π) := by
    refine continuousOn_fst.smul (hf.comp ?_ ?_)
    · have : Continuous fun p : ℝ × ℝ => circleMap x p.1 p.2 := by unfold circleMap; fun_prop
      exact this.continuousOn
    · rintro p ⟨hp, -⟩
      show a ≤ ‖_ - x‖ ∧ ‖_ - x‖ ≤ b
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg (ha.trans hp.1)]; exact hp
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (circleMap x p.1 p.2)) (Ioo a b ×ˢ Ioo (-π) π) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only []
  rw [integral_smul, Real.circleAverage_eq_integral_add (-π)]
  have : ∫ θ in (0 : ℝ)..2 * π, f (circleMap x s (θ + -π)) = ∫ θ in Ioo (-π) π, f (circleMap x s θ) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap x s θ)) (-π),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    congr 2; ring_nf
  rw [this, smul_smul]
  congr 1
  field_simp

/-- **Mean value property over disks.** -/
lemma area_mean {g : ℂ → ℂ} {x : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hg : DifferentiableOn ℂ g (ball x R)) :
    ∫ z in ball x r, g z = ((π * r ^ 2 : ℝ) : ℂ) * g x := by
  have hsub : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have e : ball x r =ᵐ[volume] {z | 0 < ‖z - x‖ ∧ ‖z - x‖ < r} := by
    have h1 : {z | 0 < ‖z - x‖ ∧ ‖z - x‖ < r} = ball x r \ {x} := by
      ext z; simp [dist_eq_norm, sub_eq_zero, and_comm]
    rw [h1]
    exact (sdiff_null_ae_eq_self (measure_singleton x)).symm
  rw [setIntegral_congr_set e, integral_annulus le_rfl]
  · have h2 : ∫ s in Ioo 0 r, (2 * π * s) • Real.circleAverage g x s = ∫ s in Ioo 0 r, ((2 * π * s : ℝ) : ℂ) * g x := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      show (2 * π * s) • Real.circleAverage g x s = _
      rw [DiffContOnCl.circleAverage, Complex.real_smul]
      rw [abs_of_pos hs.1]
      exact (hg.mono ((closedBall_subset_closedBall hs.2.le).trans hsub)).diffContOnCl_ball subset_rfl
    rw [h2, integral_mul_const, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul, integral_id]
    congr 2; ring
  · refine hg.continuousOn.mono fun z hz => hsub ?_
    rw [mem_closedBall, dist_eq_norm]; exact hz.2

lemma volume_real_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = π * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball]
  simp [hr]; ring

/-- **Harnack's inequality for a holomorphic function with values near `[0, ∞)`**, in the mean. -/
lemma harnack {g : ℂ → ℂ} {x : ℂ} {s t : ℝ} (hs : 0 < s) (hg : DifferentiableOn ℂ g (ball x (3 * s)))
    (hg1 : ∀ z ∈ ball x (2 * s), ‖g z‖ ≤ 1 / 4) {G : ℂ → ℝ} (hG : IntegrableOn G (ball x (2 * s)))
    (ht : 0 ≤ t) (hGt : ∫ z in ball x (2 * s), G z ≤ t)
    (hgG : ∀ z ∈ ball x (2 * s), ‖g z‖ - (g z).re - ‖g z‖ ^ 2 ≤ G z) :
    ∀ y ∈ ball x s, ‖g y‖ ≤ 6 * ‖g x‖ + t / s ^ 2 := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hsub : closedBall x (2 * s) ⊆ ball x (3 * s) := closedBall_subset_ball (by linarith)
  have hgi : IntegrableOn g (ball x (2 * s)) :=
    ((hg.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hre : IntegrableOn (fun z => (g z).re) (ball x (2 * s)) := hgi.re
  have h1 := area_mean (by linarith : 0 < 2 * s) (by linarith) hg
  have h2 : ∫ z in ball x (2 * s), (g z).re = π * (2 * s) ^ 2 * (g x).re := by
    have := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul] at this
    rw [← this]
    exact integral_re hgi
  have h3 : ∫ z in ball x (2 * s), ‖g z‖ ≤ 4 / 3 * (π * (2 * s) ^ 2 * ‖g x‖ + t) := by
    have h4 : ∫ z in ball x (2 * s), 3 / 4 * ‖g z‖ ≤ ∫ z in ball x (2 * s), ((g z).re + G z) := by
      refine setIntegral_mono_on (hgi.norm.const_mul _) (hre.add hG) measurableSet_ball fun z hz => ?_
      have h5 := hgG z hz; have h6 := hg1 z hz
      have : ‖g z‖ ^ 2 ≤ 1 / 4 * ‖g z‖ := by nlinarith [norm_nonneg (g z)]
      linarith
    rw [integral_const_mul, integral_add hre hG, h2] at h4
    have h5 : π * (2 * s) ^ 2 * (g x).re ≤ π * (2 * s) ^ 2 * ‖g x‖ := by
      gcongr; exact re_le_norm _
    linarith
  have hsub2 : ball y s ⊆ ball x (2 * s) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x; linarith
  have h6 : π * s ^ 2 * ‖g y‖ ≤ ∫ z in ball x (2 * s), ‖g z‖ := by
    have h7 := area_mean (g := g) (x := y) (r := s) (R := 2 * s) hs (by linarith) (hg.mono fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have := norm_sub_le_norm_sub_add_norm_sub z y x; linarith)
    calc π * s ^ 2 * ‖g y‖ = ‖∫ z in ball y s, g z‖ := by
          rw [h7, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ z in ball y s, ‖g z‖ := norm_integral_le_integral_norm _
      _ ≤ _ := setIntegral_mono_set hgi.norm (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub2)
  have hG0 : 0 ≤ t + π * (2 * s) ^ 2 * ‖g x‖ := by
    have : 0 ≤ ∫ z in ball x (2 * s), ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
    linarith
  have hpi := Real.pi_gt_three
  have h8 : π * s ^ 2 * ‖g y‖ ≤ π * s ^ 2 * (6 * ‖g x‖ + t / s ^ 2) := by
    have e : π * s ^ 2 * (6 * ‖g x‖ + t / s ^ 2) = 6 * (π * s ^ 2 * ‖g x‖) + π * t := by field_simp
    rw [e]
    have h9 : 0 ≤ π * s ^ 2 * ‖g x‖ := by positivity
    have h10 : π * (2 * s) ^ 2 * ‖g x‖ = 4 * (π * s ^ 2 * ‖g x‖) := by ring
    rw [h10] at h3 hG0
    set m := π * s ^ 2 * ‖g x‖
    nlinarith
  exact le_of_mul_le_mul_left h8 (by positivity)

end polar

section ClosestSpacing
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ}
lemma Closest.le_sp (hcl : Closest B j) (hp : 2 ≤ p) (m : ℕ) : ‖ell B j‖ ≤ sp B m := by
  have hne : (pts B \ {pt B m}).Nonempty := by
    refine ⟨pt B (m + 1), pt_mem B _, fun h => ?_⟩
    have := (pt_eq_iff B).1 h
    have h2 : (m + 1) % p = (m + 0) % p := by simpa using this
    have := Nat.ModEq.add_left_cancel' m (show m + 1 ≡ m + 0 [MOD p] from h2)
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    exact one_ne_zero this
  refine (le_infDist hne).2 fun z hz => ?_
  rw [dist_eq_norm]
  exact hcl.sep (pt_mem B m) hz.1 fun h => hz.2 h.symm

lemma Closest.sp_zero (hcl : Closest B j) (hp : 2 ≤ p) (hj : ell B j ≠ 0) : sp B 0 = ‖ell B j‖ := by
  refine le_antisymm ?_ (hcl.le_sp hp 0)
  have h1 : pt B j ∈ pts B \ {pt B 0} := ⟨pt_mem B _, fun h => hj (by rw [ell, h, sub_self])⟩
  refine (infDist_le_dist_of_mem h1).trans (le_of_eq ?_)
  rw [dist_comm, dist_eq_norm, ell]


end ClosestSpacing
section stat

/-- **The situation in A.3 after "The return on the whole plane"**, along an ultrafilter: stationary cycles with
multipliers tending to `1` for which the conclusions of the identity lemma hold. The last field is the bound for the
simple coefficients that follows from (A.12). -/
structure Stat (𝒰 : Ultrafilter ℕ) {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ)
    (S : Set ℂ) (η : ℂ → ℂ) (C₀ : ℝ) : Prop where
  two : ∀ n, 2 ≤ p n
  m0 : ∀ n, (B n).mult ≠ 0
  m1 : ∀ n, (B n).mult ≠ 1
  stat : ∀ n, (B n).Stationary
  ell_ne : ∀ n, ell (B n) (j n) ≠ 0
  closest : ∀ n, Closest (B n) (j n)
  lim : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)
  good : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in 𝒰, Good (B n) (j n) L ε
  partC : PartC (𝒰 : Filter ℕ) B j S η
  C_nonneg : 0 ≤ C₀
  coef : ∀ n i, ‖ell (B n) (j n) * (B n).a i‖ ≤ C₀ * (1 + ‖ell (B n) (j n) * (B n).a 0‖)

/-- **Lemma A.4, first part.** If `f^m` maps a point of `Ψ(D(0, r))` into this set, then `|ℓ_m| ≈ |ℓ|` and the mark of
`b_m` lies in a disk of radius about `2 r`. -/
lemma Good.return_index {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε : ℝ} (g : Good B j L ε) (hε : 0 < ε)
    (hcl : Closest B j) (hp : 2 ≤ p) {m : ℕ} (hm : m ≤ p) {r : ℝ} (hr : 0 ≤ r) (hεr : 8 * ε * (r + 1) ≤ 1) (hL : 6 * r + 20 ≤ L)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (h : (f c)^[m] (Psi B j 0 x) = Psi B j 0 y) :
    ‖lm B j m‖ ≤ (1 + 4 * ε) * ‖ell B j‖ ∧ ‖PsiI B j 0 (pt B m)‖ ≤ 2 * r + 1 := by
  have hj := g.ell_ne
  have hε8 : ε ≤ 1 / 8 := by nlinarith
  have hl : 0 < ‖ell B j‖ := norm_pos_iff.2 hj
  have hlm : 0 < ‖lm B j m‖ := norm_pos_iff.2 (lm_ne B g.mult_ne hj m)
  have h1 := g.spacing hε hcl hm (by linarith)
  have h2 := hcl.le_sp hp m
  have h3 : ‖ell B j‖ ≤ (1 + 2 * ε) * ‖lm B j m‖ := by
    have := (abs_le.1 h1).2
    have : sp B m / ‖lm B j m‖ ≤ 1 + 2 * ε := by linarith
    exact h2.trans ((div_le_iff₀ hlm).1 this)
  have hT := g.T_near m hm x (by linarith)
  have hT' : ‖TT B j m x‖ ≤ r + ε := by
    have := norm_sub_norm_le (TT B j m x) x; linarith
  have e1 : pt B m + lm B j m * TT B j m x = pt B 0 + ell B j * y := by
    have := Psi_TT B g.mult_ne hj m x
    rw [h, Psi, Psi, lm_zero] at this; exact this
  have e2 : ‖pt B 0 - pt B m‖ ≤ ‖lm B j m‖ * (r + ε) + ‖ell B j‖ * r := by
    have : pt B 0 - pt B m = lm B j m * TT B j m x - ell B j * y := by linear_combination -e1
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]; gcongr
  have e3 : ‖PsiI B j m (pt B 0)‖ ≤ 3 * r + 2 := by
    rw [norm_PsiI, div_le_iff₀ hlm]
    have : ‖ell B j‖ * r ≤ (1 + 2 * ε) * ‖lm B j m‖ * r := by gcongr
    have h4 : 0 ≤ ‖lm B j m‖ * r := by positivity
    nlinarith
  have e4 : ‖PsiI B j m (pt B j) - PsiI B j m (pt B 0)‖ ≤ 2 := by
    rw [PsiI_sub, norm_div, div_le_iff₀ hlm]
    have : pt B j - pt B 0 = ell B j := rfl
    rw [this]; nlinarith
  have e5 : ‖PsiI B j m (pt B j)‖ ≤ 3 * r + 4 := by
    have := norm_sub_norm_le (PsiI B j m (pt B j)) (PsiI B j m (pt B 0)); linarith
  have h5 := g.sep hε hcl hm (pt_mem B 0) (pt_mem B j) (fun h => hj (by rw [ell, h, sub_self])) (by linarith) (by linarith)
  rw [norm_sub_rev, PsiI_sub, norm_div, le_div_iff₀ hlm, show pt B j - pt B 0 = ell B j from rfl] at h5
  have h6 : ‖lm B j m‖ ≤ (1 + 4 * ε) * ‖ell B j‖ := by
    have h7 : ‖lm B j m‖ * 1 ≤ ‖lm B j m‖ * ((1 + 4 * ε) * (1 - 2 * ε)) := by
      gcongr; nlinarith
    have h8 : (1 + 4 * ε) * ((1 - 2 * ε) * ‖lm B j m‖) ≤ (1 + 4 * ε) * ‖ell B j‖ := by gcongr
    linarith
  refine ⟨h6, ?_⟩
  rw [norm_PsiI, lm_zero, div_le_iff₀ hl, norm_sub_rev]
  refine e2.trans ?_
  have h9 : ‖lm B j m‖ * (r + ε) ≤ (1 + 4 * ε) * ‖ell B j‖ * (r + ε) := by gcongr
  refine (add_le_add h9 le_rfl).trans ?_
  have h10 : (1 + 4 * ε) * (r + ε) + r ≤ 2 * r + 1 := by nlinarith
  calc _ = ((1 + 4 * ε) * (r + ε) + r) * ‖ell B j‖ := by ring
    _ ≤ _ := by gcongr

/-- the bound for the overlap in Lemma A.4 -/
noncomputable def cnt (S : Set ℂ) (r : ℝ) : ℕ := (S ∩ closedBall 0 (2 * r + 3)).ncard

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ}

lemma PartC.fin (h : PartC (𝒰 : Filter ℕ) B j S η) (R : ℝ) : (S ∩ closedBall 0 R).Finite :=
  finite_of_sep (fun a ha b hb hab => h.sep a ha.1 b hb.1 hab) (R := R) fun a ha => by simpa using ha.2

lemma Stat.locConv (H : Stat 𝒰 B j S η C₀) : LocConv (𝒰 : Filter ℕ) (fun n => marks (B n) (j n) 0) S := by
  intro R ε hε
  filter_upwards [H.partC.conv R ε hε] with n hn
  exact hn 0 (by have := H.two n; omega)

/-- **Lemma A.4, second part.** -/
lemma Stat.overlap (H : Stat 𝒰 B j S η C₀) {r : ℝ} (hr : 0 ≤ r) : ∀ᶠ n in 𝒰, ∀ z,
    ∑ k ∈ Finset.Icc 1 (p n), (((f (c n))^[k] ∘ Psi (B n) (j n) 0) '' closedBall 0 r).indicator (fun _ => (1 : ℝ)) z ≤ cnt S r := by
  classical
  set ε := 1 / (16 * (r + 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 8 * ε * ((r + 1 / 2) + 1) ≤ 1 := by
    rw [hε, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε]; exact one_div_le_one_div_of_le two_pos (by linarith)
  filter_upwards [H.good (6 * (r + 1 / 2) + 20) ε hε0, H.locConv (2 * r + 2) (1 / 4) (by norm_num)] with n g hconv z
  have hj := H.ell_ne n
  have hcl := H.closest n
  set F : ℕ → ℂ → ℂ := fun k => (f (c n))^[k] ∘ Psi (B n) (j n) 0
  set I := (Finset.Icc 1 (p n)).filter fun k => z ∈ F k '' closedBall 0 r
  have e1 : ∑ k ∈ Finset.Icc 1 (p n), (F k '' closedBall 0 r).indicator (fun _ => (1 : ℝ)) z = I.card := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun k _ => by simp [indicator]
  rw [e1]
  norm_cast
  rcases I.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  set k₀ := I.min' hne
  have hk₀ : k₀ ∈ I := I.min'_mem hne
  obtain ⟨hk1, y, hy, hyz⟩ := Finset.mem_filter.1 hk₀
  have hk1 := Finset.mem_Icc.1 hk1
  -- the marks
  have hmark : ∀ k ∈ I, ‖PsiI (B n) (j n) 0 (pt (B n) (k - k₀))‖ ≤ 2 * r + 2 := by
    intro k hk
    obtain ⟨hk2, x, hx, hxz⟩ := Finset.mem_filter.1 hk
    have hk2 := Finset.mem_Icc.1 hk2
    have hle : k₀ ≤ k := I.min'_le k hk
    have hGx := g.G_near x (by have := mem_closedBall_zero_iff.1 hx; linarith)
    have hGy := g.G_near y (by have := mem_closedBall_zero_iff.1 hy; linarith)
    have hx' : ‖GG (B n) (j n) x‖ ≤ r + 1 / 2 := by
      have := norm_sub_norm_le (GG (B n) (j n) x) x; have := mem_closedBall_zero_iff.1 hx; linarith
    have hy' : ‖GG (B n) (j n) y‖ ≤ r + 1 / 2 := by
      have := norm_sub_norm_le (GG (B n) (j n) y) y; have := mem_closedBall_zero_iff.1 hy; linarith
    have e2 : (f (c n))^[k - k₀] (Psi (B n) (j n) 0 (GG (B n) (j n) x)) = Psi (B n) (j n) 0 (GG (B n) (j n) y) := by
      rw [Psi_GG _ g.mult_ne hj, Psi_GG _ g.mult_ne hj, ← Function.iterate_add_apply]
      have h1 : (f (c n))^[p n - k₀] z = (f (c n))^[p n] (Psi (B n) (j n) 0 y) := by
        rw [← hyz]; show (f (c n))^[p n - k₀] ((f (c n))^[k₀] _) = _
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk1.2]
      have h2 : (f (c n))^[p n - k₀] z = (f (c n))^[k - k₀ + p n] (Psi (B n) (j n) 0 x) := by
        rw [← hxz]; show (f (c n))^[p n - k₀] ((f (c n))^[k] _) = _
        rw [← Function.iterate_add_apply, show p n - k₀ + k = k - k₀ + p n by omega]
      rw [← h1, h2]
    have := (g.return_index hε0 hcl (H.two n) (m := k - k₀) (by omega) (r := r + 1 / 2) (by linarith) hε1 le_rfl hx' hy' e2).2
    linarith
  -- an injection into `S`
  have hS : ∀ k ∈ I, ∃ a ∈ S, ‖PsiI (B n) (j n) 0 (pt (B n) (k - k₀)) - a‖ ≤ 1 / 4 := fun k hk =>
    hconv.1 _ (pt_mem_marks _ _ _ _) (hmark k hk)
  choose! a ha ha' using hS
  have hsub : (I.image a : Set ℂ) ⊆ S ∩ closedBall 0 (2 * r + 3) := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    refine ⟨ha k hk, mem_closedBall_zero_iff.2 ?_⟩
    have h1 := hmark k hk; have h2 := ha' k hk
    have := norm_sub_norm_le (a k) (PsiI (B n) (j n) 0 (pt (B n) (k - k₀)))
    rw [norm_sub_rev] at this; linarith
  have hinj : InjOn a I := by
    intro k hk l hl hkl
    have hk : k ∈ I := hk
    have hl : l ∈ I := hl
    have h1 := ha' k hk; have h2 := ha' l hl
    rw [← hkl, norm_sub_rev] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 (pt (B n) (k - k₀))) (a k)
      (PsiI (B n) (j n) 0 (pt (B n) (l - k₀)))
    have hkp := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
    have hlp := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
    have hkl' : k₀ ≤ k := I.min'_le k hk
    have hll' : k₀ ≤ l := I.min'_le l hl
    by_contra hne
    have h4 := hcl.marks hj (pt_mem (B n) (k - k₀)) (pt_mem (B n) (l - k₀)) fun h => hne (by
      have := pt_inj (B n) (by omega) (by omega) h; omega)
    linarith
  calc I.card = (I.image a).card := (Finset.card_image_of_injOn hinj).symm
    _ = (I.image a : Set ℂ).ncard := (ncard_coe_finset _).symm
    _ ≤ _ := ncard_le_ncard hsub (H.partC.fin _)

end stat

section nrm

lemma pfr_mul {κ : Type} [Fintype κ] (e : κ → ℂ) (ω w : ℂ) (a : κ → ℂ) (x : ℂ) :
    pfr e (ω * w) (fun i => ω * a i) x = ω * pfr e w a x := by
  rw [pfr, pfr, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- `Ψ^* Q` -/
noncomputable def PP {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℂ := B.Q (Psi B j 0 x) * ell B j ^ 2

section one
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ}

lemma PP_eq (hj : ell B j ≠ 0) (x : ℂ) : PP B j x = pfr (fun i => PsiI B j 0 (B.b i)) 1 (fun i => ell B j * B.a i) x := by
  have h := Q_pfr B (pt B 0) hj 1 x
  simp only [one_mul] at h
  rw [PP, Psi, lm_zero, h]
  simp only [PsiI, lm_zero]

lemma range_marks : (range fun i => PsiI B j 0 (B.b i)) = marks B j 0 := by
  rw [marks, pts, ← range_comp]; rfl

lemma PP_differentiableAt (hj : ell B j ≠ 0) {x : ℂ} (hx : x ∉ marks B j 0) : DifferentiableAt ℂ (PP B j) x := by
  rw [show PP B j = fun x => pfr (fun i => PsiI B j 0 (B.b i)) 1 (fun i => ell B j * B.a i) x from funext (PP_eq hj)]
  unfold pfr
  refine DifferentiableAt.fun_sum fun i _ => diff_term _ _ _ (sub_ne_zero.2 fun h => hx ?_)
  rw [← range_marks]; exact ⟨i, h.symm⟩

lemma AA_zero (x : ℂ) : AA B (Psi B j 0) 0 x = PP B j x := by
  have : deriv (Psi B j 0) x = ell B j := by
    have h : HasDerivAt (Psi B j 0) (ell B j) x := by
      unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' x).const_mul (ell B j)).const_add (pt B 0)
    exact h.deriv
  simp only [AA, Function.iterate_zero, id, Function.id_comp, this, PP]

lemma AA_p (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (x : ℂ) :
    AA B (Psi B j 0) p x = PP B j (GG B j x) * deriv (GG B j) x ^ 2 := by
  have e : (f c)^[p] ∘ Psi B j 0 = fun x => Psi B j 0 (GG B j x) := funext fun x => (Psi_GG B h hj x).symm
  have : deriv (fun x => Psi B j 0 (GG B j x)) x = ell B j * deriv (GG B j) x := by
    unfold Psi; rw [lm_zero]
    exact (((differentiable_GG B x).hasDerivAt.const_mul (ell B j)).const_add (pt B 0)).deriv
  simp only [AA, e, this, ← Psi_GG B h hj, PP]; ring

end one

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ}

/-- The limit (A.13) of the normalized differentials `M⁻¹ Ψ^* Q`. -/
structure Nrm (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (S : Set ℂ) (M : ℕ → ℝ) (q : ℂ → ℂ) : Prop where
  one_le : ∀ n, 1 ≤ M n
  diff : DifferentiableOn ℂ q Sᶜ
  conv : TendstoLocallyUniformlyOn (fun n x => PP (B n) (j n) x / M n) q 𝒰 Sᶜ
  germ : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) ∧ ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0
  growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∉ S, ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ s ∈ S, d ≤ ‖x - s‖) → ‖q x‖ ≤ K * (1 + ‖x‖) ^ 4 / d ^ 2
  pole : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) ∧
    Tendsto (fun n => 1 / (M n : ℂ)) 𝒰 (𝓝 (h 0)) ∧ Tendsto (fun n => ell (B n) (j n) * (B n).a 0 / M n) 𝒰 (𝓝 (deriv h 0))
  affine : Tendsto M 𝒰 atTop → (∃ A : ℝ, ∀ᶠ n in 𝒰, ‖ell (B n) (j n) * (B n).a 0‖ ≤ A) →
    ∃ t₀ t₁ : ℂ, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧ ∀ x ∉ S, q x = t₀ + t₁ * x

/-- the marks as an indexed family, and their properties -/
lemma marks_sep (hcl : ∀ n, Closest (B n) (j n)) (hj : ∀ n, ell (B n) (j n) ≠ 0) (n : ℕ) (i k : ZMod (p n)) (h : i ≠ k) :
    (1 : ℝ) ≤ ‖PsiI (B n) (j n) 0 ((B n).b i) - PsiI (B n) (j n) 0 ((B n).b k)‖ :=
  (hcl n).marks (hj n) (mem_range_self i) (mem_range_self k) fun e => h ((B n).inj e)

lemma mark_zero (n : ℕ) : PsiI (B n) (j n) 0 ((B n).b 0) = 0 := by
  have : (B n).b 0 = pt (B n) 0 := by simp [pt]
  rw [this, PsiI_pt]

lemma Stat.exists_nrm (H : Stat 𝒰 B j S η C₀) : ∃ M q, Nrm 𝒰 B j S M q := by
  set lam : ℕ → ℂ := fun n => ell (B n) (j n)
  set m : ℕ → ℝ := fun n => max 1 ‖lam n * (B n).a 0‖
  set ω : ℕ → ℂ := fun n => ((m n : ℝ) : ℂ)⁻¹ with hω
  have hmx : ∀ n, 0 < m n := fun n => lt_max_of_lt_left one_pos
  have hm1 : ∀ n, 1 ≤ m n := fun n => le_max_left _ _
  have hωn : ∀ n, ‖ω n‖ = (m n)⁻¹ := fun n => by
    simp only [hω]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hmx n).le]
  have hω1 : ∀ n, ‖ω n‖ ≤ 1 := fun n => by rw [hωn]; exact inv_le_one_of_one_le₀ (hm1 n)
  have hcn : ∀ n i, ‖ω n * (lam n * (B n).a i)‖ ≤ 2 * C₀ := by
    intro n i
    rw [norm_mul, hωn, inv_mul_le_iff₀ (hmx n)]
    refine (H.coef n i).trans ?_
    have h2 : 1 + ‖lam n * (B n).a 0‖ ≤ 2 * m n := by linarith [hm1 n, le_max_right 1 ‖lam n * (B n).a 0‖]
    calc _ ≤ C₀ * (2 * m n) := by gcongr; exact H.C_nonneg
      _ = _ := by ring
  have hc0 : ∀ n, 1 ≤ ‖ω n‖ ∨ 1 ≤ ‖ω n * (lam n * (B n).a 0)‖ := by
    intro n
    rcases le_total ‖lam n * (B n).a 0‖ 1 with h | h
    · left; rw [hωn, show m n = 1 from max_eq_left h, inv_one]
    · right; rw [norm_mul, hωn, show m n = ‖lam n * (B n).a 0‖ from max_eq_right h, inv_mul_cancel₀ (by linarith)]
  have hSc : LocConv (𝒰 : Filter ℕ) (fun n => range fun i => PsiI (B n) (j n) 0 ((B n).b i)) S := by
    simp only [range_marks]; exact H.locConv
  obtain ⟨N, q, L⟩ := exists_plim (𝒰 := 𝒰) (e := fun n i => PsiI (B n) (j n) 0 ((B n).b i)) (w := ω)
    (a := fun n i => ω n * (lam n * (B n).a i)) (S := S)
    (σ := 1) (C := 2 * C₀) one_pos (by have := H.C_nonneg; positivity) (fun n => 0) (mark_zero (B := B) (j := j))
    (marks_sep H.closest H.ell_ne) hω1 hcn
    H.partC.closed H.partC.sep hSc
  have e1 : ∀ n x, pfr (fun i => PsiI (B n) (j n) 0 ((B n).b i)) (ω n) (fun i => ω n * (lam n * (B n).a i)) x / N n =
      PP (B n) (j n) x / ((m n * N n : ℝ) : ℂ) := fun n x => by
    have := pfr_mul (fun i => PsiI (B n) (j n) 0 ((B n).b i)) (ω n) 1 (fun i => lam n * (B n).a i) x
    rw [mul_one] at this
    rw [this, PP_eq (H.ell_ne n)]
    simp only [hω, lam]; push_cast; field_simp
  refine ⟨fun n => m n * N n, q, fun n => one_le_mul_of_one_le_of_one_le (hm1 n) (L.one_le n), L.diff, ?_,
    L.germ one_pos (fun n => 0) (mark_zero (B := B) (j := j)) H.partC.zero H.partC.sep ⟨1, one_pos, Eventually.of_forall hc0⟩,
    L.growth, ?_, ?_⟩
  · have := L.conv
    simp only [e1] at this
    exact this
  · obtain ⟨h, h1, h2, h3, h4⟩ := L.pole 0 H.partC.zero (fun _ => 0) (by simp only [mark_zero]; exact tendsto_const_nhds)
    have hb : ball (0 : ℂ) (1 / 4) ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num)
    refine ⟨h, h1.analyticAt hb, ?_, h3.congr fun n => ?_, h4.congr fun n => ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with x hx hx'
      simpa using h2 x hx hx'
    · simp only [hω]; push_cast; field_simp
    · simp only [hω, lam]; push_cast; field_simp
  · rintro hM ⟨A, hA⟩
    refine L.affine ?_
    have h1 : ∀ᶠ n in 𝒰, m n ≤ max 1 A := hA.mono fun n hn => max_le_max le_rfl hn
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [h1, hM.eventually_ge_atTop (max 1 A * max K 0)] with n h2 h3
    have hpos : 0 < max 1 A := lt_max_of_lt_left one_pos
    have h4 : m n * N n ≤ max 1 A * N n := by
      have := L.one_le n; gcongr
    exact (le_max_left K 0).trans (le_of_mul_le_mul_left (h3.trans h4) hpos)

lemma log_mult_le {μ : ℂ} (h : μ ≠ 0) : Real.log ‖μ‖ ≤ ‖μ - 1‖ := by
  have h1 := Real.log_le_sub_one_of_pos (norm_pos_iff.2 h)
  have h2 := norm_sub_norm_le μ 1
  rw [norm_one] at h2; linarith

/-- a set at positive distance from `S` contains no marks, eventually -/
lemma Stat.far (H : Stat 𝒰 B j S η C₀) {V : Set ℂ} {r d : ℝ} (hd : 0 < d) (hVr : V ⊆ closedBall 0 r)
    (hVS : ∀ x ∈ V, ∀ s ∈ S, d ≤ ‖x - s‖) : ∀ᶠ n in 𝒰, ∀ x ∈ V, ∀ z ∈ marks (B n) (j n) 0, d / 2 ≤ ‖x - z‖ := by
  filter_upwards [H.locConv (r + d) (d / 2) (by positivity)] with n hn x hx z hz
  by_contra hlt
  push Not at hlt
  have h1 : ‖z‖ ≤ r + d := by
    have := norm_sub_norm_le z x; rw [norm_sub_rev] at this
    have := mem_closedBall_zero_iff.1 (hVr hx); linarith
  obtain ⟨y, hy, hy'⟩ := hn.1 z hz h1
  have h2 := hVS x hx y hy
  have := norm_sub_le_norm_sub_add_norm_sub x z y
  linarith

/-- **(A.11)** for `Ψ(V)`: all differences along the orbit are controlled by one function `G` of small mass. -/
lemma Stat.mass (H : Stat 𝒰 B j S η C₀) {V : Set ℂ} {r d : ℝ} (hV : IsOpen V) (hr : 0 ≤ r) (hd : 0 < d) (hVr : V ⊆ closedBall 0 r)
    (hVS : ∀ x ∈ V, ∀ s ∈ S, d ≤ ‖x - s‖) : ∀ᶠ n in 𝒰, ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G V ∧
      ∫ x in V, G x ≤ cnt S r * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ V, 0 ≤ G x ∧ ∀ i k, i ≤ k → k ≤ p n →
        ‖AA (B n) (Psi (B n) (j n) 0) k x - AA (B n) (Psi (B n) (j n) 0) i x‖ + ‖AA (B n) (Psi (B n) (j n) 0) i x‖ -
          ‖AA (B n) (Psi (B n) (j n) 0) k x‖ ≤ G x := by
  filter_upwards [H.overlap hr, H.good (r + 1) (d / 4) (by positivity), H.far hd hVr hVS] with n h1 g h3
  have hj := H.ell_ne n
  obtain ⟨G, g1, g2, g3⟩ := chain_defect (B n) (H.m0 n) (H.m1 n) (H.stat n) (m := p n) hV (Φ := Psi (B n) (j n) 0)
    (differentiable_Psi (B n) 0).differentiableOn (by
      intro x hx y hy h
      have h : (f (c n))^[p n] (Psi (B n) (j n) 0 x) = (f (c n))^[p n] (Psi (B n) (j n) 0 y) := h
      rw [← Psi_GG _ (H.m0 n) hj, ← Psi_GG _ (H.m0 n) hj] at h
      have h' := congrArg (PsiI (B n) (j n) 0) h
      rw [PsiI_Psi _ (H.m0 n) hj, PsiI_Psi _ (H.m0 n) hj] at h'
      have hs : ∀ z ∈ V, z ∈ ball (0 : ℂ) (r + 1) := fun z hz => by
        have := mem_closedBall_zero_iff.1 (hVr hz); rw [mem_ball_zero_iff]; linarith
      exact g.inj (hs x hx) (hs y hy) h')
    (by
      intro x hx h
      rw [← Psi_GG _ (H.m0 n) hj] at h
      have h4 := h3 x hx (GG (B n) (j n) x) ⟨_, h, by rw [PsiI_Psi _ (H.m0 n) hj]⟩
      have h5 := g.G_near x (by have := mem_closedBall_zero_iff.1 (hVr hx); linarith)
      rw [norm_sub_rev] at h5; linarith)
    (ν := cnt S r) (fun z => by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h1 z)
      exact indicator_le_indicator_of_subset (image_mono hVr) (fun _ => zero_le_one) z)
  refine ⟨G, g1, g2.trans ?_, g3⟩
  have := log_mult_le (H.m0 n)
  gcongr

end nrm


end GeneralMultibrot.UnboundedA2
