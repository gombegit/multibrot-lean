/-
Private GeneralMultibrot research development.
Degree-neutral displacement extraction and global invariant differential
from Kurik MLC/PropositionA3.lean §§disp,glob,glob2,disp2 (and one
MLC/QuadDiff.lean analytic germ lemma), pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Actual named-cycle return and canonical Levin residues are general d.
-/
module
public import GeneralMultibrot.UnboundedA3StatNorm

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
/-- A real-valued analytic germ is constant. -/
lemma eventually_const_of_real {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ y in 𝓝 x, (g y).im = 0) : ∀ᶠ y in 𝓝 x, g y = g x := by
  refine hg.eventually_constant_or_nhds_le_map_nhds.resolve_right fun hle => ?_
  have h1 : {w : ℂ | w.im = 0} ∈ 𝓝 (g x) := hle h
  have h2 : Tendsto (fun t : ℝ => g x + t * I) (𝓝[≠] 0) (𝓝 (g x)) := by
    have : Continuous fun t : ℝ => g x + t * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have h3 : (g x).im = 0 := h.self_of_nhds
  have ht : (g x + t * I).im = 0 := ht
  simp [h3] at ht
  exact ht0 ht

section disp
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

lemma norm_one_add_le (z : ℂ) : ‖1 + z‖ ≤ 1 + z.re + ‖z‖ ^ 2 := by
  have h1 : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im]; ring
  have h2 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs]; gcongr; exact abs_re_le_norm z
  refine abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (z.re + ‖z‖ ^ 2)]) (by nlinarith [sq_nonneg (z.re + 1)]) |>.2

/-- the displacement of the return -/
noncomputable def uu {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℂ := GG B j x - x

/-- `G^* Ψ^* Q / Ψ^* Q - 1` -/
noncomputable def xi {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℂ :=
  PP B j (GG B j x) * deriv (GG B j) x ^ 2 / PP B j x - 1

lemma differentiable_uu {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) : Differentiable ℂ (uu B j) :=
  (differentiable_GG B).sub differentiable_id

lemma deriv_uu {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : deriv (uu B j) x = deriv (GG B j) x - 1 :=
  ((differentiable_GG B x).hasDerivAt.sub (hasDerivAt_id' x)).deriv

/-- `u` and `u'` are small on large disks -/
lemma Stat.small (H : Stat 𝒰 B j S η C₀) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝒰, ∀ x : ℂ, ‖x‖ ≤ r → ‖uu (B n) (j n) x‖ ≤ ε ∧ ‖deriv (uu (B n) (j n)) x‖ ≤ ε := by
  filter_upwards [H.good (r + 1) ε hε] with n g x hx
  refine ⟨g.G_near x (by linarith), ?_⟩
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (f := uu (B n) (j n)) (C := ε) one_pos
    ((differentiable_uu _ _).diffContOnCl) fun z hz => g.G_near z (by
      rw [mem_sphere, dist_eq_norm] at hz
      have := norm_sub_norm_le z x; linarith)
  simpa using this

/-- Uniform data near a point that is not in `S` and not a zero of `q`. -/
structure Loc (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (S : Set ℂ) (M : ℕ → ℝ) (q : ℂ → ℂ) (x₀ : ℂ)
    (s m Lam : ℝ) : Prop where
  s_pos : 0 < s
  m_pos : 0 < m
  Lam_nonneg : 0 ≤ Lam
  sLam : s * Lam ≤ 1 / 20
  sub : closedBall x₀ (10 * s) ⊆ Sᶜ ∩ {x | q x ≠ 0}
  dist : ∃ d > 0, ∀ x ∈ ball x₀ (10 * s), ∀ a ∈ S, d ≤ ‖x - a‖
  low : ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (10 * s), x ∉ marks (B n) (j n) 0 ∧ m * M n ≤ ‖PP (B n) (j n) x‖
  lip : ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (10 * s), ∀ y ∈ ball x₀ (10 * s),
    ‖PP (B n) (j n) y / PP (B n) (j n) x - 1‖ ≤ Lam * ‖y - x‖

lemma exists_loc (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {x₀ : ℂ} (hx₀ : x₀ ∉ S) (hq : q x₀ ≠ 0) :
    ∃ s m Lam, Loc 𝒰 B j S M q x₀ s m Lam := by
  have hSo : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have hqc : ContinuousOn q Sᶜ := L.diff.continuousOn
  set m := ‖q x₀‖ / 4 with hm
  have hm0 : 0 < m := by have := norm_pos_iff.2 hq; positivity
  have hnh : {x | x ∈ Sᶜ ∧ 2 * m < ‖q x‖ ∧ ‖q x‖ < 8 * m} ∈ 𝓝 x₀ := by
    have h1 := (hqc.continuousAt (hSo.mem_nhds hx₀)).norm
    have hq0 := norm_pos_iff.2 hq
    filter_upwards [hSo.mem_nhds hx₀, h1.eventually (lt_mem_nhds (show 2 * m < ‖q x₀‖ by rw [hm]; linarith)),
      h1.eventually (gt_mem_nhds (show ‖q x₀‖ < 8 * m by rw [hm]; linarith))] with x h2 h3 h4
    exact ⟨h2, h3, h4⟩
  obtain ⟨R', hR', hsub'⟩ := Metric.mem_nhds_iff.1 hnh
  set R := R' / 4 with hR
  have hR0 : 0 < R := by positivity
  have hsub : ∀ x ∈ closedBall x₀ (3 * R), x ∈ Sᶜ ∧ 2 * m < ‖q x‖ ∧ ‖q x‖ < 8 * m := fun x hx =>
    hsub' (closedBall_subset_ball (by rw [hR]; linarith) hx)
  have hball : ball x₀ (2 * R) ⊆ closedBall 0 (‖x₀‖ + 2 * R) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x x₀; linarith
  have hdist : ∀ x ∈ ball x₀ (2 * R), ∀ a ∈ S, R ≤ ‖x - a‖ := by
    intro x hx a ha
    by_contra hlt
    push Not at hlt
    rw [mem_ball, dist_eq_norm] at hx
    refine (hsub a ?_).1 ha
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub a x x₀
    rw [norm_sub_rev a x] at this; linarith
  have hfar := H.far hR0 hball hdist
  have hcpt := (tendstoLocallyUniformlyOn_iff_forall_isCompact hSo).1 L.conv (closedBall x₀ (2 * R))
    (fun x hx => (hsub x (closedBall_subset_closedBall (by linarith) hx)).1) (isCompact_closedBall _ _)
  have hMn : ∀ n, ‖(M n : ℂ)‖ = M n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (L.one_le n))]
  have hest : ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (2 * R), m ≤ ‖PP (B n) (j n) x / M n‖ ∧ ‖PP (B n) (j n) x / M n‖ ≤ 9 * m := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcpt m hm0] with n hn x hx
    have h1 := hn x (ball_subset_closedBall hx)
    rw [dist_eq_norm] at h1
    have h2 := hsub x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
    have h3 := norm_sub_norm_le (q x) (PP (B n) (j n) x / M n)
    have h4 := norm_sub_norm_le (PP (B n) (j n) x / M n) (q x)
    rw [norm_sub_rev] at h4
    constructor <;> linarith [h2.2.1, h2.2.2]
  set Lam := 18 / R with hLam
  have hLam0 : 0 < Lam := by positivity
  set s := min (R / 20) (1 / (20 * Lam)) with hs
  have hs0 : 0 < s := by positivity
  have hsR : 10 * s ≤ R / 2 := by have := min_le_left (R / 20) (1 / (20 * Lam)); linarith
  have hsub2 : ball x₀ (10 * s) ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  refine ⟨s, m, Lam, hs0, hm0, hLam0.le, ?_, fun x hx => ?_, ⟨R, hR0, fun x hx => hdist x (hsub2 hx)⟩, ?_, ?_⟩
  · calc s * Lam ≤ 1 / (20 * Lam) * Lam := by gcongr; exact min_le_right _ _
      _ = 1 / 20 := by field_simp
  · have := hsub x (closedBall_subset_closedBall (by linarith) hx)
    exact ⟨this.1, norm_pos_iff.1 (by linarith [this.2.1])⟩
  · filter_upwards [hest, hfar] with n h1 h2 x hx
    refine ⟨fun h => ?_, ?_⟩
    · have := h2 x (hsub2 hx) x h
      rw [sub_self, norm_zero] at this; linarith
    · have := (h1 x (hsub2 hx)).1
      rwa [norm_div, hMn, le_div_iff₀ (one_pos.trans_le (L.one_le n))] at this
  · filter_upwards [hest, hfar] with n h1 h2 x hx y hy
    have hMp : (M n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le (L.one_le n)).ne'
    have hxb : ball x R ⊆ ball x₀ (2 * R) := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz hx ⊢
      have := norm_sub_le_norm_sub_add_norm_sub z x x₀; linarith
    have hdif : DifferentiableOn ℂ (fun x => PP (B n) (j n) x / M n) (ball x R) := fun z hz =>
      ((PP_differentiableAt (H.ell_ne n) fun h => by
        have := h2 z (hxb hz) z h; rw [sub_self, norm_zero] at this; linarith).div_const _).differentiableWithinAt
    have hyx : y ∈ ball x R := by
      rw [mem_ball, dist_eq_norm] at hx hy ⊢
      have := norm_sub_le_norm_sub_add_norm_sub y x₀ x; rw [norm_sub_rev x₀ x] at this; linarith
    have h3 := GeneralMultibrot.ElementarySchottkyConsequences.osc hdif (fun w hw => (h1 w (hxb hw)).2) hyx
    have h4 := (h1 x (hsub2 hx)).1
    have hP : PP (B n) (j n) x ≠ 0 := fun h => by rw [h, zero_div, norm_zero] at h4; linarith
    have e : PP (B n) (j n) y / PP (B n) (j n) x - 1 =
        (PP (B n) (j n) y / M n - PP (B n) (j n) x / M n) / (PP (B n) (j n) x / M n) := by field_simp
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    refine h3.trans ?_
    calc 2 * (9 * m) / R * ‖y - x‖ = Lam * ‖y - x‖ * m := by rw [hLam]; ring
      _ ≤ _ := by gcongr

/-- the equation for `u'`, with its errors -/
lemma eq_uu {ρ u' ξ : ℂ} {a : ℝ} (h : ρ * (1 + u') ^ 2 = 1 + ξ) (hρ : ‖ρ - 1‖ ≤ a) (hu : ‖u'‖ ≤ 1 / 4) :
    ‖u'‖ ≤ ‖ξ‖ + 2 * a ∧ ‖ξ‖ ≤ 3 * ‖u'‖ + 2 * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hρ
  have h1 : ‖(ρ - 1) * (1 + u') ^ 2‖ ≤ a * (5 / 4) ^ 2 := by
    rw [norm_mul, norm_pow]
    have : ‖1 + u'‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    gcongr
  have h2 : ‖u' ^ 2‖ ≤ 1 / 4 * ‖u'‖ := by rw [norm_pow]; nlinarith [norm_nonneg u']
  constructor
  · have e : 2 * u' = ξ - u' ^ 2 - (ρ - 1) * (1 + u') ^ 2 := by linear_combination h
    have h3 : ‖2 * u'‖ ≤ ‖ξ‖ + ‖u' ^ 2‖ + ‖(ρ - 1) * (1 + u') ^ 2‖ := by
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_mul, Complex.norm_ofNat] at h3
    linarith [norm_nonneg u', norm_nonneg ξ]
  · have e : ξ = 2 * u' + u' ^ 2 + (ρ - 1) * (1 + u') ^ 2 := by linear_combination -h
    have h3 : ‖ξ‖ ≤ ‖2 * u'‖ + ‖u' ^ 2‖ + ‖(ρ - 1) * (1 + u') ^ 2‖ := by
      rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_mul, Complex.norm_ofNat] at h3
    linarith [norm_nonneg u']

/-- `u = O(σ)` near `x`, uniformly along the sequence -/
def OO (𝒰 : Ultrafilter ℕ) (σ : ℕ → ℝ) (u : ℕ → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ y ∈ ball x r, ‖u n y‖ ≤ C * σ n

lemma isOpen_OO (σ : ℕ → ℝ) (u : ℕ → ℂ → ℂ) : IsOpen {x | OO 𝒰 σ u x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r, hr, C, hC, h⟩
  refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, C, hC, h.mono fun n hn z hz => hn z ?_⟩⟩
  rw [mem_ball, dist_eq_norm] at *
  have := norm_sub_le_norm_sub_add_norm_sub z y x; linarith

/-- on a compact set the bound is uniform -/
lemma OO.compact {σ : ℕ → ℝ} (hσ : ∀ n, 0 ≤ σ n) {u : ℕ → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (h : ∀ x ∈ K, OO 𝒰 σ u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ y ∈ K, ‖u n y‖ ≤ C * σ n := by
  choose! r hr C hC hrC using h
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x hx => hC x (ht x hx), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hrC x (ht x hx)] with n hn y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
  refine (hn x hx y hxy).trans ?_
  have := hσ n
  gcongr
  exact Finset.single_le_sum (f := C) (fun x hx => hC x (ht x hx)) hx

lemma xi_eq {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) :
    PP B j (GG B j x) / PP B j x * (1 + deriv (uu B j) x) ^ 2 = 1 + xi B j x := by
  rw [xi, deriv_uu]; ring

/-- the quantities near `x₀` are under control -/
lemma Loc.basic (H : Stat 𝒰 B j S η C₀) {x₀ : ℂ} {s m Lam : ℝ} (D : Loc 𝒰 B j S M q x₀ s m Lam) (hM : ∀ n, 1 ≤ M n) :
    ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (9 * s), GG (B n) (j n) x ∈ ball x₀ (10 * s) ∧ PP (B n) (j n) x ≠ 0 ∧
      DifferentiableAt ℂ (xi (B n) (j n)) x ∧ ‖deriv (uu (B n) (j n)) x‖ ≤ 1 / 20 ∧
      ‖PP (B n) (j n) (GG (B n) (j n) x) / PP (B n) (j n) x - 1‖ ≤ Lam * ‖uu (B n) (j n) x‖ ∧ ‖xi (B n) (j n) x‖ ≤ 1 / 4 := by
  have hs := D.s_pos
  set ε := min s (1 / 20)
  have hε : 0 < ε := by positivity
  filter_upwards [H.small (‖x₀‖ + 9 * s) hε, D.low, D.lip] with n h1 h2 h3 x hx
  have hxn : ‖x‖ ≤ ‖x₀‖ + 9 * s := by
    rw [mem_ball, dist_eq_norm] at hx; have := norm_sub_norm_le x x₀; linarith
  obtain ⟨h4, h5⟩ := h1 x hxn
  have hu1 : ‖uu (B n) (j n) x‖ ≤ s := h4.trans (min_le_left _ _)
  have hx10 : x ∈ ball x₀ (10 * s) := ball_subset_ball (by linarith) hx
  have hGm : GG (B n) (j n) x ∈ ball x₀ (10 * s) := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub (GG (B n) (j n) x) x x₀
    have h6 : ‖GG (B n) (j n) x - x‖ ≤ s := hu1
    linarith
  have hP : PP (B n) (j n) x ≠ 0 := fun h => by
    have := (h2 x hx10).2; rw [h, norm_zero] at this
    have := mul_pos D.m_pos (one_pos.trans_le (hM n)); linarith
  have h7 : ‖PP (B n) (j n) (GG (B n) (j n) x) / PP (B n) (j n) x - 1‖ ≤ Lam * ‖uu (B n) (j n) x‖ := h3 x hx10 _ hGm
  have h8 : ‖deriv (uu (B n) (j n)) x‖ ≤ 1 / 20 := h5.trans (min_le_right _ _)
  refine ⟨hGm, hP, ?_, h8, h7, ?_⟩
  · have d1 := PP_differentiableAt (H.ell_ne n) (h2 x hx10).1
    have d2 := PP_differentiableAt (H.ell_ne n) (h2 _ hGm).1
    have d3 : DifferentiableAt ℂ (deriv (GG (B n) (j n))) x :=
      ((differentiable_GG (B n) (j := j n)).contDiff (n := 2)).differentiable_deriv_two x
    exact (((DifferentiableAt.comp x d2 (differentiable_GG (B n) x)).mul (d3.pow 2)).div d1 hP).sub_const 1
  · have h9 := (eq_uu (xi_eq (B n) (j n) x) h7 (h8.trans (by norm_num))).2
    have h10 : Lam * ‖uu (B n) (j n) x‖ ≤ 1 / 20 := by
      calc _ ≤ Lam * s := by have := D.Lam_nonneg; gcongr
        _ = s * Lam := mul_comm _ _
        _ ≤ _ := D.sLam
    linarith

/-- **The displacement is `O(σ)`, local step.** -/
lemma Loc.step (H : Stat 𝒰 B j S η C₀) (hM : ∀ n, 1 ≤ M n) {x₀ : ℂ} {s m Lam : ℝ} (D : Loc 𝒰 B j S M q x₀ s m Lam)
    {σ : ℕ → ℝ} (hσ : ∀ n, ‖(B n).mult - 1‖ ≤ σ n) {y : ℂ} (hy : y ∈ ball x₀ s)
    (hO : OO 𝒰 σ (fun n => uu (B n) (j n)) y) : OO 𝒰 σ (fun n => uu (B n) (j n)) x₀ := by
  have hs := D.s_pos
  have hm := D.m_pos
  have hL := D.Lam_nonneg
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (norm_nonneg _).trans (hσ n)
  obtain ⟨r, hr, C, hC, hO⟩ := hO
  obtain ⟨d, hd, hdS⟩ := D.dist
  have hy' : ‖y - x₀‖ < s := by rwa [mem_ball, dist_eq_norm] at hy
  have hsub : ∀ t ≤ 9, ball y ((t - 1) * s) ⊆ ball x₀ (t * s) := fun t _ z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x₀; linarith
  set R := ‖x₀‖ + 10 * s
  have hR : 0 ≤ R := by positivity
  have hVr : ball x₀ (10 * s) ⊆ closedBall 0 R := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x x₀; linarith
  set r' := r / 2
  have hr' : 0 < r' := by positivity
  set C₁ := 3 * (C / r') + 2 * (Lam * C)
  have hC1 : 0 ≤ C₁ := by positivity
  set C₂ := 6 * C₁ + cnt S R * (2 * π) / m / (2 * s) ^ 2
  have hC2 : 0 ≤ C₂ := by positivity
  refine ⟨s / 2, by positivity, 2 * C + 3 * s * C₂, by positivity, ?_⟩
  filter_upwards [hO, D.basic H hM, D.low, H.mass isOpen_ball hR hd hVr hdS] with n h1 h2 h3 ⟨G, g1, g2, g3⟩
  have hyb : ∀ t : ℝ, 0 ≤ t → t ≤ 8 → ball y (t * s) ⊆ ball x₀ (9 * s) := fun t ht ht' z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x₀; nlinarith
  have hyy : y ∈ ball x₀ (9 * s) := by rw [mem_ball, dist_eq_norm]; linarith
  have duu := differentiable_uu (B n) (j n)
  -- at `y`
  have hu0 : ‖uu (B n) (j n) y‖ ≤ C * σ n := h1 y (mem_ball_self hr)
  have hu1 : ‖deriv (uu (B n) (j n)) y‖ ≤ C / r' * σ n := by
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := y) (f := uu (B n) (j n)) (C := C * σ n) hr'
      duu.diffContOnCl fun z hz => h1 z (by rw [mem_sphere] at hz; rw [mem_ball, hz]; simp only [r']; linarith)
    refine this.trans (le_of_eq (by ring))
  have hxi : ‖xi (B n) (j n) y‖ ≤ C₁ * σ n := by
    obtain ⟨-, -, -, a1, a2, -⟩ := h2 y hyy
    refine (eq_uu (xi_eq (B n) (j n) y) a2 (a1.trans (by norm_num))).2.trans ?_
    have : Lam * ‖uu (B n) (j n) y‖ ≤ Lam * (C * σ n) := by gcongr
    calc _ ≤ 3 * (C / r' * σ n) + 2 * (Lam * (C * σ n)) := by linarith
      _ = _ := by ring
  -- Harnack
  have hM0 : 0 < M n := one_pos.trans_le (hM n)
  have hsub4 : ball y (2 * (2 * s)) ⊆ ball x₀ (10 * s) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x₀; linarith
  have hH := harnack (g := xi (B n) (j n)) (x := y) (s := 2 * s) (t := cnt S R * (2 * π) / m * σ n) (by positivity)
    (fun z hz => (h2 z (hyb 6 (by norm_num) (by norm_num) (by convert hz using 2; ring))).2.2.1.differentiableWithinAt)
    (fun z hz => (h2 z (hyb 4 (by norm_num) (by norm_num) (by convert hz using 2; ring))).2.2.2.2.2)
    (G := fun z => G z / m) ((g1.mono_set hsub4).div_const m) (by have := hσ0 n; positivity) (by
      rw [MeasureTheory.integral_div, div_mul_eq_mul_div]
      gcongr
      have a1 : ∫ z in ball y (2 * (2 * s)), G z ≤ ∫ z in ball x₀ (10 * s), G z := by
        refine MeasureTheory.setIntegral_mono_set g1 ?_ (Eventually.of_forall hsub4)
        exact (MeasureTheory.ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (g3 z hz).1)
      refine a1.trans (g2.trans ?_)
      calc _ = cnt S R * (2 * π) * ‖(B n).mult - 1‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hσ n) (by positivity)) (by
      intro z hz
      have hz9 := hyb 4 (by norm_num) (by norm_num) (by convert hz using 2; ring)
      obtain ⟨-, hP, -⟩ := h2 z hz9
      obtain ⟨hG0, hGz⟩ := g3 z (hsub4 hz)
      have a1 := hGz 0 (p n) (Nat.zero_le _) le_rfl
      rw [AA_zero, AA_p (H.m0 n) (H.ell_ne n)] at a1
      have a2 : PP (B n) (j n) (GG (B n) (j n) z) * deriv (GG (B n) (j n)) z ^ 2 = PP (B n) (j n) z * (1 + xi (B n) (j n) z) := by
        rw [xi]; field_simp; ring
      rw [a2, show PP (B n) (j n) z * (1 + xi (B n) (j n) z) - PP (B n) (j n) z = PP (B n) (j n) z * xi (B n) (j n) z by ring,
        norm_mul, norm_mul] at a1
      have a3 := norm_one_add_le (xi (B n) (j n) z)
      have a4 := (h3 z (hsub4 hz)).2
      have a5 : m ≤ ‖PP (B n) (j n) z‖ := le_trans (by have := hM n; nlinarith) a4
      have a6 : 0 ≤ ‖xi (B n) (j n) z‖ + 1 - ‖1 + xi (B n) (j n) z‖ := by
        have := norm_add_le 1 (xi (B n) (j n) z); rw [norm_one] at this; linarith
      rw [le_div_iff₀ hm]
      have a7 : (‖xi (B n) (j n) z‖ + 1 - ‖1 + xi (B n) (j n) z‖) * m ≤ G z := by
        calc _ ≤ (‖xi (B n) (j n) z‖ + 1 - ‖1 + xi (B n) (j n) z‖) * ‖PP (B n) (j n) z‖ := by gcongr
          _ ≤ G z := by linarith
      exact (mul_le_mul_of_nonneg_right (by linarith) hm.le).trans a7)
  have hX : ∀ z ∈ ball y (2 * s), ‖xi (B n) (j n) z‖ ≤ C₂ * σ n := fun z hz => by
    refine (hH z hz).trans ?_
    calc _ ≤ 6 * (C₁ * σ n) + cnt S R * (2 * π) / m * σ n / (2 * s) ^ 2 := by gcongr
      _ = _ := by simp only [C₂]; ring
  -- the differential equation
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall y (3 / 2 * s)).exists_isMaxOn ⟨y, mem_closedBall_self (by positivity)⟩
    duu.continuous.norm.continuousOn
  set A := ‖uu (B n) (j n) z₁‖
  have hA : ∀ z ∈ closedBall y (3 / 2 * s), ‖uu (B n) (j n) z‖ ≤ A := fun z hz => hmax hz
  have hder : ∀ z ∈ closedBall y (3 / 2 * s), ‖deriv (uu (B n) (j n)) z‖ ≤ C₂ * σ n + 2 * (Lam * A) := fun z hz => by
    have hz2 : z ∈ ball y (2 * s) := closedBall_subset_ball (by linarith) hz
    obtain ⟨-, -, -, a1, a2, -⟩ := h2 z (hyb 2 (by norm_num) (by norm_num) hz2)
    have := (eq_uu (xi_eq (B n) (j n) z) a2 (a1.trans (by norm_num))).1
    have b1 := hX z hz2
    have b2 : Lam * ‖uu (B n) (j n) z‖ ≤ Lam * A := by gcongr; exact hA z hz
    linarith
  have hmv := (convex_closedBall y (3 / 2 * s)).norm_image_sub_le_of_norm_deriv_le (f := uu (B n) (j n))
    (fun z _ => duu z) hder (mem_closedBall_self (by positivity)) hz₁
  have hA2 : A ≤ 2 * C * σ n + 3 * s * C₂ * σ n := by
    have b1 : ‖z₁ - y‖ ≤ 3 / 2 * s := by rwa [mem_closedBall, dist_eq_norm] at hz₁
    have b2 := norm_sub_norm_le (uu (B n) (j n) z₁) (uu (B n) (j n) y)
    have b3 : 0 ≤ C₂ * σ n + 2 * (Lam * A) := by have := hσ0 n; have := norm_nonneg (uu (B n) (j n) z₁); positivity
    have b4 : (C₂ * σ n + 2 * (Lam * A)) * ‖z₁ - y‖ ≤ (C₂ * σ n + 2 * (Lam * A)) * (3 / 2 * s) := by gcongr
    have b5 : s * Lam * A ≤ 1 / 20 * A := by have := D.sLam; have := norm_nonneg (uu (B n) (j n) z₁); gcongr
    have b6 : 0 ≤ C * σ n := mul_nonneg hC (hσ0 n)
    have b7 : 0 ≤ s * C₂ * σ n := mul_nonneg (by positivity) (hσ0 n)
    have b8 : A ≤ C * σ n + (C₂ * σ n + 2 * (Lam * A)) * (3 / 2 * s) := by
      have : ‖uu (B n) (j n) z₁‖ = A := rfl
      rw [this] at b2; linarith [hmv.trans b4]
    have b9 : (C₂ * σ n + 2 * (Lam * A)) * (3 / 2 * s) = 3 / 2 * (s * C₂ * σ n) + 3 * (s * Lam * A) := by ring
    have b10 : 2 * C * σ n + 3 * s * C₂ * σ n = 2 * (C * σ n) + 3 * (s * C₂ * σ n) := by ring
    rw [b9] at b8; rw [b10]; linarith
  intro z hz
  refine (hA z ?_).trans (hA2.trans (le_of_eq (by ring)))
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_closedBall, dist_eq_norm]
  have := norm_sub_le_norm_sub_add_norm_sub z x₀ y
  rw [norm_sub_rev x₀ y] at this; linarith

end disp

section glob
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

lemma PartC.countable (h : PartC (𝒰 : Filter ℕ) B j S η) : S.Countable := by
  have : S = ⋃ n : ℕ, S ∩ closedBall 0 n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [this]
  exact countable_iUnion fun n => (h.fin n).countable

lemma compl_preconnected {T : Set ℂ} (hT : T.Countable) : IsPreconnected Tᶜ :=
  (hT.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

/-- the zeros of the limit differential, with the limit set, are countable -/
lemma Nrm.countable (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) : (S ∪ {x | x ∉ S ∧ q x = 0}).Countable := by
  refine H.partC.countable.union ?_
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have han : AnalyticOnNhd ℂ q Sᶜ := L.diff.analyticOnNhd ho
  have hne : ¬ ∀ x ∈ Sᶜ, q x = 0 := by
    intro h0
    obtain ⟨h, h1, h2, h3⟩ := L.germ
    refine h3 ?_
    have hS : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ Sᶜ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with x hx hx' hxS
      have := H.partC.sep x hxS 0 H.partC.zero hx'
      rw [mem_ball, dist_eq_norm] at hx; linarith
    have h4 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = 0 := by
      filter_upwards [h2, hS] with x a1 a2; rw [a1, h0 x a2, mul_zero]
    exact (h1.frequently_zero_iff_eventually_zero).1 h4.frequently
  refine IsLindelof.countable_of_isDiscrete (HereditarilyLindelofSpace.isLindelof _) (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  rcases (han x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (compl_preconnected H.partC.countable) hx.1 h) hne
  · rw [← disjoint_iff, disjoint_principal_right]
    filter_upwards [h] with y hy hy'
    exact hy hy'.2

/-- circles of small radius avoid a countable set -/
lemma exists_circle {T : Set ℂ} (hT : T.Countable) (x : ℂ) {r : ℝ} (hr : 0 < r) : ∃ s ∈ Ioo 0 r, sphere x s ⊆ Tᶜ := by
  have h1 : ((fun y => dist y x) '' T).Countable := hT.image _
  obtain ⟨s, hs, hs'⟩ := (h1.dense_compl ℝ).inter_open_nonempty (Ioo 0 r) isOpen_Ioo (nonempty_Ioo.2 hr)
  exact ⟨s, hs, fun y hy hyT => hs' ⟨y, hyT, hy⟩⟩

lemma exists_not_mem {T : Set ℂ} (hT : T.Countable) (x : ℂ) {r : ℝ} (hr : 0 < r) : ∃ y ∈ ball x r, y ∉ T := by
  obtain ⟨s, hs, h⟩ := exists_circle hT x hr
  have : circleMap x s 0 ∈ sphere x s := circleMap_mem_sphere _ hs.1.le _
  exact ⟨_, by rw [mem_ball, mem_sphere.1 this]; exact hs.2, h this⟩

/-- **The displacement is `O(σ)` everywhere**, if this holds near one point. -/
lemma OO.everywhere (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {σ : ℕ → ℝ} (hσ : ∀ n, ‖(B n).mult - 1‖ ≤ σ n) {y : ℂ}
    (hO : OO 𝒰 σ (fun n => uu (B n) (j n)) y) (x : ℂ) : OO 𝒰 σ (fun n => uu (B n) (j n)) x := by
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (norm_nonneg _).trans (hσ n)
  set T := S ∪ {x | x ∉ S ∧ q x = 0}
  have hT := L.countable H
  set W := {x | OO 𝒰 σ (fun n => uu (B n) (j n)) x}
  have hW : IsOpen W := isOpen_OO _ _
  have hTW : Tᶜ ⊆ W := by
    refine (compl_preconnected hT).subset_of_closure_inter_subset hW ?_ ?_
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hW y hO
      obtain ⟨z, hz, hz'⟩ := exists_not_mem hT y hr
      exact ⟨z, hz', h hz⟩
    · rintro x₀ ⟨hx, hx'⟩
      have h1 : x₀ ∉ S := fun h => hx' (Or.inl h)
      obtain ⟨s, m, Lam, D⟩ := exists_loc H L h1 fun h => hx' (Or.inr ⟨h1, h⟩)
      obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.1 hx s D.s_pos
      exact D.step H L.one_le hσ (by rwa [mem_ball, dist_comm]) hz
  obtain ⟨s, hs, hsT⟩ := exists_circle hT x one_pos
  obtain ⟨C, hC, h⟩ := OO.compact hσ0 (isCompact_sphere x s) fun z hz => hTW (hsT hz)
  refine ⟨s, hs.1, C, hC, h.mono fun n hn z hz => ?_⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (differentiable_uu (B n) (j n)).diffContOnCl
    (fun w hw => hn w (by rwa [frontier_ball _ hs.1.ne'] at hw)) (subset_closure hz)

/-- **The variation of the differential under the return**, divided by a gauge. -/
lemma lim_diff (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : Tendsto τ 𝒰 (𝓝 0)) (hτ0 : ∀ᶠ n in 𝒰, τ n ≠ 0)
    {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hu : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => (PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1) (j z.1)) z.2 ^ 2 -
      PP (B z.1) (j z.1) z.2) / (τ z.1 * M z.1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (2 * deriv v a * q a + v a * deriv q a)) := by
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have hM : ∀ n, (M n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (one_pos.trans_le (L.one_le n)).ne'
  -- the convergences
  have c1 := tlu_tendsto isOpen_univ hu hv.continuous.continuousOn (mem_univ a)
  have hdu : ∀ n, DifferentiableOn ℂ (fun x => uu (B n) (j n) x / τ n) univ := fun n =>
    ((differentiable_uu _ _).div_const _).differentiableOn
  have c2 := tlu_tendsto isOpen_univ (hu.deriv (Eventually.of_forall hdu) isOpen_univ)
    (hv.contDiff (n := 1)).continuous_deriv_one.continuousOn (mem_univ a)
  have c2' : Tendsto (fun z : ℕ × ℂ => deriv (uu (B z.1) (j z.1)) z.2 / τ z.1) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (deriv v a)) := by
    refine c2.congr fun z => ?_
    simp only [Function.comp_apply]; exact deriv_div_const _
  have ht : Tendsto (fun z : ℕ × ℂ => τ z.1) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := hτ.comp tendsto_fst
  have ht0 : ∀ᶠ z : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, τ z.1 ≠ 0 := tendsto_fst.eventually hτ0
  have c3 : Tendsto (fun z : ℕ × ℂ => uu (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := c1.mul ht; rw [mul_zero] at this
    exact this.congr' (ht0.mono fun z hz => div_mul_cancel₀ _ hz)
  have c4 : Tendsto (fun z : ℕ × ℂ => deriv (uu (B z.1) (j z.1)) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := c2'.mul ht; rw [mul_zero] at this
    exact this.congr' (ht0.mono fun z hz => div_mul_cancel₀ _ hz)
  have c5 : Tendsto (fun z : ℕ × ℂ => GG (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 a) := by
    have := c3.add tendsto_snd; rw [zero_add] at this
    exact this.congr fun z => by simp [uu]
  have c6 := tlu_tendsto ho L.conv L.diff.continuousOn ha
  -- the difference quotient
  have hdist : ∃ r > 0, ball a r ⊆ Sᶜ := Metric.isOpen_iff.1 ho a ha
  obtain ⟨r, hr, hrS⟩ := hdist
  have hfar := H.far (V := ball a (r / 2)) (r := ‖a‖ + r / 2) (d := r / 2) (by positivity) (fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x a; linarith) (fun x hx s hs => by
    by_contra hlt; push Not at hlt
    refine hrS (show s ∈ ball a r from ?_) hs
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub s x a; rw [norm_sub_rev s x] at this; linarith)
  have hdF : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (fun x => PP (B n) (j n) x / M n) (ball a (r / 2)) := by
    filter_upwards [hfar] with n hn x hx
    exact ((PP_differentiableAt (H.ell_ne n) fun h => by
      have := hn x hx x h; rw [sub_self, norm_zero] at this; linarith).div_const _).differentiableWithinAt
  have hsub2 : ball a (r / 2) ⊆ Sᶜ := (ball_subset_ball (by linarith)).trans hrS
  have hdc := (L.conv.mono hsub2).deriv hdF isOpen_ball
  have hq' : ContinuousOn (deriv q) (ball a (r / 2)) :=
    ((L.diff.mono hsub2).deriv isOpen_ball).continuousOn
  have c7 := tlu_tendsto isOpen_ball hdc hq' (mem_ball_self (by positivity : 0 < r / 2))
  have c8 : Tendsto (fun z : ℕ × ℂ => (PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) / M z.1 - PP (B z.1) (j z.1) z.2 / M z.1) / τ z.1 -
      deriv q a * (uu (B z.1) (j z.1) z.2 / τ z.1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := ‖v a‖ + 1
    have hK : 0 < K := by positivity
    obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 c7 (ε / (2 * K)) (by positivity))
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds a (by positivity : 0 < r / 2)))
    have e1 : ∀ᶠ z : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, z.2 ∈ ball a s := tendsto_snd.eventually (ball_mem_nhds a hs)
    have e2 : ∀ᶠ z : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, ‖uu (B z.1) (j z.1) z.2 / τ z.1‖ < K :=
      c1.norm.eventually (gt_mem_nhds (by simp only [K]; linarith))
    filter_upwards [tendsto_fst.eventually h1, tendsto_fst.eventually hdF, e1, c5.eventually (ball_mem_nhds a hs), e2, ht0]
      with ⟨n, x⟩ a1 a2 a3 a4 a5 a6
    simp only at a1 a2 a3 a4 a5 a6
    set F : ℂ → ℂ := fun x => PP (B n) (j n) x / M n
    have b1 : ∀ w ∈ ball a s, HasDerivAt (fun w => F w - deriv q a * w) (deriv F w - deriv q a) w := fun w hw => by
      have := (a2.differentiableAt (isOpen_ball.mem_nhds (hs' hw).2)).hasDerivAt
      simpa using this.fun_sub ((hasDerivAt_id' w).const_mul (deriv q a))
    have b2 := (convex_ball a s).norm_image_sub_le_of_norm_deriv_le (C := ε / (2 * K)) (fun w hw => (b1 w hw).differentiableAt)
      (fun w hw => by
        rw [(b1 w hw).deriv, ← dist_eq_norm]
        exact (h12 a1 (hs' hw).1).le) a3 a4
    have e : (F (GG (B n) (j n) x) - F x) / τ n - deriv q a * (uu (B n) (j n) x / τ n) =
        (F (GG (B n) (j n) x) - deriv q a * GG (B n) (j n) x - (F x - deriv q a * x)) / τ n := by
      simp only [uu]; ring
    rw [dist_zero_right]
    show ‖(F (GG (B n) (j n) x) - F x) / τ n - deriv q a * (uu (B n) (j n) x / τ n)‖ < ε
    rw [e, norm_div]
    calc _ ≤ ε / (2 * K) * ‖GG (B n) (j n) x - x‖ / ‖τ n‖ := by gcongr
      _ = ε / (2 * K) * ‖uu (B n) (j n) x / τ n‖ := by rw [norm_div]; simp only [uu]; ring
      _ ≤ ε / (2 * K) * K := by gcongr
      _ < ε := by field_simp; linarith
  have c9 : Tendsto (fun z : ℕ × ℂ => ((PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) / M z.1 - PP (B z.1) (j z.1) z.2 / M z.1) / τ z.1 -
      deriv q a * (uu (B z.1) (j z.1) z.2 / τ z.1) + deriv q a * (uu (B z.1) (j z.1) z.2 / τ z.1)) * (1 + deriv (uu (B z.1) (j z.1)) z.2) ^ 2 +
      PP (B z.1) (j z.1) z.2 / M z.1 * (deriv (uu (B z.1) (j z.1)) z.2 / τ z.1) * (2 + deriv (uu (B z.1) (j z.1)) z.2))
      ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 ((0 + deriv q a * v a) * (1 + 0) ^ 2 + q a * deriv v a * (2 + 0))) :=
    ((c8.add (c1.const_mul _)).mul ((c4.const_add 1).pow 2)).add ((c6.mul c2').mul (c4.const_add 2))
  have e : 2 * deriv v a * q a + v a * deriv q a = (0 + deriv q a * v a) * (1 + 0) ^ 2 + q a * deriv v a * (2 + 0) := by ring
  rw [e]
  refine c9.congr' (ht0.mono fun z hz => ?_)
  rw [deriv_uu]
  have := hM z.1
  field_simp
  ring

/-- a limit of `u / τ` exists as soon as `u = O(τ)` near one point -/
lemma exists_limit (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : ∀ n, ‖(B n).mult - 1‖ ≤ ‖τ n‖) {y : ℂ}
    (hO : OO 𝒰 (fun n => ‖τ n‖) (fun n => uu (B n) (j n)) y) :
    ∃ v : ℂ → ℂ, Differentiable ℂ v ∧ TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ := by
  have hτ0 : ∀ n, 0 < ‖τ n‖ := fun n => (norm_pos_iff.2 (sub_ne_zero.2 (H.m1 n))).trans_le (hτ n)
  obtain ⟨v, hv, h⟩ := montel (𝒰 := 𝒰) isOpen_univ (F := fun n x => uu (B n) (j n) x / τ n) fun x _ => by
    obtain ⟨r, hr, C, hC, h⟩ := hO.everywhere H L hτ x
    refine ⟨r, hr, C, h.mono fun n hn => ⟨((differentiable_uu _ _).div_const _).differentiableOn, fun w hw => ?_⟩⟩
    rw [norm_div, div_le_iff₀ (hτ0 n)]; exact hn w hw
  exact ⟨v, differentiableOn_univ.1 hv, h⟩

end glob

lemma sq_norm_add (a b : ℂ) (r : ℝ) : ‖a + (r : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * r * (b * conj a).re + r ^ 2 * ‖b‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, add_re, add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `2 v' q + v q'` -/
noncomputable def SS (v q : ℂ → ℂ) (x : ℂ) : ℂ := 2 * deriv v x * q x + v x * deriv q x

/-- The density `E` of A.3 for the value `s` of `S` and the value `q` of the differential. -/
noncomputable def Ed (θ s q : ℂ) : ℝ := ‖s‖ - (θ * s * conj q).re / ‖q‖

lemma Ed_nonneg {θ : ℂ} (hθ : ‖θ‖ = 1) (s q : ℂ) : 0 ≤ Ed θ s q := by
  rw [Ed, sub_nonneg]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [div_le_iff₀ (norm_pos_iff.2 hq)]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, hθ, one_mul, RCLike.norm_conj]

/-- `E = 0` means that `θ s / q` is real -/
lemma real_of_Ed {θ s q : ℂ} (hθ : ‖θ‖ = 1) (hq : q ≠ 0) (h : Ed θ s q ≤ 0) : (θ * (s / q)).im = 0 := by
  have hq' := norm_pos_iff.2 hq
  have h1 : ‖s‖ * ‖q‖ ≤ (θ * s * conj q).re := by
    rw [Ed, sub_nonpos, le_div_iff₀ hq'] at h; exact h
  have h2 : ‖θ * s * conj q‖ = ‖s‖ * ‖q‖ := by rw [norm_mul, norm_mul, hθ, one_mul, RCLike.norm_conj]
  have h3 : (θ * s * conj q).im = 0 := by
    rw [← h2] at h1
    exact ((Complex.abs_re_eq_norm).1 (le_antisymm (abs_re_le_norm _) (h1.trans (le_abs_self _))))
  have e : θ * (s / q) = θ * s * conj q / ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    have : ((‖q‖ ^ 2 : ℝ) : ℂ) = q * conj q := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]
    have hc : conj q ≠ 0 := (map_ne_zero _).2 hq
    field_simp
  rw [e, Complex.div_ofReal_im, h3, zero_div]

/-- the logarithmic derivative times `x` -/
lemma order_lemma {q h v : ℂ → ℂ} {κ : ℂ} (hh : AnalyticAt ℂ h 0) (hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x)
    (hne : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0) (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0)
    (hS : ∀ᶠ x in 𝓝[≠] (0 : ℂ), SS v q x = κ * q x) : ∃ k : ℕ, κ = k * deriv v 0 := by
  obtain ⟨k, g, hg, hg0, he⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  refine ⟨k, ?_⟩
  have he' : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ^ k * g x = x ^ 2 * q x := by
    filter_upwards [hq, he.filter_mono nhdsWithin_le_nhds] with x h1 h2
    rw [← h1, h2, sub_zero, smul_eq_mul]
  -- the derivative
  have hd : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x * deriv q x * g x = q x * ((k - 2) * g x + x * deriv g x) := by
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ᶠ y in 𝓝 x, y ^ k * g y = y ^ 2 * q y := by
      have := eventually_eventually_nhdsWithin.2 he'
      filter_upwards [this, self_mem_nhdsWithin] with x h1 h2
      rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds h2)] at h1
    filter_upwards [h1, he', hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3 h4
    have h4 : x ≠ 0 := h4
    have e1 : q =ᶠ[𝓝 x] fun y => y ^ k * g y / y ^ 2 := by
      filter_upwards [h1, isOpen_compl_singleton.mem_nhds h4] with y a1 a2
      have a2 : y ≠ 0 := a2
      rw [a1]; field_simp
    have e2 : HasDerivAt (fun y => y ^ k * g y / y ^ 2) _ x :=
      (((hasDerivAt_pow k x).mul h3.differentiableAt.hasDerivAt).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 h4))
    have e3 : q x = x ^ k * g x / x ^ 2 := e1.self_of_nhds
    have e4 : ((fun y : ℂ => y ^ k) * g) x = x ^ k * g x := rfl
    rw [e1.deriv_eq, e2.deriv, e3, e4]
    rcases k with _ | k
    · field_simp; push_cast; ring
    · rw [Nat.add_sub_cancel]; field_simp; push_cast; ring
  have hgne : ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x ≠ 0 := (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
  have hslope : Tendsto (fun x => v x / x) (𝓝[≠] 0) (𝓝 (deriv v 0)) := by
    have := hv.differentiableAt.hasDerivAt.tendsto_slope
    refine this.congr fun x => ?_
    rw [slope_def_field, hv0, sub_zero, sub_zero]
  have hlim : Tendsto (fun x => 2 * deriv v x + v x / x * ((k - 2) + x * deriv g x / g x)) (𝓝[≠] 0)
      (𝓝 (2 * deriv v 0 + deriv v 0 * ((k - 2) + 0 * deriv g 0 / g 0))) := by
    refine Tendsto.add ?_ (hslope.mul (tendsto_const_nhds.add ?_))
    · exact (hv.deriv.continuousAt.tendsto.const_mul 2).mono_left nhdsWithin_le_nhds
    · exact ((continuousAt_id.mul hg.deriv.continuousAt).div hg.continuousAt hg0).tendsto.mono_left nhdsWithin_le_nhds
  have hκ : ∀ᶠ x in 𝓝[≠] (0 : ℂ), 2 * deriv v x + v x / x * ((k - 2) + x * deriv g x / g x) = κ := by
    filter_upwards [hS, hd, hgne, he', self_mem_nhdsWithin] with x h1 h2 h3 h4 h5
    have h5 : x ≠ 0 := h5
    have h6 : q x ≠ 0 := fun h => by
      rw [h, mul_zero] at h4; exact mul_ne_zero (pow_ne_zero k h5) h3 h4
    rw [SS] at h1
    have h7 : deriv q x = q x * ((k - 2) * g x + x * deriv g x) / (x * g x) := by
      field_simp; linear_combination h2
    rw [h7] at h1
    have h8 : (2 * deriv v x + v x / x * ((k - 2) + x * deriv g x / g x)) * q x = κ * q x := by
      rw [← h1]; field_simp
    exact mul_right_cancel₀ h6 h8
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hκ.mono fun x hx => hx.symm))
  rw [← this]; ring

section glob2
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

/-- the defect of the pullback under the return -/
noncomputable def dfc {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℝ :=
  ‖PP B j (GG B j x) * deriv (GG B j) x ^ 2 - PP B j x‖ + ‖PP B j x‖ - ‖PP B j (GG B j x) * deriv (GG B j) x ^ 2‖

/-- The defects divided by the gauge converge to the density `E`. -/
lemma defect_tendsto (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : Tendsto τ 𝒰 (𝓝 0)) (hτ0 : ∀ n, τ n ≠ 0)
    {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hu : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ) {θ : ℂ}
    (hθ : Tendsto (fun n => τ n / ‖τ n‖) 𝒰 (𝓝 θ)) {a : ℂ} (ha : a ∉ S) (hqa : q a ≠ 0) :
    Tendsto (fun z : ℕ × ℂ => dfc (B z.1) (j z.1) z.2 / (‖τ z.1‖ * M z.1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (Ed θ (SS v q a) (q a))) := by
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have hMp : ∀ n, 0 < M n := fun n => one_pos.trans_le (L.one_le n)
  have c1 := lim_diff H L hτ (Eventually.of_forall hτ0) hv hu ha
  have c2 := tlu_tendsto ho L.conv L.diff.continuousOn ha
  have c3 : Tendsto (fun z : ℕ × ℂ => (‖τ z.1‖ : ℝ)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := hτ.norm.comp (tendsto_fst (g := 𝓝 a)); rw [norm_zero] at this; exact this
  have c4 : Tendsto (fun z : ℕ × ℂ => τ z.1 / ‖τ z.1‖) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 θ) := hθ.comp tendsto_fst
  have c3' : Tendsto (fun z : ℕ × ℂ => ((‖τ z.1‖ : ℝ) : ℂ)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp c3; rw [Complex.ofReal_zero] at this; exact this
  -- `(|q + τ s| - |q|) / |τ| = (2 Re (θ s conj q) + |τ| |s|²) / (|q + τ s| + |q|)`
  set s : ℕ × ℂ → ℂ := fun z => (PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1) (j z.1)) z.2 ^ 2 -
      PP (B z.1) (j z.1) z.2) / (τ z.1 * M z.1)
  set P : ℕ × ℂ → ℂ := fun z => PP (B z.1) (j z.1) z.2 / M z.1
  set t : ℕ × ℂ → ℂ := fun z => τ z.1 / ‖τ z.1‖
  have c5 : Tendsto (fun z => ‖s z‖ - (2 * (t z * s z * conj (P z)).re + ‖τ z.1‖ * ‖s z‖ ^ 2) /
      (‖P z + (‖τ z.1‖ : ℝ) * (t z * s z)‖ + ‖P z‖)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
      (𝓝 (‖SS v q a‖ - (2 * (θ * SS v q a * conj (q a)).re + 0 * ‖SS v q a‖ ^ 2) / (‖q a + 0 * (θ * SS v q a)‖ + ‖q a‖))) := by
    refine c1.norm.sub (Tendsto.div ?_ ?_ ?_)
    · refine Tendsto.add ?_ (c3.mul (c1.norm.pow 2))
      exact ((Complex.continuous_re.tendsto _).comp ((c4.mul c1).mul ((Complex.continuous_conj.tendsto _).comp c2))).const_mul 2
    · exact (c2.add (c3'.mul (c4.mul c1))).norm.add c2.norm
    · have := norm_pos_iff.2 hqa
      rw [zero_mul, add_zero]; positivity
  have e : Ed θ (SS v q a) (q a) = ‖SS v q a‖ - (2 * (θ * SS v q a * conj (q a)).re + 0 * ‖SS v q a‖ ^ 2) /
      (‖q a + 0 * (θ * SS v q a)‖ + ‖q a‖) := by
    have := norm_pos_iff.2 hqa
    rw [Ed, zero_mul, zero_mul, add_zero, add_zero]
    congr 1; field_simp; ring
  rw [e]
  refine c5.congr' ?_
  filter_upwards [c2.eventually_ne hqa] with z hz
  have hz : P z ≠ 0 := hz
  have hT : 0 < ‖τ z.1‖ := norm_pos_iff.2 (hτ0 _)
  have hT' : ((‖τ z.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have hM' : (M z.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hMp _).ne'
  have hτz := hτ0 z.1
  set A := PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1) (j z.1)) z.2 ^ 2 with hA
  have e1 : PP (B z.1) (j z.1) z.2 = M z.1 * P z := by simp only [P]; field_simp
  have e2 : A - PP (B z.1) (j z.1) z.2 = M z.1 * (τ z.1 * s z) := by simp only [s]; field_simp; rw [hA]
  have e3 : τ z.1 * s z = ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z) := by simp only [t]; field_simp
  have e4 : A = M z.1 * (P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)) := by rw [mul_add, ← e3, ← e2, ← e1]; ring
  have nM : ‖(M z.1 : ℂ)‖ = M z.1 := by rw [Complex.norm_real, Real.norm_of_nonneg (hMp _).le]
  have ht1 : ‖t z‖ = 1 := by simp only [t]; rw [norm_div, Complex.norm_real, norm_norm, div_self hT.ne']
  have e5 : dfc (B z.1) (j z.1) z.2 / (‖τ z.1‖ * M z.1) = ‖s z‖ - (‖P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)‖ - ‖P z‖) / ‖τ z.1‖ := by
    rw [dfc, ← hA, e2, e4, e1, norm_mul, norm_mul, norm_mul, norm_mul, nM]
    have := hMp z.1
    field_simp; ring
  rw [e5]
  congr 1
  have hden : 0 < ‖P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)‖ + ‖P z‖ := by have := norm_pos_iff.2 hz; positivity
  rw [div_eq_div_iff hden.ne' hT.ne']
  have e6 : ‖P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)‖ ^ 2 = ‖P z‖ ^ 2 + 2 * ‖τ z.1‖ * (t z * s z * conj (P z)).re + ‖τ z.1‖ ^ 2 * ‖s z‖ ^ 2 := by
    have : ‖s z‖ = ‖t z * s z‖ := by rw [norm_mul, ht1, one_mul]
    rw [this]; exact sq_norm_add _ _ _
  linear_combination -e6

/-- the masses of the defects -/
lemma Stat.mass_dfc (H : Stat 𝒰 B j S η C₀) {V : Set ℂ} {r d : ℝ} (hV : IsOpen V) (hr : 0 ≤ r) (hd : 0 < d) (hVr : V ⊆ closedBall 0 r)
    (hVS : ∀ x ∈ V, ∀ s ∈ S, d ≤ ‖x - s‖) : ∀ᶠ n in 𝒰, ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G V ∧
      ∫ x in V, G x ≤ cnt S r * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ V, dfc (B n) (j n) x ≤ G x := by
  filter_upwards [H.mass hV hr hd hVr hVS] with n ⟨G, g1, g2, g3⟩
  refine ⟨G, g1, g2, fun x hx => ?_⟩
  have := (g3 x hx).2 0 (p n) (Nat.zero_le _) le_rfl
  rwa [AA_zero, AA_p (H.m0 n) (H.ell_ne n)] at this

lemma dfc_nonneg {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : 0 ≤ dfc B j x := by
  rw [dfc]
  have := norm_sub_norm_le (PP B j (GG B j x) * deriv (GG B j) x ^ 2) (PP B j x)
  linarith

/-- a small ball around a point off `S` -/
lemma Stat.nice_ball (H : Stat 𝒰 B j S η C₀) {a : ℂ} (ha : a ∉ S) : ∃ d > 0, ∀ x ∈ ball a d, ∀ s ∈ S, d ≤ ‖x - s‖ := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 H.partC.closed.isOpen_compl a ha
  refine ⟨r / 2, by positivity, fun x hx s hs => ?_⟩
  by_contra hlt; push Not at hlt
  refine hrS (show s ∈ ball a r from ?_) hs
  rw [mem_ball, dist_eq_norm] at hx ⊢
  have := norm_sub_le_norm_sub_add_norm_sub s x a; rw [norm_sub_rev s x] at this; linarith

/-- If the masses are negligible against the gauge, then `2 v' q + v q'` is a constant multiple of `q`. -/
lemma const_of_negligible (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : Tendsto τ 𝒰 (𝓝 0)) (hτ0 : ∀ n, τ n ≠ 0)
    {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hu : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ)
    (hsm : Tendsto (fun n => ‖(B n).mult - 1‖ / (‖τ n‖ * M n)) 𝒰 (𝓝 0)) :
    ∃ κ : ℂ, ∀ x ∉ S, SS v q x = κ * q x := by
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  -- the phase
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto (fun n => τ n / ‖τ n‖) 𝒰 (𝓝 θ) := by
    obtain ⟨θ, h1, h2⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map fun n => τ n / ‖τ n‖) (by
      rw [Filter.le_principal_iff]
      refine Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun n => ?_
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hτ0 n))])
    exact ⟨θ, by simpa using h1, h2⟩
  have hE : ∀ a ∉ S, q a ≠ 0 → Ed θ (SS v q a) (q a) ≤ 0 := by
    intro a ha hqa
    obtain ⟨d, hd, hdS⟩ := H.nice_ball ha
    have hVr : ball a d ⊆ closedBall 0 (‖a‖ + d) := fun x hx => by
      rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
      have := norm_sub_norm_le x a; linarith
    have hm := H.mass_dfc isOpen_ball (by positivity) hd hVr hdS
    choose! G hG using fun n (h : ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G (ball a d) ∧
      ∫ x in ball a d, G x ≤ cnt S (‖a‖ + d) * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ ball a d, dfc (B n) (j n) x ≤ G x) => h
    refine zero_of_integral isOpen_ball (l := (𝒰 : Filter ℕ)) (F := fun n x => dfc (B n) (j n) x / (‖τ n‖ * M n)) (G := fun n x => G n x / (‖τ n‖ * M n))
      (t := fun n => cnt S (‖a‖ + d) * (2 * π) * (‖(B n).mult - 1‖ / (‖τ n‖ * M n))) (mem_ball_self hd)
      (defect_tendsto H L hτ hτ0 hv hu hθ ha hqa) ?_ ?_ (by simpa using hsm.const_mul (cnt S (‖a‖ + d) * (2 * π)))
    · refine Eventually.of_forall fun n x _ => div_nonneg (dfc_nonneg _ _ _) ?_
      have := L.one_le n; positivity
    · filter_upwards [hm] with n hn
      obtain ⟨g1, g2, g3⟩ := hG n hn
      have hpos : 0 < ‖τ n‖ * M n := mul_pos (norm_pos_iff.2 (hτ0 n)) (one_pos.trans_le (L.one_le n))
      refine ⟨g1.div_const _, ?_, fun x hx => by gcongr; exact g3 x hx⟩
      rw [MeasureTheory.integral_div, ← mul_div_assoc, mul_assoc]
      gcongr
  -- a point
  obtain ⟨a, -, haT⟩ := exists_not_mem (L.countable H) 0 one_pos
  have ha : a ∉ S := fun h => haT (Or.inl h)
  have hqa : q a ≠ 0 := fun h => haT (Or.inr ⟨ha, h⟩)
  have hqan : AnalyticOnNhd ℂ q Sᶜ := L.diff.analyticOnNhd ho
  have hvan : AnalyticOnNhd ℂ v univ := hv.differentiableOn.analyticOnNhd isOpen_univ
  have hSan : AnalyticOnNhd ℂ (SS v q) Sᶜ := fun x hx =>
    ((analyticAt_const.mul (hvan x (mem_univ _)).deriv).mul (hqan x hx)).add ((hvan x (mem_univ _)).mul (hqan x hx).deriv)
  have hθ0 : θ ≠ 0 := fun h => by rw [h, norm_zero] at hθ1; exact zero_ne_one hθ1
  have hreal : ∀ᶠ x in 𝓝 a, (θ * (SS v q x / q x)).im = 0 := by
    filter_upwards [ho.mem_nhds ha, (hqan a ha).continuousAt.eventually_ne hqa] with x h1 h2
    exact real_of_Ed hθ1 h2 (hE x h1 h2)
  have hloc := eventually_const_of_real (analyticAt_const.mul ((hSan a ha).div (hqan a ha) hqa)) hreal
  refine ⟨SS v q a / q a, fun x hx => ?_⟩
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hSan (g := fun x => SS v q a / q a * q x)
    (fun x hx => analyticAt_const.mul (hqan x hx)) (compl_preconnected H.partC.countable) ha (by
      filter_upwards [hloc, (hqan a ha).continuousAt.eventually_ne hqa] with x h1 h2
      have h3 := mul_left_cancel₀ hθ0 h1
      have h3 : SS v q x / q x = SS v q a / q a := h3
      rw [← h3]; field_simp)
  exact this hx

end glob2

/-- If `2 v' q + v q' = 0`, then `v² q` is constant; the constant is read off at `0`. -/
lemma sq_const {S : Set ℂ} (hS : S.Countable) (hSc : IsClosed S) {q h v : ℂ → ℂ} (hq : DifferentiableOn ℂ q Sᶜ)
    (hh : AnalyticAt ℂ h 0) (hqh : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) (h0 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∉ S)
    (hv : Differentiable ℂ v) (hv0 : v 0 = 0) (hSS : ∀ x ∉ S, SS v q x = 0) : ∀ x ∉ S, v x ^ 2 * q x = deriv v 0 ^ 2 * h 0 := by
  have ho : IsOpen Sᶜ := hSc.isOpen_compl
  have hd : ∀ x ∈ Sᶜ, HasDerivAt (fun x => v x ^ 2 * q x) 0 x := fun x hx => by
    have h1 := (hq.differentiableAt (ho.mem_nhds hx)).hasDerivAt
    have h2 := ((hv x).hasDerivAt.fun_pow 2).fun_mul h1
    convert h2 using 1
    have := hSS x hx; rw [SS] at this
    push_cast; linear_combination -v x * this
  intro x hx
  have hconst : ∀ y ∈ Sᶜ, v y ^ 2 * q y = v x ^ 2 * q x := fun y hy =>
    ho.is_const_of_deriv_eq_zero (compl_preconnected hS) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  have hslope : Tendsto (fun x => v x / x) (𝓝[≠] 0) (𝓝 (deriv v 0)) := by
    refine (hv 0).hasDerivAt.tendsto_slope.congr fun x => ?_
    rw [slope_def_field, hv0, sub_zero, sub_zero]
  have h1 : Tendsto (fun y => (v y / y) ^ 2 * h y) (𝓝[≠] 0) (𝓝 (deriv v 0 ^ 2 * h 0)) :=
    (hslope.pow 2).mul (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [hqh, h0, self_mem_nhdsWithin] with y a1 a2 a3
  have a3 : y ≠ 0 := a3
  rw [← hconst y a2, a1]; field_simp

/-- the algebra at the end of the proof that the numbers `N` are bounded -/
lemma no_affine {v : ℂ → ℂ} (hv : Differentiable ℂ v) (h0 : v 0 = 0) (h1 : v 1 = 0) (h0' : deriv v 0 = 1) (h1' : deriv v 1 = 1)
    {t₀ t₁ κ : ℂ} (ht : t₀ ≠ 0 ∨ t₁ ≠ 0) (h : ∀ x, 2 * deriv v x * (t₀ + t₁ * x) + v x * t₁ = κ * (t₀ + t₁ * x)) : False := by
  have a0 := h 0
  have a1 := h 1
  rw [h0, h0'] at a0; rw [h1, h1'] at a1
  have hκ : κ = 2 := by
    by_contra hκ
    have hκ' : 2 - κ ≠ 0 := sub_ne_zero.2 (Ne.symm hκ)
    have b0 : t₀ = 0 := (mul_eq_zero.1 (show (2 - κ) * t₀ = 0 by linear_combination a0)).resolve_left hκ'
    have b1 : t₀ + t₁ = 0 := (mul_eq_zero.1 (show (2 - κ) * (t₀ + t₁) = 0 by linear_combination a1)).resolve_left hκ'
    rcases ht with ht | ht
    · exact ht b0
    · exact ht (by rw [b0, zero_add] at b1; exact b1)
  subst hκ
  rcases eq_or_ne t₁ 0 with rfl | ht1
  · have ht0 : t₀ ≠ 0 := ht.resolve_right (fun h => h rfl)
    have hd : ∀ x, HasDerivAt (fun x => v x - x) 0 x := fun x => by
      convert (hv x).hasDerivAt.fun_sub (hasDerivAt_id' x) using 1
      have := h x
      have h3 : 2 * t₀ * (deriv v x - 1) = 0 := by linear_combination this
      exact ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero ht0)).symm
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) 1 0
    simp [h0, h1] at this
  · set x₀ := -t₀ / t₁
    have hy : ∀ x, t₀ + t₁ * x = t₁ * (x - x₀) := fun x => by simp only [x₀]; field_simp; ring
    set g : ℂ → ℂ := fun x => v x - 2 / 3 * (x - x₀)
    have hg : ∀ x, HasDerivAt g (deriv v x - 2 / 3) x := fun x => by
      have := (hv x).hasDerivAt.fun_sub (((hasDerivAt_id' x).sub_const x₀).const_mul (2 / 3 : ℂ))
      rwa [mul_one] at this
    have hd : ∀ x, HasDerivAt (fun x => (x - x₀) * g x ^ 2) 0 x := fun x => by
      convert ((hasDerivAt_id' x).sub_const x₀).fun_mul ((hg x).fun_pow 2) using 1
      have h2 := h x
      rw [hy] at h2
      have h3 : t₁ * (2 * (deriv v x - 2 / 3) * (x - x₀) + g x) = 0 := by simp only [g]; linear_combination h2
      have h4 := (mul_eq_zero.1 h3).resolve_left ht1
      push_cast; linear_combination -g x * h4
    have hc := fun x => is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x x₀
    have hg0 : ∀ x, x ≠ x₀ → g x = 0 := fun x hx => by
      have := hc x
      simp only [sub_self, zero_mul] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hx))
    have hgc : g = fun _ => 0 := by
      have hc : Continuous g := by have := hv.continuous; fun_prop
      exact hc.ext_on (dense_compl_singleton x₀) continuous_const fun x hx => hg0 x hx
    have := (hg 0).deriv
    rw [hgc, deriv_const, h0'] at this
    norm_num at this

section disp2
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

lemma uu_mark {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {j : ℕ} (h : B.mult ≠ 0) (hj : ell B j ≠ 0) {x : ℂ} (hx : x ∈ marks B j 0) :
    uu B j x = 0 ∧ deriv (uu B j) x = B.mult - 1 := by
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
  have e : Psi B j 0 (PsiI B j 0 (B.b i)) = B.b i := Psi_PsiI _ h hj _ _
  constructor
  · rw [uu, GG, e, show (f c)^[p] (B.b i) = B.b i by rw [B.iterate_b, ZMod.natCast_self, add_zero], sub_self]
  · rw [deriv_uu]
    congr 1
    have h1 : HasDerivAt (GG B j) (ell B j * B.mult / ell B j) (PsiI B j 0 (B.b i)) := by
      have h2 := B.hasDerivAt_return i
      rw [← e] at h2
      have h3 : HasDerivAt (Psi B j 0) (ell B j) (PsiI B j 0 (B.b i)) := by
        unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' _).const_mul (ell B j)).const_add (pt B 0)
      have h4 := ((h2.comp _ h3).sub_const (pt B 0)).div_const (ell B j)
      rw [mul_comm] at h4
      have e2 : GG B j = fun x => ((f c)^[p] (Psi B j 0 x) - pt B 0) / ell B j := by
        funext x; rw [GG, PsiI, lm_zero]
      rw [e2]; exact h4
    rw [h1.deriv, mul_div_cancel_left₀ _ hj]

lemma zero_mem_marks {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) : (0 : ℂ) ∈ marks B j 0 := by
  have := pt_mem_marks B j 0 0; rwa [PsiI_pt] at this

lemma Stat.delta (H : Stat 𝒰 B j S η C₀) : Tendsto (fun n => (B n).mult - 1) 𝒰 (𝓝 0) := by
  have := H.lim.sub_const 1; rwa [sub_self] at this

lemma Stat.zero_nhds (H : Stat 𝒰 B j S η C₀) : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∉ S := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with x hx hx' hxS
  have := H.partC.sep x hxS 0 H.partC.zero hx'
  rw [mem_ball, dist_eq_norm] at hx; linarith

/-- **The displacement (A.16).** -/
theorem exists_displacement (H : Stat 𝒰 B j S η C₀) : ∃ v : ℂ → ℂ, Differentiable ℂ v ∧
    TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / ((B n).mult - 1)) v 𝒰 univ := by
  obtain ⟨M, q, L⟩ := H.exists_nrm
  have hδ0 : ∀ n, 0 < ‖(B n).mult - 1‖ := fun n => norm_pos_iff.2 (sub_ne_zero.2 (H.m1 n))
  choose x hx hmax using fun n => (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩
    (differentiable_uu (B n) (j n)).continuous.norm.continuousOn
  set σ : ℕ → ℝ := fun n => max ‖(B n).mult - 1‖ ‖uu (B n) (j n) (x n)‖
  have hσ0 : ∀ n, 0 < σ n := fun n => lt_max_of_lt_left (hδ0 n)
  have hσ1 : ∀ n, ‖(B n).mult - 1‖ ≤ σ n := fun n => le_max_left _ _
  have hbd : ∀ n, ∀ y ∈ ball (0 : ℂ) 1, ‖uu (B n) (j n) y‖ ≤ σ n := fun n y hy =>
    (hmax n (ball_subset_closedBall hy)).trans (le_max_right _ _)
  rcases bdd_or_atTop 𝒰 (fun n => σ n / ‖(B n).mult - 1‖) with ⟨K, hK⟩ | hinf
  · refine exists_limit H L (fun n => le_rfl) (y := 0) ⟨1, one_pos, max K 0, le_max_right _ _, hK.mono fun n hn y hy => ?_⟩
    rw [div_le_iff₀ (hδ0 n)] at hn
    refine (hbd n y hy).trans (hn.trans ?_)
    gcongr; exact le_max_left _ _
  exfalso
  set τ : ℕ → ℂ := fun n => (σ n : ℂ)
  have hτn : ∀ n, ‖τ n‖ = σ n := fun n => by simp only [τ]; rw [Complex.norm_real, Real.norm_of_nonneg (hσ0 n).le]
  have hτ0 : ∀ n, τ n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hσ0 n).ne'
  have hτ : Tendsto τ 𝒰 (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [H.small 1 (half_pos hε), (Metric.tendsto_nhds.1 H.delta (ε / 2) (half_pos hε))] with n h1 h2
    rw [dist_zero_right] at h2 ⊢
    rw [hτn]
    exact (max_le h2.le (h1 _ (mem_closedBall_zero_iff.1 (hx n))).1).trans_lt (by linarith)
  obtain ⟨v, hv, hu⟩ := exists_limit H L (τ := τ) (fun n => by rw [hτn]; exact hσ1 n) (y := 0)
    ⟨1, one_pos, 1, zero_le_one, Eventually.of_forall fun n y hy => by
      show _ ≤ 1 * ‖τ n‖
      rw [hτn, one_mul]; exact hbd n y hy⟩
  have hr0 : Tendsto (fun n => ‖(B n).mult - 1‖ / σ n) 𝒰 (𝓝 0) :=
    hinf.inv_tendsto_atTop.congr fun n => by simp only [Pi.inv_apply, inv_div]
  obtain ⟨κ, hκ⟩ := const_of_negligible H L hτ hτ0 hv hu (by
    refine squeeze_zero (fun n => by have := L.one_le n; positivity) (fun n => ?_) hr0
    rw [hτn]
    have := L.one_le n; have := hσ0 n
    gcongr; nlinarith)
  have hpt : ∀ y, Tendsto (fun n => uu (B n) (j n) y / τ n) 𝒰 (𝓝 (v y)) := fun y => hu.tendsto_at (mem_univ y)
  have hv0 : v 0 = 0 := tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun n => by
    rw [(uu_mark (B n) (H.m0 n) (H.ell_ne n) (zero_mem_marks _ _)).1, zero_div])
  have hv0' : deriv v 0 = 0 := by
    have h1 := (hu.deriv (Eventually.of_forall fun n => ((differentiable_uu _ _).div_const _).differentiableOn) isOpen_univ).tendsto_at
      (mem_univ 0)
    refine tendsto_nhds_unique h1 (squeeze_zero_norm (fun n => le_of_eq ?_) hr0)
    simp only [Function.comp_apply]
    rw [deriv_div_const, (uu_mark (B n) (H.m0 n) (H.ell_ne n) (zero_mem_marks _ _)).2, norm_div, hτn]
  obtain ⟨h, h1, h2, h3⟩ := L.germ
  obtain ⟨k, hk⟩ := order_lemma h1 h2 h3 (hv.analyticAt 0) hv0 (by
    filter_upwards [H.zero_nhds] with y hy using hκ y hy)
  rw [hv0', mul_zero] at hk
  have hz := sq_const H.partC.countable H.partC.closed L.diff h1 h2 H.zero_nhds hv hv0 (fun x hx => by rw [hκ x hx, hk, zero_mul])
  have hvz : v = fun _ => 0 := by
    have hd : Dense (S ∪ {x | x ∉ S ∧ q x = 0})ᶜ := (L.countable H).dense_compl ℝ
    refine hv.continuous.ext_on hd continuous_const fun y hy => ?_
    have a1 : y ∉ S := fun h => hy (Or.inl h)
    have a2 : q y ≠ 0 := fun h => hy (Or.inr ⟨a1, h⟩)
    have := hz y a1
    rw [hv0', zero_pow two_ne_zero, zero_mul] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right a2)
  -- the maximum is `1`
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map x) (by
    rw [Filter.le_principal_iff]; exact Eventually.of_forall (f := (𝒰 : Filter ℕ)) hx)
  have hx₀ : Tendsto x 𝒰 (𝓝 x₀) := hx₀
  have h4 := (tlu_tendsto isOpen_univ hu hv.continuous.continuousOn (mem_univ x₀)).comp (tendsto_id.prodMk hx₀)
  rw [hvz] at h4
  have h5 : ∀ᶠ n in 𝒰, ‖uu (B n) (j n) (x n) / τ n‖ = 1 := by
    filter_upwards [hinf.eventually_gt_atTop 1] with n hn
    rw [lt_div_iff₀ (hδ0 n), one_mul] at hn
    have : σ n = ‖uu (B n) (j n) (x n)‖ := by
      rcases max_choice ‖(B n).mult - 1‖ ‖uu (B n) (j n) (x n)‖ with h | h
      · exact absurd h (by exact hn.ne')
      · exact h
    rw [norm_div, hτn, ← this, div_self (hσ0 n).ne']
  have h6 := tendsto_nhds_unique h4.norm (tendsto_const_nhds.congr' (h5.mono fun n hn => hn.symm))
  simp at h6

/-- **The limits `v` and `Q_*` in A.3.** -/
structure Disp (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (S : Set ℂ) (v Q : ℂ → ℂ) : Prop where
  dv : Differentiable ℂ v
  conv : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / ((B n).mult - 1)) v 𝒰 univ
  zero : ∀ a ∈ S, v a = 0
  one : ∀ a ∈ S, deriv v a = 1
  nrm : Nrm 𝒰 B j S (fun _ => 1) Q
  pole : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * Q x) ∧ h 0 = 1 ∧ deriv h 0 = -deriv (deriv v) 0

/-- **(A.20)** at `0` -/
lemma ell_a0 {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {j : ℕ} (h : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hj : ell B j ≠ 0) :
    ell B j * B.a 0 = -(deriv (deriv (uu B j)) 0 / (B.mult - 1)) / B.mult := by
  have e1 : deriv (uu B j) = fun x => deriv (f c)^[p] (Psi B j 0 x) - 1 := by
    funext x
    rw [deriv_uu]
    have h3 : HasDerivAt (Psi B j 0) (ell B j) x := by
      unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' _).const_mul (ell B j)).const_add (pt B 0)
    have h4 := ((((hasDerivAt_iterate c (Psi B j 0 x) p).differentiableAt.hasDerivAt).comp _ h3).sub_const (pt B 0)).div_const (ell B j)
    have e2 : GG B j = fun x => ((f c)^[p] (Psi B j 0 x) - pt B 0) / ell B j := by
      funext x; rw [GG, PsiI, lm_zero]
    have h5 := h4.deriv
    simp only [Function.comp_apply] at h5
    rw [e2, h5, mul_div_cancel_right₀ _ hj]
  have e2 : deriv (deriv (uu B j)) 0 = ell B j * deriv (deriv (f c)^[p]) (pt B 0) := by
    rw [e1, deriv_sub_const]
    have h3 : HasDerivAt (Psi B j 0) (ell B j) 0 := by
      unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (ell B j)).const_add (pt B 0)
    have h4 : Psi B j 0 0 = pt B 0 := by rw [Psi, mul_zero, add_zero]
    have h5 : DifferentiableAt ℂ (deriv (f c)^[p]) (Psi B j 0 0) :=
      ((Differentiable.iterate (differentiable_f c) p).contDiff (n := 2)).differentiable_deriv_two _
    have := (h5.hasDerivAt.comp (0 : ℂ) h3).deriv
    rw [h4] at this
    rw [mul_comm]; exact this
  have h3 : B.mult - 1 ≠ 0 := sub_ne_zero.2 h1
  have h4 : (1:ℂ)-B.mult≠0 := sub_ne_zero.2 (Ne.symm h1)
  rw [e2,Cycle.a,(B.hasDerivAt_return 0).deriv,show pt B 0=B.b 0 by simp [pt]]
  field_simp
  ring

theorem exists_disp (H : Stat 𝒰 B j S η C₀) : ∃ v Q, Disp 𝒰 B j S v Q := by
  obtain ⟨v, hv, hu⟩ := exists_displacement H
  obtain ⟨M, q, L⟩ := H.exists_nrm
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  have hud := hu.deriv (Eventually.of_forall fun n => ((differentiable_uu _ _).div_const _).differentiableOn) isOpen_univ
  have hv' : Continuous (deriv v) := (hv.contDiff (n := 1)).continuous_deriv_one
  -- the marks near a point of `S`
  have hmk : ∀ a ∈ S, ∃ x : ℕ → ℂ, (∀ᶠ n in 𝒰, x n ∈ marks (B n) (j n) 0) ∧ Tendsto x 𝒰 (𝓝 a) := by
    intro a ha
    have h1 : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ x ∈ marks (B n) (j n) 0, ‖x - a‖ ≤ ε := fun ε hε =>
      (H.locConv ‖a‖ ε hε).mono fun n hn => hn.2 a ha le_rfl
    choose x hx hmin using fun n => (marks_finite (B n) (j n) 0).isCompact.exists_isMinOn ⟨_, zero_mem_marks _ _⟩
      (f := fun x => ‖x - a‖) (by fun_prop)
    refine ⟨x, Eventually.of_forall hx, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    filter_upwards [h1 (ε / 2) (by positivity)] with n ⟨y, hy, hy'⟩
    rw [dist_eq_norm]
    exact ((hmin n hy).trans hy').trans_lt (by linarith)
  have hz : ∀ a ∈ S, v a = 0 := fun a ha => by
    obtain ⟨x, h1, h2⟩ := hmk a ha
    have h4 := (tlu_tendsto isOpen_univ hu hv.continuous.continuousOn (mem_univ a)).comp (tendsto_id.prodMk h2)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' (h1.mono fun n hn => ?_))
    simp only [Function.comp_apply, id]; rw [(uu_mark (B n) (H.m0 n) (H.ell_ne n) hn).1, zero_div]
  have ho : ∀ a ∈ S, deriv v a = 1 := fun a ha => by
    obtain ⟨x, h1, h2⟩ := hmk a ha
    have h4 := (tlu_tendsto isOpen_univ hud hv'.continuousOn (mem_univ a)).comp (tendsto_id.prodMk h2)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' (h1.mono fun n hn => ?_))
    simp only [Function.comp_apply, id]
    rw [deriv_div_const, (uu_mark (B n) (H.m0 n) (H.ell_ne n) hn).2, div_self (hδ0 n)]
  -- the simple coefficient
  have ha0 : Tendsto (fun n => ell (B n) (j n) * (B n).a 0) 𝒰 (𝓝 (-deriv (deriv v) 0)) := by
    have hudd := (hud.deriv (Eventually.of_forall fun n => by
      have := (((differentiable_uu (B n) (j n)).div_const ((B n).mult - 1)).contDiff (n := 2)).differentiable_deriv_two
      exact this.differentiableOn) isOpen_univ).tendsto_at (mem_univ 0)
    have h1 : Tendsto (fun n => -(deriv (deriv (uu (B n) (j n))) 0 / ((B n).mult - 1)) / (B n).mult) 𝒰 (𝓝 (-deriv (deriv v) 0 / 1)) := by
      refine (Tendsto.neg (hudd.congr fun n => ?_)).div H.lim one_ne_zero
      simp only [Function.comp_apply]
      rw [show deriv (fun x => uu (B n) (j n) x / ((B n).mult - 1)) = fun x => deriv (uu (B n) (j n)) x / ((B n).mult - 1) from
        funext fun x => deriv_div_const _, deriv_div_const]
    rw [div_one] at h1
    exact h1.congr fun n => (ell_a0 (B n) (H.m0 n) (H.m1 n) (H.ell_ne n)).symm
  have hMp : ∀ n, 0 < M n := fun n => one_pos.trans_le (L.one_le n)
  -- `M` is bounded
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ n in 𝒰, M n ≤ K := by
    refine (bdd_or_atTop 𝒰 M).resolve_right fun hinf => ?_
    obtain ⟨t₀, t₁, ht, hq⟩ := L.affine hinf ⟨‖-deriv (deriv v) 0‖ + 1,
      (ha0.norm.eventually (gt_mem_nhds (by linarith))).mono fun n hn => hn.le⟩
    obtain ⟨κ, hκ⟩ := const_of_negligible H L H.delta hδ0 hv hu (hinf.inv_tendsto_atTop.congr fun n => by
      have := norm_ne_zero_iff.2 (hδ0 n); have := (hMp n).ne'
      simp only [Pi.inv_apply]; field_simp)
    refine no_affine hv (hz 0 H.partC.zero) (hz 1 H.partC.one) (ho 0 H.partC.zero) (ho 1 H.partC.one) (κ := κ) ht ?_
    have hd : Dense Sᶜ := H.partC.countable.dense_compl ℝ
    have := Continuous.ext_on hd (f := fun x => 2 * deriv v x * (t₀ + t₁ * x) + v x * t₁) (g := fun x => κ * (t₀ + t₁ * x))
      (by have := hv.continuous; fun_prop) (by fun_prop) (fun x hx => by
        have h1 := hκ x hx
        have h2 : q =ᶠ[𝓝 x] fun x => t₀ + t₁ * x := by
          filter_upwards [H.partC.closed.isOpen_compl.mem_nhds hx] with y hy using hq y hy
        have h3 : HasDerivAt (fun x => t₀ + t₁ * x) t₁ x := by
          simpa using ((hasDerivAt_id' x).const_mul t₁).const_add t₀
        rw [SS, h2.deriv_eq, h3.deriv, hq x hx] at h1; exact h1)
    exact fun x => congrFun this x
  obtain ⟨M₀, hM₀, hMl⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := K)).ultrafilter_le_nhds (𝒰.map M) (by
    rw [Filter.le_principal_iff]; exact hK.mono fun n hn => ⟨L.one_le n, hn⟩)
  have hMl : Tendsto M 𝒰 (𝓝 M₀) := hMl
  have hM₀0 : (M₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le hM₀.1).ne'
  have hMlc : Tendsto (fun n => (M n : ℂ)) 𝒰 (𝓝 (M₀ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hMl
  have hMne : ∀ n, (M n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hMp n).ne'
  have hopen : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  obtain ⟨h, h1, h2, h3, h4⟩ := L.pole
  have hh0 : (M₀ : ℂ) * h 0 = 1 := by
    refine tendsto_nhds_unique (hMlc.mul h3) (tendsto_const_nhds.congr fun n => ?_)
    have := hMne n; field_simp
  have hh1 : (M₀ : ℂ) * deriv h 0 = -deriv (deriv v) 0 := by
    refine tendsto_nhds_unique (hMlc.mul h4) (ha0.congr fun n => ?_)
    have := hMne n; field_simp
  have hana : AnalyticAt ℂ (fun x => (M₀ : ℂ) * h x) 0 := analyticAt_const.mul h1
  have hhq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (M₀ : ℂ) * h x = x ^ 2 * (M₀ * q x) := h2.mono fun x hx => by rw [hx]; ring
  have hd0 : deriv (fun x => (M₀ : ℂ) * h x) 0 = -deriv (deriv v) 0 := by
    rw [deriv_const_mul _ h1.differentiableAt, hh1]
  refine ⟨v, fun x => M₀ * q x, hv, hu, hz, ho, ⟨fun _ => le_rfl, L.diff.const_mul _, ?_, ⟨_, hana, hhq, fun h => ?_⟩, ?_,
    ⟨_, hana, hhq, ?_, ?_⟩, fun h => ?_⟩, ⟨_, hana, hhq, hh0, hd0⟩⟩
  · obtain ⟨Q, hQ, hQc⟩ := montel (𝒰 := 𝒰) hopen (F := fun n x => PP (B n) (j n) x / ((1 : ℝ) : ℂ)) fun x hx => by
      obtain ⟨d, hd, hdS⟩ := H.nice_ball hx
      have hsub : ball x d ⊆ Sᶜ := fun y hy hyS => by have := hdS y hy y hyS; rw [sub_self, norm_zero] at this; linarith
      have c1 := (tlu_tendsto hopen L.conv L.diff.continuousOn hx).norm.eventually (gt_mem_nhds (lt_add_one ‖q x‖))
      obtain ⟨pa, a1, pb, a2, a12⟩ := eventually_prod_iff.1 c1
      obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem a2 (ball_mem_nhds x hd))
      have hfar := H.far (V := ball x d) (r := ‖x‖ + d) hd (fun y hy => by
        rw [mem_ball, dist_eq_norm] at hy; rw [mem_closedBall_zero_iff]
        have := norm_sub_norm_le y x; linarith) hdS
      refine ⟨s, hs, K * (‖q x‖ + 1), ?_⟩
      filter_upwards [a1, hK, hfar] with n b1 b2 b3
      constructor
      · intro y hy
        refine ((PP_differentiableAt (H.ell_ne n) fun h => ?_).div_const _).differentiableWithinAt
        have := b3 y (hs' hy).2 y h; rw [sub_self, norm_zero] at this; linarith
      · intro y hy
        have b4 : ‖PP (B n) (j n) y / M n‖ < ‖q x‖ + 1 := a12 b1 (hs' hy).1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hMp n).le, div_lt_iff₀ (hMp n)] at b4
        rw [Complex.ofReal_one, div_one]
        calc _ ≤ (‖q x‖ + 1) * M n := b4.le
          _ ≤ (‖q x‖ + 1) * K := by gcongr
          _ = _ := mul_comm _ _
    refine hQc.congr_right fun x hx => ?_
    refine tendsto_nhds_unique (hQc.tendsto_at hx) ((hMlc.mul (L.conv.tendsto_at hx)).congr fun n => ?_)
    have := hMne n; rw [Complex.ofReal_one]; field_simp
  · have := h.self_of_nhds
    rw [hh0] at this; exact one_ne_zero this
  · obtain ⟨K', hK', hg⟩ := L.growth
    refine ⟨M₀ * K', mul_nonneg (zero_le_one.trans hM₀.1) hK', fun x hx d hd hd1 hdS => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hM₀.1)]
    calc _ ≤ M₀ * (K' * (1 + ‖x‖) ^ 4 / d ^ 2) := by gcongr; exacts [zero_le_one.trans hM₀.1, hg x hx d hd hd1 hdS]
      _ = _ := by ring
  · simp only [hh0]; simp
  · rw [hd0]; simpa using ha0
  · obtain ⟨n, hn⟩ := (h.eventually_gt_atTop 1).exists
    exact absurd hn (lt_irrefl _)

end disp2


end GeneralMultibrot.UnboundedA2
