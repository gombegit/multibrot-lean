/- General-degree mark-safe physical arm interpolation. Adapted from Kurik Centers.lean
(Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296). -/
module
public import GeneralMultibrot.ActualRootArmMix
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
open GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 3200000
def Reg (B ε : ℝ) : Set ℂ := {L | L.re ≤ 0 ∧ ε ≤ L.im - B * L.re ∧ ε ≤ 2 * π - L.im - B * L.re}

lemma convex_Reg (B ε : ℝ) : Convex ℝ (Reg B ε) := by
  intro a ha b hb s t hs ht hst
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  have hs' : s = 1 - t := by linarith
  subst hs'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] <;> nlinarith

lemma Reg_far {B ε η : ℝ} (hB : 10 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) (hηB : B*η ≤ ε / 100) {L : ℂ} (hL : L ∈ Reg B ε) (h : ‖exp L - 1‖ ≤ η) : False := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h
  have hη : η ≤ ε/100 := by nlinarith [mul_nonneg (show 0≤B-1 by linarith) hη0]
  have h4 := norm_sub_norm_le (1 : ℂ) (exp L)
  rw [norm_one, norm_sub_rev, norm_exp] at h4
  have h5 : 1 - η ≤ Real.exp L.re := by linarith
  have h6 : -2 * η ≤ L.re := by
    by_contra! h7
    have h8 : Real.exp L.re < Real.exp (-2 * η) := Real.exp_lt_exp.2 h7
    have h9 : Real.exp (-2 * η) ≤ 1 / (1 + 2 * η) := by
      rw [show -2 * η = -(2 * η) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * η)])
    have h10 : 1 / (1 + 2 * η) ≤ 1 - η := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h7 : ε / 2 ≤ L.im := by nlinarith [mul_nonneg (show 0≤B by linarith) (show 0≤L.re+2*η by linarith)]
  have h8 : L.im ≤ 2 * π - ε / 2 := by nlinarith [mul_nonneg (show 0≤B by linarith) (show 0≤L.re+2*η by linarith)]
  have hpi := Real.pi_gt_three
  -- the cosine
  have h9 : Real.cos L.im ≤ Real.cos (ε / 2) := by
    rcases le_total L.im π with h10 | h10
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h10 h7
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h10 : Real.cos (ε / 2) ≤ 1 - 2 / π ^ 2 * (ε / 2) ^ 2 := Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_pos (by linarith)]; linarith)
  have h11 : ‖exp L - 1‖ ^ 2 = Real.exp L.re ^ 2 - 2 * Real.exp L.re * Real.cos L.im + 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, exp_re, exp_im, one_re, one_im]
    have := Real.sin_sq_add_cos_sq L.im
    linear_combination (Real.exp L.re) ^ 2 * this
  have h12 : ‖exp L - 1‖ ^ 2 ≤ η ^ 2 := by gcongr
  have h13 : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_lt_four]
  have h14 : 99 / 100 ≤ Real.exp L.re := by linarith
  have h15 : Real.cos L.im ≤ 1 - 1 / 8 * (ε / 2) ^ 2 := by nlinarith [sq_nonneg (ε / 2)]
  rw [h11] at h12
  have h16 : η ^ 2 ≤ (ε / 100) ^ 2 := by gcongr
  nlinarith [sq_nonneg (Real.exp L.re - 1), sq_pos_of_pos hε]

lemma chi_contOn {α : Type*} [TopologicalSpace α] {g : α → ℝ} {b : α → ℂ} {s : Set α} (hg : ContinuousOn g s) (hb : ContinuousOn b s)
    (h0 : ∀ a ∈ s, 0 < g a) (h1 : ∀ a ∈ s, g a ≤ 1) (h2 : ∀ a ∈ s, ‖b a‖ ≤ 1) : ContinuousOn (fun a => chi (g a) (b a)) s := by
  have hg' : ContinuousOn (fun a => (g a : ℂ)) s := continuous_ofReal.comp_continuousOn hg
  exact ((continuousOn_const.sub hb).sub (hg'.mul (continuousOn_const.add hb))).div ((continuousOn_const.sub hb).add (hg'.mul (continuousOn_const.add hb)))
    fun a ha => chi_den_ne (h0 a ha) (h1 a ha) (h2 a ha)

lemma cay_contOn {α : Type*} [TopologicalSpace α] {b : α → ℂ} {s : Set α} (hb : ContinuousOn b s) (h : ∀ a ∈ s, 0 ≤ (b a).im) :
    ContinuousOn (fun a => cay (b a)) s :=
  (hb.sub continuousOn_const).div (hb.add continuousOn_const) fun a ha => add_I_ne (h a ha)

/-- the inverse of a family of injective maps of a compact set is continuous -/
lemma cont_inv {Ψ : ℝ → ℂ → ℂ} {S : Set ℝ} {K : Set ℂ} (hK : IsCompact K) (hc : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 p.2) (S ×ˢ K))
    (hi : ∀ q ∈ S, InjOn (Ψ q) K) {u x : ℝ → ℂ} (hu : ∀ q ∈ S, u q ∈ K) (hx : ContinuousOn x S) (h : ∀ q ∈ S, x q = Ψ q (u q)) : ContinuousOn u S := by
  intro q hq
  refine hK.tendsto_nhds_of_unique_mapClusterPt (by filter_upwards [self_mem_nhdsWithin] with q' hq' using hu q' hq') fun w hw hcl => ?_
  refine hi q hq hw (hu q hq) ?_
  rw [← h q hq]
  -- a subfilter along which `u` tends to `w`
  obtain ⟨F, hF, hFu⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have h1 : Tendsto (fun q' => (q', u q')) F (𝓝[S ×ˢ K] (q, w)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_id'.2 (hF.trans nhdsWithin_le_nhds)).prodMk_nhds hFu, ?_⟩
    filter_upwards [hF self_mem_nhdsWithin] with q' hq'
    exact ⟨hq', hu q' hq'⟩
  have h2 : Tendsto (fun q' => Ψ q' (u q')) F (𝓝 (Ψ q w)) := (hc (q, w) ⟨hq, hw⟩).tendsto.comp h1
  have h3 : Tendsto x F (𝓝 (x q)) := (hx q hq).tendsto.mono_left hF
  refine tendsto_nhds_unique (h2.congr' ?_) h3
  filter_upwards [hF self_mem_nhdsWithin] with q' hq'
  exact (h q' hq').symm

/-- `Φ_s`, with `Φ_0` at `s = 0`, on one side of the root -/
noncomputable def Phq (Ψ : ℝ → ℂ → ℂ) (Φ₀ : ℂ → ℂ) (q : ℝ) (v : ℂ) : ℂ := if q ≤ 0 then Φ₀ v else Ψ q (chi q (cay v))

/-- the paths `ϖ_s` of Lemma 10.3 on one side of the root, `0 ≤ |s| < δ`, within `ε` of `v_*` -/
structure Tail (Ψ : ℝ → ℂ → ℂ) (Φ₀ : ℂ → ℂ) (x : ℝ → ℂ) (vs ε δ : ℝ) (ϖ : ℝ → ℝ → ℂ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => ϖ p.1 p.2) (Ico 0 δ ×ˢ Icc 0 1)
  near : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ‖ϖ q t - vs‖ < ε
  im : ∀ q ∈ Ico 0 δ, ∀ t ∈ Ico (0 : ℝ) 1, 0 < (ϖ q t).im
  im1 : ∀ q ∈ Ico 0 δ, (ϖ q 1).im = 0
  stop : ∀ q ∈ Ioo 0 δ, Ψ q (chi q (cay (ϖ q 1))) = x q
  img_cont : ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then Phq Ψ Φ₀ p.1 (ϖ p.1 p.2) else x p.1) (Ico 0 δ ×ˢ Icc 0 1)

/-- the data of one side of the root, before the choice of the paths `ϖ_s`; `w q = χ(z_n)`, `e q` is the cut in the coordinate `χ` -/
structure Pre (R : ℝ → ℝ → ℂ) (a : ℝ → ℂ) (E : ℝ → Set ℂ) (q₁ M b : ℝ) (Ψ : ℝ → ℂ → ℂ) (Φ₀ : ℂ → ℂ) (w e u x : ℝ → ℂ) : Prop where
  q₁_pos : 0 < q₁
  q₁_lt : q₁ < 1
  M_pos : 0 < M
  chart : ∀ q ∈ Ioc 0 q₁, JordanChart (Ψ q)
  Ψ_cont : ContinuousOn (fun p : ℝ × ℂ => Ψ p.1 p.2) (Ioc 0 q₁ ×ˢ closedBall 0 1)
  ray_cont : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) (Icc 0 q₁ ×ˢ Icc 0 1)
  ray_start : ∀ q ∈ Icc 0 q₁, R q 0=x q
  b_pos : 0<b
  b_le : b≤1
  u_norm : ∀ q ∈ Ioc 0 q₁, ‖u q‖ = 1
  xu : ∀ q ∈ Ioc 0 q₁, x q = Ψ q (u q)
  w_cont : ContinuousOn w (Icc 0 q₁)
  w_re : ∀ q ∈ Icc 0 q₁, 0 < (w q).re
  w_le : ∀ q ∈ Icc 0 q₁, ‖w q‖ ≤ 1-b
  start : ∀ q ∈ Ioc 0 q₁, Ψ q (chi q (w q)) = a q
  start0 : Φ₀ (cinv (w 0)) = a 0
  e_cont : ContinuousOn e (Ioc 0 q₁)
  e_norm : ∀ q ∈ Ioc 0 q₁, ‖e q‖ = 1
  e_M : ∀ q ∈ Ioc 0 q₁, ‖e q - 1‖ ≤ M * q
  e_le : ∀ q ∈ Ioc 0 q₁, ‖e q - 1‖ ≤ 1 / 50
  e_ne : ∀ q ∈ Ioc 0 q₁, chi q (u q) ≠ e q
  marks : ∀ q ∈ Ioc 0 q₁, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ q z ∈ E q →
    ‖z‖ < 1 ∧ (chi q z = 0 ∨ (‖chi q z - 1‖ ≤ M * q ∧ ‖chi q z - 1‖ ≤ b/8))
  ray_avoid : ∀ q ∈ Icc 0 q₁, ∀ t ∈ Icc (0 : ℝ) 1, R q t ∉ E q
  avoid0 : ∀ v : ℂ, 0 < v.im → v ≠ Complex.I → Φ₀ v ∉ E 0
  Phq_cont : ContinuousOn (fun p : ℝ × ℂ => Phq Ψ Φ₀ p.1 p.2) (Icc 0 q₁ ×ˢ {v | 0 < v.im})

/-- the lift of the argument of `χ(x_s)` that avoids the cut -/
noncomputable def thq (e u : ℝ → ℂ) (q : ℝ) : ℝ := arg (-(chi q (u q)) / e q) + π + arg (e q)

namespace Pre
variable {R : ℝ → ℝ → ℂ} {a : ℝ → ℂ} {E : ℝ → Set ℂ} {q₁ M b : ℝ} {Ψ : ℝ → ℂ → ℂ} {Φ₀ : ℂ → ℂ} {w e u x : ℝ → ℂ}

lemma le_one (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : q ≤ 1 := hq.2.trans P.q₁_lt.le

lemma chi_u (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : ‖chi q (u q)‖ = 1 :=
  norm_chi_eq hq.1 (P.le_one hq) (P.u_norm q hq)

lemma exp_thq (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : exp (thq e u q * Complex.I) = chi q (u q) := by
  have he := P.e_norm q hq
  have he0 : e q ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  have h1 : ‖-(chi q (u q)) / e q‖ = 1 := by rw [norm_div, norm_neg, P.chi_u hq, he, div_one]
  have h2 := norm_mul_exp_arg_mul_I (-(chi q (u q)) / e q)
  have h3 := norm_mul_exp_arg_mul_I (e q)
  rw [h1, ofReal_one, one_mul] at h2
  rw [he, ofReal_one, one_mul] at h3
  rw [thq]; push_cast
  rw [add_mul, add_mul, exp_add, exp_add, h2, h3, exp_pi_mul_I]; field_simp

lemma thq_abs (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : |thq e u q| ≤ 10 := by
  have h1 := abs_le.1 (abs_arg_le_pi (-(chi q (u q)) / e q))
  have hre : 0 < (e q).re := by
    have := P.e_le q hq
    have h2 := abs_re_le_norm (e q - 1)
    rw [sub_re, one_re] at h2
    have := (abs_le.1 (h2.trans this)).1; linarith
  have h2 := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre.le)
  have := Real.pi_lt_d2
  rw [thq, abs_le]; constructor <;> linarith

lemma u_cont (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) : ContinuousOn u (Ioc 0 q₁) := by
  have hx : ContinuousOn x (Icc 0 q₁) := by
    have h1 := P.ray_cont.comp (f := fun q : ℝ => (q, (0 : ℝ))) (s := Icc 0 q₁) (by fun_prop) fun q hq => ⟨hq, le_rfl, zero_le_one⟩
    refine h1.congr fun q hq => ?_
    exact (P.ray_start q hq).symm
  exact cont_inv (isCompact_closedBall _ _) P.Ψ_cont (fun q hq => (P.chart q hq).inj) (fun q hq => mem_closedBall_zero_iff.2 (P.u_norm q hq).le)
    (hx.mono Ioc_subset_Icc_self) P.xu

lemma chi_u_cont (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) : ContinuousOn (fun q => chi q (u q)) (Ioc 0 q₁) := by
  exact chi_contOn continuousOn_id P.u_cont (fun q hq => hq.1) (fun q hq => P.le_one hq) fun q hq => (P.u_norm q hq).le

lemma slit (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Ioc 0 q₁) : -(chi q (u q)) / e q ∈ slitPlane := by
  have he := P.e_norm q hq
  have he0 : e q ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  have h1 : ‖-(chi q (u q)) / e q‖ = 1 := by rw [norm_div, norm_neg, P.chi_u hq, he, div_one]
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun h => P.e_ne q hq ?_, norm_pos_iff.1 (by rw [h1]; exact one_pos)⟩
  have h2 := norm_mul_exp_arg_mul_I (-(chi q (u q)) / e q)
  rw [h1, h, ofReal_one, one_mul, exp_pi_mul_I, eq_div_iff he0] at h2
  linear_combination h2

lemma thq_cont (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) : ContinuousOn (thq e u) (Ioc 0 q₁) := by
  have h1 : ContinuousOn (fun q => -(chi q (u q)) / e q) (Ioc 0 q₁) := P.chi_u_cont.neg.div P.e_cont fun q hq =>
    norm_pos_iff.1 (by rw [P.e_norm q hq]; exact one_pos)
  intro q hq
  have h2 : ContinuousWithinAt (fun q => arg (-(chi q (u q)) / e q)) (Ioc 0 q₁) q := ContinuousAt.comp_continuousWithinAt (g := arg) (f := fun q => -(chi q (u q)) / e q)
    (continuousAt_arg (P.slit hq)) (h1 q hq)
  have h3 : ContinuousWithinAt (fun q => arg (e q)) (Ioc 0 q₁) q := by
    refine ContinuousAt.comp_continuousWithinAt (g := arg) (f := e) (continuousAt_arg (Or.inl ?_)) (P.e_cont q hq)
    have := P.e_le q hq
    have h2 := abs_re_le_norm (e q - 1)
    rw [sub_re, one_re] at h2
    have := (abs_le.1 (h2.trans this)).1; linarith
  exact (h2.add continuousWithinAt_const).add h3

lemma log_w (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {q : ℝ} (hq : q ∈ Icc 0 q₁) :
    exp (log (w q)) = w q ∧ (log (w q)).re ≤ -b ∧ |(log (w q)).im| ≤ π / 2 := by
  have h0 : w q ≠ 0 := fun h => by have := P.w_re q hq; rw [h, zero_re] at this; exact lt_irrefl _ this
  refine ⟨exp_log h0, ?_, ?_⟩
  · rw [log_re]
    exact (Real.log_le_sub_one_of_pos (norm_pos_iff.2 h0)).trans (by linarith [P.w_le q hq])
  · rw [log_im]; exact abs_arg_le_pi_div_two_iff.2 (P.w_re q hq).le

/-- the first point `L₀` lies in the region -/
lemma L_Reg (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) {ε : ℝ} (h1 : ε ≤ 1) {q : ℝ} (hq : q ∈ Icc 0 q₁) : log (w q) ∈ Reg (10/b) ε := by
  obtain ⟨-, h2, h3⟩ := P.log_w hq
  have h4 := abs_le.1 h3
  have := Real.pi_gt_three
  have := Real.pi_lt_four
  have hB : 0≤10/b := div_nonneg (by norm_num) P.b_pos.le
  have he : (10/b)*b=10 := by field_simp [P.b_pos.ne']
  have hn := mul_nonneg hB (show 0≤-b-(log (w q)).re by linarith)
  rw [mul_sub, mul_neg, he] at hn
  exact ⟨by linarith [P.b_pos], by linarith, by linarith⟩

lemma ell_Reg {L₀ : ℂ} {B ε θ t : ℝ} (hL : L₀ ∈ Reg B ε) (h1 : ε ≤ 1) (h2 : ε ≤ θ) (h3 : ε ≤ 2 * π - θ) (ht : t ∈ Icc (0 : ℝ) 1) : ell L₀ θ t ∈ Reg B ε := by
  have hpi := Real.pi_gt_three
  have hπ : (π * Complex.I : ℂ) ∈ Reg B ε := ⟨by simp, by simp; linarith, by simp; linarith⟩
  have hθ : (θ * Complex.I : ℂ) ∈ Reg B ε := ⟨by simp, by simpa using h2, by simpa using h3⟩
  rcases le_total t (1 / 2) with h | h
  · have := convex_Reg B ε hL hπ (a := 1 - 2 * t) (b := 2 * t) (by linarith) (by linarith [ht.1]) (by ring)
    convert this using 1
    rw [ell_first h, real_smul, real_smul]; push_cast; ring
  · have := convex_Reg B ε hπ hθ (a := 2 - 2 * t) (b := 2 * t - 1) (by linarith [ht.2]) (by linarith) (by ring)
    convert this using 1
    rw [ell_second h, real_smul, real_smul]; push_cast; ring

/-- **Lemma 10.4(b)** of [Jas26b], one side of the root: for paths `ϖ_s` near enough to `v_*` the family is continuous up to the root, avoids
`E`, and coincides with `Γ_s` away from the root. -/
theorem side (P : Pre R a E q₁ M b Ψ Φ₀ w e u x) (vs : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (δ₀ : ℝ) (ϖ : ℝ → ℝ → ℂ), 0 < δ₀ → Tail Ψ Φ₀ x vs ε δ₀ ϖ →
    ∃ δ : ℝ, Side R a E q₁ δ Ψ (Phq Ψ Φ₀) (fun q => log (w q)) (thq e u) ϖ u x := by
  have hbp := P.b_pos
  have hBn : 0≤10/b := by positivity
  have hpi := Real.pi_gt_three
  -- the argument at `v_*`
  have hvs : (0 : ℝ) ≤ ((vs : ℂ)).im := by simp
  have hcn : ‖cay vs‖ = 1 := by
    have h := normSq_cay hvs
    rw [ofReal_im, mul_zero, mul_eq_zero] at h
    have h2 := (h.resolve_left (by have := norm_pos_iff.2 (add_I_ne hvs); positivity))
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hc1 : cay vs ≠ 1 := fun h => by
    rw [cay, div_eq_one_iff_eq (add_I_ne hvs)] at h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
    simp at this
  have hslit : -cay vs ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => hc1 ?_, norm_pos_iff.1 (by rw [norm_neg, hcn]; exact one_pos)⟩
    have h2 := norm_mul_exp_arg_mul_I (-cay vs)
    rw [norm_neg, hcn, h, ofReal_one, one_mul, exp_pi_mul_I] at h2
    linear_combination h2
  set A := arg (-cay vs) with hA
  have hA1 : |A| < π := lt_of_le_of_ne (abs_arg_le_pi _) fun h => by
    have h1 := (mem_slitPlane_iff_arg.1 hslit).1
    have h2 := neg_pi_lt_arg (-cay vs)
    rcases abs_cases A with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h1 (by rw [← hA, ← h3, h])
    · rw [← hA] at h2; linarith
  set ε' := (π - |A|) / 2 with hε'
  have hε0 : 0 < ε' := by linarith
  have hcc : ContinuousAt (fun v => -cay v) (vs : ℂ) :=
    ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) (add_I_ne hvs)).neg
  have hca : ContinuousAt (fun v => arg (-cay v)) (vs : ℂ) := ContinuousAt.comp (g := arg) (f := fun v => -cay v) (continuousAt_arg hslit) hcc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hcc.eventually (isOpen_slitPlane.mem_nhds hslit)).and
    (hca.eventually (ball_mem_nhds _ hε0)))
  refine ⟨ε, hε, fun δ₀ ϖ hδ₀ T => ?_⟩
  set ε₁ := min ε' 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε0 one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁' : ε₁ ≤ ε' := min_le_left _ _
  -- the argument of the cut
  obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.1 ((continuousAt_arg (x := 1) (Or.inl one_pos)).eventually (ball_mem_nhds _ hε0))
  have hM := P.M_pos
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ q₁ ∧ δ ≤ δ₀ ∧ M * δ ≤ ε₁ / (100*(10/b)) ∧ M * δ < η := by
    refine ⟨min (min q₁ δ₀) (min (ε₁ / (100 * (10/b) * M)) (η / (2 * M))), ?_, ?_, ?_, ?_, ?_⟩
    · have := P.q₁_pos; positivity
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have h1 : min (min q₁ δ₀) (min (ε₁ / (100 * (10/b) * M)) (η / (2 * M))) ≤ ε₁ / (100 * (10/b) * M) := (min_le_right _ _).trans (min_le_left _ _)
      calc _ ≤ M * (ε₁ / (100 * (10/b) * M)) := by gcongr
        _ = _ := by field_simp [P.b_pos.ne',hM.ne']
    · have h1 : min (min q₁ δ₀) (min (ε₁ / (100 * (10/b) * M)) (η / (2 * M))) ≤ η / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
      calc _ ≤ M * (η / (2 * M)) := by gcongr
        _ = η / 2 := by field_simp
        _ < η := by linarith
  have hI : Ico 0 δ ⊆ Ico 0 δ₀ := Ico_subset_Ico_right hδ2
  have hsubI : Ico 0 δ ×ˢ Icc (0 : ℝ) 1 ⊆ Ico 0 δ₀ ×ˢ Icc 0 1 := prod_mono hI subset_rfl
  have hnear : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, -cay (ϖ q t) ∈ slitPlane ∧ |arg (-cay (ϖ q t)) - A| < ε' := fun q hq t ht => by
    have := hball (y := ϖ q t) (by rw [dist_eq_norm]; exact T.near q (hI hq) t ht)
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    exact h2
  have him : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ϖ q t).im := fun q hq t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · exact (T.im1 q (hI hq)).ge
    · exact (T.im q (hI hq) t ⟨ht.1, h⟩).le
  have hA2 := abs_lt.1 hA1
  have hA3 := le_abs_self A
  have hA4 := neg_abs_le A
  have hLgR : ∀ q ∈ Ico 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, Lg (ϖ q t) ∈ Reg (10/b) ε₁ := fun q hq t ht => by
    have h1 := abs_lt.1 (hnear q hq t ht).2
    have h2 : (Lg (ϖ q t)).re ≤ 0 := by rw [Lg_re]; exact Real.log_nonpos (norm_nonneg _) (norm_cay_le (him q hq t ht))
    refine ⟨h2, ?_, ?_⟩ <;> rw [Lg_im] <;> nlinarith [mul_nonneg hBn (neg_nonneg.mpr h2)]
  have hLθ : ∀ q ∈ Ioo 0 δ, Lg (ϖ q 1) = thq e u q * Complex.I := fun q hq => by
    have hq' : q ∈ Ioc 0 q₁ := ⟨hq.1, hq.2.le.trans hδ1⟩
    have hqI : q ∈ Ico 0 δ := ⟨hq.1.le, hq.2⟩
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h0 := him q hqI 1 h1I
    have h1 : chi q (cay (ϖ q 1)) = u q := by
      refine (P.chart q hq').inj (mem_closedBall_zero_iff.2 (norm_chi_le hq.1 (P.le_one hq') (norm_cay_le h0)))
        (mem_closedBall_zero_iff.2 (P.u_norm q hq').le) ?_
      rw [T.stop q ⟨hq.1, hq.2.trans_le hδ2⟩, P.xu q hq']
    have h2 : cay (ϖ q 1) = chi q (u q) := by rw [← h1, chi_chi hq.1 (P.le_one hq') (norm_cay_le h0)]
    have h3 : exp (Lg (ϖ q 1)) = exp (thq e u q * Complex.I) := by
      rw [P.exp_thq hq', exp_Lg, h2]
      rw [h2]; exact norm_pos_iff.1 (by rw [P.chi_u hq']; exact one_pos)
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h3
    have h4 : (Lg (ϖ q 1)).im = thq e u q + m * (2 * π) := by rw [hm]; simp
    have h5 : |arg (e q)| < ε' := by
      have := hηa (y := e q) (by
        rw [dist_eq_norm]; exact (P.e_M q hq').trans_lt (lt_of_le_of_lt (by gcongr; exact hq.2.le) hδ4))
      rwa [arg_one, Real.dist_eq, sub_zero] at this
    have h6 := abs_lt.1 (hnear q hqI 1 h1I).2
    have h7 := abs_lt.1 h5
    have h8 := abs_le.1 (abs_arg_le_pi (-(chi q (u q)) / e q))
    rw [Lg_im, thq] at h4
    have h9 : m = 0 := by
      have h10 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith
      have h11 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by linarith
      have h12 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h10 (by linarith)
      have h13 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h11 (by linarith)
      have h14 : m < 1 := by exact_mod_cast h12
      have h15 : -1 < m := by exact_mod_cast h13
      omega
    rw [hm, h9]; simp
  refine ⟨δ, ⟨P.q₁_lt, hδ, hδ1, P.Ψ_cont, P.ray_cont, P.ray_start, P.u_norm, P.xu, ?_, fun q hq => ?_, fun q hq => ?_, ?_, P.thq_cont, fun q hq => P.exp_thq hq,
    T.cont.mono hsubI, fun q hq => T.im q (hI hq), fun q hq => (T.im1 q (hI hq)).ge, fun q hq t ht => (hnear q hq t ht).1, hLθ,
    P.Phq_cont.mono (prod_mono (fun q hq => ⟨hq.1, hq.2.le.trans hδ1⟩) subset_rfl), fun q hq v _ => ite_eq_right (not_le.2 hq.1),
    T.img_cont.mono hsubI, P.ray_avoid, ?_, ?_⟩⟩
  · exact P.w_cont.clog fun q hq => Or.inl (P.w_re q hq)
  · have := (P.log_w hq).2.1; linarith [P.b_pos]
  · rw [(P.log_w ⟨hq.1.le, hq.2⟩).1]; exact P.start q hq
  · simp only [Phq, le_refl, ite_true]
    rw [(P.log_w ⟨le_rfl, P.q₁_pos.le⟩).1]; exact P.start0
  · intro v hv hv'; simp only [Phq, le_refl, ite_true]; exact P.avoid0 v hv hv'
  · -- the paths avoid `E`
    intro q hq t ht hE
    have hq' : q ∈ Icc 0 q₁ := ⟨hq.1.le, hq.2⟩
    obtain ⟨hw1, hw2, hw3⟩ := P.log_w hq'
    set L := (1 - (lam' δ q : ℂ)) * ell (log (w q)) (thq e u q) t + (lam' δ q : ℂ) * lhat (log (w q)) (ϖ q) t with hL
    have hell := ell_re (θ := thq e u q) (t := t) (show (log (w q)).re ≤ 0 by linarith) ht.1
    have hcase : (L = ell (log (w q)) (thq e u q) t) ∨ (q < δ ∧ L ∈ Reg (10/b) ε₁) := by
      rcases lt_or_ge q δ with h | h
      · right
        refine ⟨h, ?_⟩
        have hqI : q ∈ Ico 0 δ := ⟨hq.1.le, h⟩
        have hR := P.L_Reg hε₁1 hq'
        have hR1 := hLgR q hqI 1 ⟨zero_le_one, le_rfl⟩
        rw [hLθ q ⟨hq.1, h⟩] at hR1
        have h1 := ell_Reg hR hε₁1 (by simpa using hR1.2.1) (by simpa using hR1.2.2) ht
        have h2 : lhat (log (w q)) (ϖ q) t ∈ Reg (10/b) ε₁ := by
          rcases le_total t (1 / 2) with h3 | h3
          · have := convex_Reg (10/b) ε₁ hR (hLgR q hqI 0 ⟨le_rfl, zero_le_one⟩) (a := 1 - 2 * t) (b := 2 * t) (by linarith) (by linarith [ht.1]) (by ring)
            rw [lhat_first h3]; convert this using 1
            rw [real_smul, real_smul]; push_cast; ring
          · rw [lhat_second h3]; exact hLgR q hqI _ ⟨by linarith, by linarith [ht.2]⟩
        obtain ⟨h3, h4⟩ := lam'_mem δ q
        have := convex_Reg (10/b) ε₁ h1 h2 (a := 1 - lam' δ q) (b := lam' δ q) (by linarith) h3 (by ring)
        convert this using 1
        rw [real_smul, real_smul, hL]; push_cast; ring
      · left; rw [hL, lam'_zero hδ h]; push_cast; ring
    have hLre : L.re ≤ 0 := by
      rcases hcase with h | h
      · rw [h]; exact hell.2
      · exact h.2.1
    have hLn := norm_exp_le hLre
    obtain ⟨h1, h2⟩ := P.marks q hq _ (mem_closedBall_zero_iff.2 (norm_chi_le hq.1 (P.le_one hq) hLn)) hE
    rw [chi_chi hq.1 (P.le_one hq) hLn] at h2
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact exp_ne_zero _ h2
    · rcases hcase with h | ⟨h, h'⟩
      · rcases le_total t (1 / 2) with h4 | h4
        · have := leg_far_general P.b_pos P.b_le (θ := thq e u q) (by rw [hw1]; exact P.w_le q hq') hw3 ht.1 h4
          rw [← h] at this; linarith
        · have h5 : ‖exp L‖ = 1 := by rw [h, ell_second h4, norm_exp_ofReal_mul_I]
          rw [norm_chi_eq hq.1 (P.le_one hq) h5] at h1
          exact lt_irrefl _ h1
      · have hB : (10:ℝ)≤10/b := (le_div_iff₀ P.b_pos).2 (by linarith [P.b_le])
        have hMδ : M*q≤ε₁/(100*(10/b)) := (mul_le_mul_of_nonneg_left h.le hM.le).trans hδ3
        have hsmall : (10/b)*‖exp L-1‖≤ε₁/100 := by
          have hx := (h2.trans hMδ)
          have hy := (le_div_iff₀ (show 0<100*(10/b) by positivity)).1 hx
          nlinarith only [hy]
        exact Reg_far hB hε₁0 hε₁1 hsmall h' le_rfl

end Pre
end GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
