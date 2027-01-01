/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Based on pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/CircleMap.lean.
General period ratio D and actual degree-d estimate derived below. -/
module

public import GeneralMultibrot.UnboundedPLYReflection

public section

/-! # Lemma 3.4 of [Jas26b] for the complex derivative of the circle map

`A` is holomorphic near the unit circle and semiconjugates: `A (exp g₁) = exp g` near the axis, inside
the strip. Then `‖A'‖ ≤ 2 exp(12π/x₀)` at every point of the unit circle, and in terms of `L`,
`log ‖A'‖ ≤ (12π + 1)(1 + L)`. What remains unformalized is the construction of `g` and `g₁` from the
annular cover. -/

open Set Filter Topology Complex Metric
open scoped Real

namespace GeneralMultibrot.UnboundedPLYHarnack

namespace Lift
variable {G : ℂ → ℂ} {x₀ ε T : ℝ} (H : Lift G x₀ ε T)
include H

lemma diffAt_axis (y : ℝ) : DifferentiableAt ℂ G (y * I) := by
  have := H.x₀_pos
  have := H.ε_pos
  exact H.diffAt (by simp; linarith) (by simp; linarith)

/-- On the axis the derivative is real. -/
lemma deriv_im_eq_zero (y : ℝ) : (deriv G (y * I)).im = 0 := by
  have h2 : HasDerivAt (fun z : ℂ => z * I) I (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).mul_const I
  have h3 := (HasDerivAt.comp (y : ℂ) (H.diffAt_axis y).hasDerivAt h2).real_of_complex
  have e1 : (fun x : ℝ => ((G ∘ fun z : ℂ => z * I) x).re) = fun _ => 0 := by
    ext x; exact H.re_zero _ (by simp)
  rw [e1] at h3
  have := h3.unique (hasDerivAt_const y (0 : ℝ))
  simpa using this

lemma norm_deriv_eq (y : ℝ) : ‖deriv G (y * I)‖ = (deriv G (y * I)).re := by
  have hpos : 0 < (deriv G (y * I)).re := by
    have hT := H.T_pos
    exact lt_of_lt_of_le (by positivity) (H.deriv_bounds y).1
  have e : deriv G (y * I) = ((deriv G (y * I)).re : ℂ) :=
    Complex.ext (by simp) (by simp [H.deriv_im_eq_zero y])
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by simpa using hpos.le), ofReal_re]

lemma norm_exp_axis (y : ℝ) : ‖exp (G (y * I))‖ = 1 := by
  rw [Complex.norm_exp, H.re_zero _ (by simp), Real.exp_zero]

/-- The boundary values `exp (G (iy))` fill the unit circle. -/
lemma surj_circle {w : ℂ} (hw : ‖w‖ = 1) : ∃ y : ℝ, exp (G (y * I)) = w := by
  have hT := H.T_pos
  let v : ℝ → ℝ := fun y => (G (y * I)).im
  have hv : Continuous v :=
    continuous_iff_continuousAt.2 fun y => (H.hasDerivAt_im y).continuousAt
  have hvT : v T = v 0 + 2 * π := by
    have h := H.period 0 (by simpa using H.ε_pos) (by simpa using H.x₀_pos)
    simp only [v]
    rw [zero_add] at h
    rw [h]; simp
  -- a point of the arc with the argument of `w`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v 0 ≤ arg w + n * (2 * π) ∧ arg w + n * (2 * π) ≤ v 0 + 2 * π := by
    have hp := Real.two_pi_pos
    refine ⟨⌈(v 0 - arg w) / (2 * π)⌉, ?_, ?_⟩
    · have := Int.le_ceil ((v 0 - arg w) / (2 * π))
      rw [div_le_iff₀ hp] at this; linarith
    · have := Int.ceil_lt_add_one ((v 0 - arg w) / (2 * π))
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp] at this; linarith
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc hT.le hv.continuousOn
    (show arg w + n * (2 * π) ∈ Icc (v 0) (v T) from ⟨hn.1, by rw [hvT]; exact hn.2⟩)
  refine ⟨y, ?_⟩
  have e : G (y * I) = arg w * I + n * (2 * π * I) := by
    apply Complex.ext
    · rw [H.re_zero _ (by simp)]; simp
    · change v y = _; rw [hy]; simp
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have := norm_mul_exp_arg_mul_I w
  rwa [hw, ofReal_one, one_mul] at this

end Lift

/-- A function differentiable at `s` that vanishes just to the right of `s` has zero derivative. -/
lemma deriv_eq_zero_of_right {D : ℂ → ℂ} {s : ℂ} (hD : DifferentiableAt ℂ D s)
    (h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, D (s + t) = 0) : D s = 0 ∧ deriv D s = 0 := by
  have hline : Tendsto (fun t : ℝ => s + (t : ℂ)) (𝓝[>] 0) (𝓝 s) := by
    have : Continuous fun t : ℝ => s + (t : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : D s = 0 := tendsto_nhds_unique (hD.continuousAt.tendsto.comp hline)
    (tendsto_const_nhds.congr' (h0.mono fun t ht => ht.symm))
  refine ⟨hs, ?_⟩
  have h1 : HasDerivAt (fun z : ℂ => s + z) 1 ((0 : ℝ) : ℂ) := (hasDerivAt_id _).const_add s
  have h2 : HasDerivAt D (deriv D s) (s + ((0 : ℝ) : ℂ)) := by simpa using hD.hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => D (s + t)) (deriv D s) 0 := by
    simpa using (HasDerivAt.comp ((0 : ℝ) : ℂ) h2 h1).comp_ofReal
  refine tendsto_nhds_unique h3.tendsto_slope_zero_right (tendsto_const_nhds.congr' ?_)
  filter_upwards [h0] with t ht
  simp [ht, hs]

/-- **Lemma 3.4** for the complex derivative, on the whole unit circle. -/
theorem norm_deriv_circle_le_degree {D : ℝ} (hD : 0<D) {g g₁ A : ℂ → ℂ} {x₀ : ℝ} (H : Half g x₀ (2 * π))
    (H₁ : Half g₁ x₀ (2 * π * D)) (hA : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableAt ℂ A w)
    (hrel : ∃ δ > 0, ∀ s : ℂ, 0 < s.re → s.re < δ → A (exp (g₁ s)) = exp (g s))
    {w : ℂ} (hw : ‖w‖ = 1) : ‖A w‖ = 1 ∧ 0 < ‖deriv A w‖ ∧
      ‖deriv A w‖ ≤ D * Real.exp (4 * π * (1+D) / x₀) := by
  obtain ⟨G, hG, hGe⟩ := H.exists_lift
  obtain ⟨G₁, hG₁, hGe₁⟩ := H₁.exists_lift
  obtain ⟨δ, hδ, hrel⟩ := hrel
  obtain ⟨y, rfl⟩ := hG₁.surj_circle hw
  set s : ℂ := y * I with hs
  have hA' := (hA _ hw).hasDerivAt
  have d1 := (hG₁.diffAt_axis y).hasDerivAt.cexp
  have d2 := (hG.diffAt_axis y).hasDerivAt.cexp
  have dc : HasDerivAt (fun z => A (exp (G₁ z)))
      (deriv A (exp (G₁ s)) * (exp (G₁ s) * deriv G₁ s)) s := HasDerivAt.comp s hA' d1
  have dD := dc.sub d2
  obtain ⟨hv, hd⟩ := deriv_eq_zero_of_right dD.differentiableAt (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t h1 h2
    have hre : (s + t).re = t := by simp [hs]
    have h1' : 0 < (s + t).re := by rw [hre]; exact h1
    have h2' : (s + t).re < δ := by rw [hre]; exact h2
    change A (exp (G₁ (s + t))) - exp (G (s + t)) = 0
    rw [hGe₁ _ h1', hGe _ h1', hrel _ h1' h2', sub_self])
  rw [dD.deriv, sub_eq_zero] at hd
  have hv' : A (exp (G₁ s)) = exp (G s) := sub_eq_zero.1 hv
  have hn := congrArg norm hd
  rw [norm_mul, norm_mul, norm_mul, hG₁.norm_exp_axis, hG.norm_exp_axis, one_mul, one_mul,
    hG.norm_deriv_eq, hG₁.norm_deriv_eq] at hn
  obtain ⟨l, u⟩ := hG.deriv_bounds y
  obtain ⟨l₁, -⟩ := hG₁.deriv_bounds y
  have hpi := Real.pi_pos
  have e1 : 2 * π / (2 * π) = 1 := by field_simp
  have e2 : 2 * π / (2 * π * D) = 1 / D := by field_simp
  rw [e1, one_mul] at l u
  rw [e2] at l₁
  set a' := ‖deriv A (exp (G₁ s))‖
  have ha0 : 0 ≤ a' := norm_nonneg _
  have hg0 : 0 < (deriv G (y * I)).re := lt_of_lt_of_le (Real.exp_pos _) l
  refine ⟨by rw [hv']; exact hG.norm_exp_axis y, ?_, ?_⟩
  · rcases ha0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hn; linarith
    · exact h
  let U:=2 * (2 * π) / x₀
  let V:=2 * (2 * π * D) / x₀
  have h4 : a' * (1/D * Real.exp (-V)) ≤ Real.exp U :=
    (mul_le_mul_of_nonneg_left l₁ ha0).trans (hn.le.trans u)
  have h5 : Real.exp (4 * π * (1+D) / x₀)=Real.exp U*Real.exp V := by
    rw [← Real.exp_add]; congr 1; unfold U V; ring
  have hE : Real.exp (-V)*Real.exp V=1 := by rw [← Real.exp_add];simp
  rw [h5]
  calc a' = D*(a'*(1/D*Real.exp (-V)))*Real.exp V := by
        rw [show D*(a'*(1/D*Real.exp (-V)))*Real.exp V=a'*(Real.exp (-V)*Real.exp V) by field_simp,hE,mul_one]
    _≤D*Real.exp U*Real.exp V := by gcongr
    _=D*(Real.exp U*Real.exp V) := by ring

/-- Degree-general circle derivative bound in geometric loop length L.
No construction of the logarithmic strip lifts is presumed here. -/
theorem lemma_3_4_degree {D:ℝ} (hD:1≤D) {g g₁ A:ℂ→ℂ} {L x₀:ℝ} (hL:0≤L)
    (hx₀:x₀=if L=0 then 1 else min 1 (π^2/L))
    (H:Half g x₀ (2*π)) (H₁:Half g₁ x₀ (2*π*D))
    (hA:∀ w:ℂ,‖w‖=1→DifferentiableAt ℂ A w)
    (hrel:∃ δ>0,∀ s:ℂ,0<s.re→s.re<δ→A (exp (g₁ s))=exp (g s))
    {w:ℂ} (hw:‖w‖=1) :
    0<‖deriv A w‖ ∧ Real.log ‖deriv A w‖≤(Real.log D+4*π*(1+D))*(1+L) := by
  obtain ⟨_,h0,h1⟩:=norm_deriv_circle_le_degree (zero_lt_one.trans_le hD) H H₁ hA hrel hw
  refine ⟨h0,?_⟩
  have hx:1/x₀≤1+L/π^2:=by
    rw [hx₀]
    split_ifs with h
    · simp [h]
    · have hL':0<L:=lt_of_le_of_ne hL (Ne.symm h)
      rcases min_choice 1 (π^2/L) with hh|hh <;> rw [hh]
      · simp;positivity
      · rw [one_div_div];linarith
  have hlog:=Real.log_le_log h0 h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have h2 : 4*π*(1+D)/x₀≤4*π*(1+D)*(1+L/π^2) := by
    rw [div_eq_mul_one_div];gcongr
  have h3 : L/π^2≤L:=div_le_self hL (by nlinarith [Real.pi_gt_three])
  have h4 : 4*π*(1+D)*(1+L/π^2)≤4*π*(1+D)*(1+L):=by gcongr
  have h5 : Real.log D≤Real.log D*(1+L):=by nlinarith [Real.log_nonneg hD,mul_nonneg (Real.log_nonneg hD) hL]
  nlinarith

/-- Chain rule for the actual holomorphic external circle map. -/
theorem log_deriv_iterate_le {A:ℂ→ℂ} {c:ℝ}
    (hA:∀ w:ℂ,‖w‖=1→DifferentiableAt ℂ A w)
    (hA1:∀ w:ℂ,‖w‖=1→‖A w‖=1) (h0:∀ w:ℂ,‖w‖=1→0<‖deriv A w‖)
    (hc:∀ w:ℂ,‖w‖=1→Real.log ‖deriv A w‖≤c) (n:ℕ) {w:ℂ} (hw:‖w‖=1) :
    ‖A^[n] w‖=1 ∧ ∃ d:ℂ,HasDerivAt A^[n] d w ∧ 0<‖d‖ ∧ Real.log ‖d‖≤n*c := by
  induction n with
  | zero=>exact ⟨hw,1,hasDerivAt_id w,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨h1,d,hd,hd0,hdl⟩:=ih
    rw [Function.iterate_succ']
    refine ⟨hA1 _ h1,_,(hA _ h1).hasDerivAt.comp w hd,?_,?_⟩
    · rw [norm_mul];exact mul_pos (h0 _ h1) hd0
    · rw [norm_mul,Real.log_mul (h0 _ h1).ne' hd0.ne'];push_cast;linarith [hc _ h1]

end GeneralMultibrot.UnboundedPLYHarnack
