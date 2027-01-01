/-
SPDX-License-Identifier: Apache-2.0
Degree-neutral strip maximum principle from Kurik, mandelbrot-mlc,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/SurfaceTrimA.lean §1 and MLC/AlignWeightA.lean §1.
Actual conformal quadrilateral vertical relative-height comparison;
this permits uniformly thin *cutoff* endpoints, with no finite real
endpoint limit, no boundary LC, and no classwise compactness trick.
-/
module
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalQuadIntegralD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real Classical
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveStripRelativeHeight
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 3500000
/-! ## 1. A maximum principle in the strip -/

/-- Uniformity along a compact set of a horizontal line. -/
lemma tube {h y₀ : ℝ} {s : Set ℝ} (hs : IsCompact s) {Q : ℂ → Prop} (H : ∀ x ∈ s, ∀ᶠ z in 𝓝[S h] ((x : ℂ) + y₀ * I), Q z) :
    ∃ r > 0, ∀ z ∈ S h, z.re ∈ s → |z.im - y₀| < r → Q z := by
  refine hs.induction_on (p := fun s => ∃ r > 0, ∀ z ∈ S h, z.re ∈ s → |z.im - y₀| < r → Q z) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r, hr, h1⟩; exact ⟨r, hr, fun z hz h2 h3 => h1 z hz (hst h2) h3⟩
  · rintro s t ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
    refine ⟨min r r', lt_min hr hr', fun z hz h3 h4 => ?_⟩
    rcases h3 with h3 | h3
    · exact h1 z hz h3 (h4.trans_le (min_le_left _ _))
    · exact h2 z hz h3 (h4.trans_le (min_le_right _ _))
  · intro x hx
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (H x hx)
    refine ⟨Metric.ball x (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), ε / 2, by positivity, fun z hz h2 h3 => h1 ⟨?_, hz⟩⟩
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, Real.dist_eq] at h2
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (z - ((x : ℂ) + y₀ * I)).re = z.re - x := by simp
    have e2 : (z - ((x : ℂ) + y₀ * I)).im = z.im - y₀ := by simp
    rw [e1, e2]; linarith

/-- A bounded harmonic function on the strip with values at most 1 and boundary values 0 on the real line lies below `Im z / h`. -/
theorem im_le {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (S h)) (h1 : ∀ z ∈ S h, (f z).im ≤ 1)
    (h0 : ∀ x : ℝ, Tendsto (fun z => (f z).im) (𝓝[S h] x) (𝓝 0)) {z₀ : ℂ} (hz₀ : z₀ ∈ S h) : (f z₀).im ≤ z₀.im / h := by
  -- it suffices to bound a perturbation
  set b : ℂ → ℝ := fun z => Real.cosh (z.re / h) * Real.cos (z.im / h - 1 / 2) with hb
  have hcos : ∀ z ∈ S h, 1 / 2 ≤ Real.cos (z.im / h - 1 / 2) := by
    intro z hz
    have e1 : 0 < z.im / h := div_pos hz.1 hh
    have e2 : z.im / h < 1 := (div_lt_one hh).2 hz.2
    have := Real.one_sub_sq_div_two_le_cos (x := z.im / h - 1 / 2)
    nlinarith
  have hcosh : ∀ x : ℝ, |x| / 2 ≤ Real.cosh x := by
    intro x
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.add_one_le_exp |x|
    have := Real.exp_pos (-|x|)
    linarith
  have key : ∀ ε > 0, ∀ δ > 0, δ < 1 → (f z₀).im - z₀.im / h - ε * b z₀ ≤ δ := by
    intro ε hε δ hδ hδ1
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |z₀.re| + 1 + 4 * h / ε := ⟨_, rfl⟩
    have hX0 : |z₀.re| < X := by rw [hX]; have : 0 < 4 * h / ε := by positivity
                                 linarith
    have hXp : 0 < X := (abs_nonneg _).trans_lt hX0
    obtain ⟨r, hr, hr1⟩ := tube (h := h) (y₀ := 0) (s := Icc (-X) X) isCompact_Icc (Q := fun z => (f z).im < δ) fun x _ => by
      simpa using (h0 x).eventually_lt_const hδ
    obtain ⟨y₁, hy1, hy1'⟩ := exists_between (lt_min hr hz₀.1)
    obtain ⟨y₂, hy2, hy2'⟩ := exists_between (max_lt (show h * (1 - δ) < h by nlinarith) hz₀.2)
    rw [lt_min_iff] at hy1'
    rw [max_lt_iff] at hy2
    let R : Set ℂ := Ioo (-X) X ×ℂ Ioo y₁ y₂
    have hRc : closure R = Icc (-X) X ×ℂ Icc y₁ y₂ := by
      rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith [hy1'.2, hy2.2])]
    have hRS : closure R ⊆ S h := by
      rw [hRc]; rintro z ⟨_, h3⟩; exact ⟨hy1.trans_le h3.1, h3.2.trans_lt hy2'⟩
    let g : ℂ → ℂ := fun z => -I * f z + I * z / h - ε * Complex.cosh (z / h - I / 2)
    have hg : ∀ z, (g z).re = (f z).im - z.im / h - ε * b z := by
      intro z
      have e1 : z / h - I / 2 = ((z.re / h : ℝ) : ℂ) + ((z.im / h - 1 / 2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have e2 : (Complex.cosh (z / h - I / 2)).re = b z := by
        rw [e1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, hb]
        simp [← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin, -Complex.ofReal_div, -Complex.ofReal_sub]
      have e3 : (I * z / h).re = -(z.im / h) := by rw [Complex.div_ofReal_re]; simp [neg_div]
      simp only [g, Complex.sub_re, Complex.add_re, e3, Complex.re_ofReal_mul, e2]
      simp; ring
    have hgd : DifferentiableOn ℂ g (S h) := by
      refine ((hf.const_mul (-I)).add ?_).sub ?_ <;> fun_prop
    have hG : ‖cexp (g z₀)‖ ≤ Real.exp δ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := R) (f := fun z => cexp (g z)) ?_ ?_ ?_ ?_
      · exact (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
      · exact DifferentiableOn.diffContOnCl ((hgd.mono hRS).cexp)
      · intro z hz
        have hzc := frontier_subset_closure hz
        have hzS := hRS hzc
        rw [Complex.norm_exp, Real.exp_le_exp, hg]
        have hbn : 0 ≤ ε * b z := mul_nonneg hε.le (mul_nonneg (Real.cosh_pos _).le (by linarith [hcos z hzS]))
        have hzp : 0 < z.im / h := div_pos hzS.1 hh
        rw [hRc] at hzc
        have hzn : z ∉ R := by
          have : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
          rw [this.frontier_eq] at hz; exact hz.2
        by_cases c1 : z.im = y₁
        · have := hr1 z hzS hzc.1 (by rw [c1, sub_zero, abs_of_pos hy1]; exact hy1'.1)
          linarith
        by_cases c2 : z.im = y₂
        · have e1 : 1 - δ < z.im / h := by rw [lt_div_iff₀ hh, c2]; linarith [hy2.1]
          linarith [h1 z hzS]
        have c3 : |z.re| = X := by
          have h4 := hzc.1; have h5 := hzc.2
          simp only [mem_preimage, mem_Icc] at h4 h5
          by_contra hne
          have h6 : |z.re| < X := lt_of_le_of_ne (abs_le.2 h4) hne
          exact hzn ⟨abs_lt.1 h6, lt_of_le_of_ne h5.1 (Ne.symm c1), lt_of_le_of_ne h5.2 c2⟩
        have e1 := hcosh (z.re / h)
        rw [abs_div, c3, abs_of_pos hh] at e1
        have e2 : 2 / ε ≤ X / h / 2 := by
          have : 4 * h / ε ≤ X := by rw [hX]; linarith [abs_nonneg z₀.re]
          calc 2 / ε = (4 * h / ε) / h / 2 := by field_simp; norm_num
            _ ≤ _ := by gcongr
        have e3 : 1 ≤ ε * b z := by
          have h5 : 2 / ε * (1 / 2) ≤ b z := mul_le_mul (e2.trans e1) (hcos z hzS) (by norm_num) (Real.cosh_pos _).le
          calc (1 : ℝ) = ε * (2 / ε * (1 / 2)) := by field_simp
            _ ≤ _ := by gcongr
        linarith [h1 z hzS]
      · exact subset_closure ⟨abs_lt.1 hX0, hy1'.2, hy2.2⟩
    rw [Complex.norm_exp, Real.exp_le_exp, hg] at hG
    exact hG
  -- let the perturbation tend to zero
  have hb0 : 0 ≤ b z₀ := mul_nonneg (Real.cosh_pos _).le (by linarith [hcos z₀ hz₀])
  by_contra hcon
  push Not at hcon
  set d := (f z₀).im - z₀.im / h
  have hd : 0 < d := by simp only [d]; linarith
  have hd1 : d ≤ 1 := by have := h1 z₀ hz₀; have : 0 < z₀.im / h := div_pos hz₀.1 hh
                         simp only [d]; linarith
  have := key (d / (4 * (b z₀ + 1))) (by positivity) (d / 4) (by positivity) (by linarith)
  have h3 : d / (4 * (b z₀ + 1)) * b z₀ ≤ d / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  change d - _ ≤ _ at this
  linarith


/-- Actual canonical quadrilateral vertical height is controlled by
the distance to the initial lower collar, uniformly for all real
parts and arbitrary physical homotopy classes. -/
theorem actual_quad_relative_height {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(a:Arc P h)(R:Rec a):
    (∀z∈S (h a.e),(R.Ψ z).im≤z.im/h a.e)∧
    (∀z∈S (h a.e),1-(R.Ψ z).im≤(a.T z).im/h a.f):=by
  have hl:∀z∈S (h a.e),(R.Ψ z).im≤z.im/h a.e:=fun z hz=>
    im_le (H.pos _) R.q.d' (fun w hw=>(R.q.m' hw).2.2.le) R.q.bot hz
  obtain ⟨r,hrc,hra,hr,hR,_⟩:=actual_far_boundary_both H a
  let G:ℂ→ℂ:=fun w=>I-R.Ψ (a.T' w)
  have hGd:DifferentiableOn ℂ G (S (h a.f)):=(differentiableOn_const _).sub (R.q.d'.comp a.L.d' a.L.m')
  have hG1(w:ℂ)(hw:w∈S (h a.f)):(G w).im≤1:=by
    simp only [G,Complex.sub_im,Complex.I_im]
    linarith [(R.q.m' (a.L.m' hw)).2.1]
  have hG0(x:ℝ):Tendsto (fun w=>(G w).im) (𝓝[S (h a.f)] (x:ℂ)) (𝓝 0):=by
    have hJ:r x∈Ioo R.lo R.hi:=R.J_eq ▸ hr (mem_univ x)
    have hT:=(R.q.top _ hJ).comp (hR x)
    have hT':Tendsto (fun w=>1-(R.Ψ (a.T' w)).im) (𝓝[S (h a.f)] (x:ℂ)) (𝓝 (1-1)):=tendsto_const_nhds.sub hT
    simpa [G] using hT'
  refine ⟨hl,fun z hz=>?_⟩
  have hS:=im_le (H.pos a.f) hGd hG1 hG0 (a.L.m hz)
  simpa only [G,Complex.sub_im,Complex.I_im,a.L.l _ hz] using hS

end GeneralMultibrot.ActualPrimitiveStripRelativeHeight
