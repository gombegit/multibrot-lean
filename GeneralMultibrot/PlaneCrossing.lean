module

public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.TopologyCore
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-! Degree-independent planar crossing lemma, adapted verbatim in mathematical
content from KaarelKurik/mandelbrot-mlc MLC/Crossing.lean at pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). This proves the
rectangle crossing used for actual unbounded satellite barriers, without
postulating a Jordan curve theorem. -/

open Set Filter Topology Metric Complex
open scoped Real unitInterval

namespace GeneralMultibrot.PlaneCrossing

/-! ## Plane topology: two crossings of a rectangle meet -/

/-- A continuous real function with `cos ≥ 0` that starts in `[-π/2, π/2]` stays there. -/
lemma stay {g : I → ℝ} (hg : Continuous g) (hc : ∀ t, 0 ≤ Real.cos (g t)) {t₀ : I}
    (h0 : |g t₀| ≤ π / 2) (t : I) : |g t| ≤ π / 2 := by
  have hpi := Real.pi_pos
  have hr : (range g).OrdConnected := (isPreconnected_range hg).ordConnected
  rw [abs_le] at h0 ⊢
  constructor
  · by_contra h
    push Not at h
    have hm : max (g t) (-π) ∈ range g :=
      hr.out (mem_range_self t) (mem_range_self t₀) ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    obtain ⟨u, hu⟩ := hm
    have h1 := hc u
    rw [hu, ← Real.cos_add_two_pi] at h1
    have h2 : -π ≤ max (g t) (-π) := le_max_right _ _
    have h3 : max (g t) (-π) < -(π / 2) := max_lt h (by linarith)
    exact absurd h1 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)))
  · by_contra h
    push Not at h
    have hm : min (g t) π ∈ range g :=
      hr.out (mem_range_self t₀) (mem_range_self t) ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
    obtain ⟨u, hu⟩ := hm
    have h1 := hc u
    rw [hu] at h1
    have h2 : min (g t) π ≤ π := min_le_right _ _
    have h3 : π / 2 < min (g t) π := lt_min h (by linarith)
    exact absurd h1 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h3 (by linarith)))

/-- Two paths, one from left to right and one from below to above, meet. The proof lifts the difference
through `exp` and follows its argument around the boundary of the square. -/
theorem paths_meet {γ δ : I → ℂ} (hγ : Continuous γ) (hδ : Continuous δ)
    (h1 : ∀ t, (γ 0).re ≤ (δ t).re) (h2 : ∀ t, (δ t).re ≤ (γ 1).re)
    (h3 : ∀ s, (δ 0).im ≤ (γ s).im) (h4 : ∀ s, (γ s).im ≤ (δ 1).im) : ∃ s t, γ s = δ t := by
  by_contra hne
  push Not at hne
  have hpi := Real.pi_pos
  let F : C(I × I, ℂ) := ⟨fun x => γ x.1 - δ x.2, by fun_prop⟩
  have hF : ∀ x, F x ≠ 0 := fun x => sub_ne_zero.2 (hne _ _)
  obtain ⟨L, hL⟩ : ∃ L : C(I × I, ℂ), ∀ x, exp (L x) = F x := by
    let r : C(ℝ × ℝ, I × I) := ⟨fun x => (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2),
      by fun_prop⟩
    obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (F.comp r)
      (a₀ := (0, 0)) (e₀ := log (F (r (0, 0)))) (exp_log (hF _)) (fun x => hF (r x))
    refine ⟨L.comp ⟨fun x : I × I => ((x.1 : ℝ), (x.2 : ℝ)), by fun_prop⟩, fun x => ?_⟩
    have := congrFun hL ((x.1 : ℝ), (x.2 : ℝ))
    simpa [r] using this
  -- the argument, normalized at the corner `(0,0)`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, -π < (L (0, 0)).im - k * (2 * π) ∧ (L (0, 0)).im - k * (2 * π) ≤ π := by
    have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) (L (0, 0)).im
    refine ⟨toIocDiv Real.two_pi_pos (-π) (L (0, 0)).im, ?_⟩
    rw [toIocMod, zsmul_eq_mul] at h
    exact ⟨h.1, h.2.trans (by linarith)⟩
  let B : I × I → ℝ := fun x => (L x).im - k * (2 * π)
  have hB : Continuous B := by fun_prop
  have hre : ∀ x, (F x).re = Real.exp (L x).re * Real.cos (B x) := fun x => by
    rw [← hL, exp_re, Real.cos_sub_int_mul_two_pi]
  have him : ∀ x, (F x).im = Real.exp (L x).re * Real.sin (B x) := fun x => by
    rw [← hL, exp_im, Real.sin_sub_int_mul_two_pi]
  have c1 : ∀ t, Real.cos (B (0, t)) ≤ 0 := fun t => by
    have : (F (0, t)).re ≤ 0 := by simpa [F] using h1 t
    rw [hre] at this; exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  have c2 : ∀ t, 0 ≤ Real.cos (B (1, t)) := fun t => by
    have : 0 ≤ (F (1, t)).re := by simpa [F] using h2 t
    rw [hre] at this; exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
  have c3 : ∀ s, 0 ≤ Real.sin (B (s, 0)) := fun s => by
    have : 0 ≤ (F (s, 0)).im := by simpa [F] using h3 s
    rw [him] at this; exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
  have c4 : ∀ s, Real.sin (B (s, 1)) ≤ 0 := fun s => by
    have : (F (s, 1)).im ≤ 0 := by simpa [F] using h4 s
    rw [him] at this; exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  -- corner (0,0): argument in [π/2, π]
  have a0 : 0 ≤ B (0, 0) := by
    by_contra h; push Not at h
    exact absurd (c3 0) (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt h hk.1))
  have a1 : π / 2 ≤ B (0, 0) := by
    by_contra h; push Not at h
    exact absurd (c1 0) (not_le.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩))
  have a2 : B (0, 0) ≤ π := hk.2
  -- lower side
  have b1 := stay (g := fun s => B (s, 0) - π / 2) (by fun_prop)
    (fun s => by rw [Real.cos_sub_pi_div_two]; exact c3 s) (t₀ := 0)
    (by rw [abs_le]; constructor <;> linarith) 1
  rw [abs_le] at b1
  have b2 : B (1, 0) ≤ π / 2 := by
    by_contra h; push Not at h
    exact absurd (c2 0) (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)))
  -- right side
  have d1 := stay (g := fun t => B (1, t)) (by fun_prop) c2 (t₀ := 0)
    (by rw [abs_le]; constructor <;> linarith) 1
  rw [abs_le] at d1
  have d2 : B (1, 1) ≤ 0 := by
    by_contra h; push Not at h
    exact absurd (c4 1) (not_le.2 (Real.sin_pos_of_pos_of_lt_pi h (by linarith)))
  -- upper side
  have e1 := stay (g := fun s => B (s, 1) + π / 2) (by fun_prop)
    (fun s => by rw [Real.cos_add_pi_div_two]; linarith [c4 s]) (t₀ := 1)
    (by rw [abs_le]; constructor <;> linarith) 0
  rw [abs_le] at e1
  -- left side
  have f1 := stay (g := fun t => B (0, t) - π) (by fun_prop)
    (fun t => by rw [Real.cos_sub_pi]; linarith [c1 t]) (t₀ := 0)
    (by rw [abs_le]; constructor <;> linarith) 1
  rw [abs_le] at f1
  linarith [f1.1, e1.2]

/-- The nearest-point retraction to a rectangle. -/
noncomputable def clamp (a b c d : ℝ) (z : ℂ) : ℂ := ⟨max a (min b z.re), max c (min d z.im)⟩

lemma continuous_clamp (a b c d : ℝ) : Continuous (clamp a b c d) := by
  have : clamp a b c d = fun z : ℂ => ((max a (min b z.re) : ℝ) : ℂ) + (max c (min d z.im) : ℝ) * Complex.I := by
    ext z; exact Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

lemma clamp_of_mem {a b c d : ℝ} {z : ℂ} (h : z ∈ Icc a b ×ℂ Icc c d) : clamp a b c d z = z := by
  obtain ⟨h1, h2⟩ := h
  simp only [mem_preimage, mem_Icc] at h1 h2
  apply Complex.ext <;> simp [clamp, h1.1, h1.2, h2.1, h2.2]

lemma clamp_mem {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (z : ℂ) :
    clamp a b c d z ∈ Icc a b ×ℂ Icc c d :=
  ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩

/-- **The crossing lemma.** In a closed rectangle, a connected set `K` that meets both vertical sides and a
path that joins the horizontal sides inside the rectangle intersect. (The paper deduces this from the Jordan
curve theorem, for compact `K` that does not meet the horizontal sides; neither is needed.) -/
theorem crossing {a b c d : ℝ} {K : Set ℂ} (hK : IsPreconnected K)
    (hKR : K ⊆ Icc a b ×ℂ Icc c d) (hl : ∃ z ∈ K, z.re = a) (hr : ∃ z ∈ K, z.re = b)
    {S : Set ℂ} (hS : S ⊆ Icc a b ×ℂ Icc c d) {x y : ℂ} (hx : x.im = c) (hy : y.im = d)
    (hxy : JoinedIn S x y) : (K ∩ S).Nonempty := by
  obtain ⟨δ, hδ⟩ := hxy
  by_contra hKS
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hKS
  obtain ⟨z₀, hz₀, hz₀a⟩ := hl
  obtain ⟨z₁, hz₁, hz₁b⟩ := hr
  have hab : a ≤ b := by have := (hKR hz₀).1; simp only [mem_preimage, mem_Icc] at this; linarith
  have hcd : c ≤ d := by have := (hKR hz₀).2; simp only [mem_preimage, mem_Icc] at this; linarith
  -- a neighbourhood of `K` whose retraction to the rectangle misses the path
  let V : Set ℂ := (clamp a b c d) ⁻¹' (range δ)ᶜ
  have hV : IsOpen V := (isCompact_range δ.continuous).isClosed.isOpen_compl.preimage
    (continuous_clamp a b c d)
  have hKV : K ⊆ V := fun z hz => by
    change clamp a b c d z ∉ range δ
    rw [clamp_of_mem (hKR hz)]
    rintro ⟨t, rfl⟩
    exact Set.disjoint_left.1 hKS hz (hδ t)
  have hC : IsOpen (connectedComponentIn V z₀) := hV.connectedComponentIn
  have hCc : IsConnected (connectedComponentIn V z₀) :=
    isConnected_connectedComponentIn_iff.2 (hKV hz₀)
  have hsub := hK.subset_connectedComponentIn hz₀ hKV
  obtain ⟨γ, hγ⟩ := (hC.isConnected_iff_isPathConnected.1 hCc).joinedIn z₀ (hsub hz₀) z₁ (hsub hz₁)
  have hδR := fun t => hS (hδ t)
  have hγR := fun t => clamp_mem hab hcd (γ t)
  simp only [Complex.mem_reProdIm, mem_Icc] at hδR hγR
  obtain ⟨s, t, hst⟩ := paths_meet (γ := fun s => clamp a b c d (γ s)) (δ := δ)
    ((continuous_clamp a b c d).comp γ.continuous) δ.continuous
    (fun t => by simp only [γ.source]; rw [clamp_of_mem (hKR hz₀), hz₀a]; exact (hδR t).1.1)
    (fun t => by simp only [γ.target]; rw [clamp_of_mem (hKR hz₁), hz₁b]; exact (hδR t).1.2)
    (fun s => by rw [δ.source, hx]; exact (hγR s).2.1)
    (fun s => by rw [δ.target, hy]; exact (hγR s).2.2)
  exact connectedComponentIn_subset _ _ (hγ s) ⟨t, hst.symm⟩

end GeneralMultibrot.PlaneCrossing
