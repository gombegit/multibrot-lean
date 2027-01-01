/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/AnnulA.lean §§2–3,
Apache-2.0. Equivariant strip map's real-end classification and actual
onto-low-collar result, plus exact mean-monodromy identity.
-/
module
public import GeneralMultibrot.CanonicalCollarDeck
public import GeneralMultibrot.BoundedCoverWidth
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.CanonicalDeckStrip
abbrev vstrip := vertical
lemma isOpen_vstrip {ρ : ℝ} : IsOpen (vstrip ρ) := vertical_open ρ
lemma convex_vstrip {h : ℝ} : Convex ℝ (vstrip h) := vertical_convex h
lemma one_lt_exp_of {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) : 1 < ‖exp ζ‖ := by
  rw [Complex.norm_exp, Real.one_lt_exp_iff]; exact h.1

lemma exp_lt_of {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) : ‖exp ζ‖ < Real.exp ρ := by
  rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 h.2

lemma vstrip_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : vstrip ρ ⊆ vstrip ρ' := fun _ hs => ⟨hs.1, hs.2.trans_le h⟩

lemma exp_add_int_I (s : ℂ) (n : ℤ) : exp (s + n * (2 * π * I)) = exp s := by
  rw [exp_eq_exp_iff_exists_int]; exact ⟨n, rfl⟩

/-! ## 2. The end of the strip -/

/-- `Ψ` maps the strip `0 < Re ζ < ρ` into the strip `Re s ∈ J`, commutes with `2πi`, and is open. -/
structure Eqv (J : Set ℝ) (ρ : ℝ) (Ψ : ℂ → ℂ) : Prop where
  ρ_pos : 0 < ρ
  J_open : IsOpen J
  J_conn : J.OrdConnected
  cont : ContinuousOn Ψ (vstrip ρ)
  maps : ∀ ζ ∈ vstrip ρ, (Ψ ζ).re ∈ J
  opn : ∀ ζ ∈ vstrip ρ, ∀ N ∈ 𝓝 ζ, Ψ '' N ∈ 𝓝 (Ψ ζ)
  eqv : ∀ ζ ∈ vstrip ρ, Ψ (ζ + 2 * π * I) = Ψ ζ + 2 * π * I

lemma add_int_mem {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) (n : ℤ) : ζ + n * (2 * π * I) ∈ vstrip ρ := by
  have : (ζ + n * (2 * π * I)).re = ζ.re := by simp
  change (ζ + n * (2 * π * I)).re ∈ Ioo 0 ρ
  rw [this]; exact h

/-- a translate of `ζ` by a multiple of `2πi` has imaginary part in `[0, 2π]` -/
lemma exists_shift (ζ : ℂ) : ∃ n : ℤ, (ζ + n * (2 * π * I)).im ∈ Icc 0 (2 * π) := by
  have hp := Real.two_pi_pos
  refine ⟨-⌊ζ.im / (2 * π)⌋, ?_⟩
  have h2 := Int.floor_le (ζ.im / (2 * π))
  have h3 := Int.lt_floor_add_one (ζ.im / (2 * π))
  rw [le_div_iff₀ hp] at h2
  rw [div_lt_iff₀ hp] at h3
  have : (ζ + (-⌊ζ.im / (2 * π)⌋ : ℤ) * (2 * π * I)).im = ζ.im - ⌊ζ.im / (2 * π)⌋ * (2 * π) := by simp; ring
  rw [this]; constructor <;> linarith

namespace Eqv
variable {J : Set ℝ} {ρ : ℝ} {Ψ : ℂ → ℂ} (H : Eqv J ρ Ψ)
include H

lemma eqv_int {ζ : ℂ} (h : ζ ∈ vstrip ρ) (n : ℤ) : Ψ (ζ + n * (2 * π * I)) = Ψ ζ + n * (2 * π * I) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := H.eqv _ (add_int_mem h n)
    rw [ih] at this
    push_cast at this ⊢
    rw [show ζ + (n + 1) * (2 * π * I) = ζ + n * (2 * π * I) + 2 * π * I by ring, this]; ring
  | pred n ih =>
    have := H.eqv _ (add_int_mem h (-n - 1))
    push_cast at this ih ⊢
    rw [show ζ + (-n - 1) * (2 * π * I) + 2 * π * I = ζ + -n * (2 * π * I) by ring, ih] at this
    linear_combination -this

/-- `Ψ` tends to the left end. -/
def _root_.GeneralMultibrot.CanonicalDeckStrip.ToLeft (J : Set ℝ) (ρ : ℝ) (Ψ : ℂ → ℂ) : Prop := ∀ x ∈ J, ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re < x

/-- The image of a strip next to the axis contains a strip at the left end of `J`. -/
lemma cover (hl : ToLeft J ρ Ψ) {η : ℝ} (hη : 0 < η) : ∃ x₁ ∈ J, ∀ s : ℂ, s.re ∈ J → s.re < x₁ → ∃ ζ ∈ vstrip η, Ψ ζ = s := by
  have hp := Real.two_pi_pos
  set e := min η ρ / 2 with he
  have hm0 : 0 < min η ρ := lt_min hη H.ρ_pos
  have he0 : 0 < e := by positivity
  have heη : e < η := by have := min_le_left η ρ; linarith
  have heρ : e < ρ := by have := min_le_right η ρ; linarith
  -- the minimum on the line `Re ζ = e`
  have hrect : ∀ a, 0 < a → a ≤ e → Icc a e ×ℂ Icc 0 (2 * π) ⊆ vstrip ρ := fun a ha _ z hz =>
    ⟨ha.trans_le hz.1.1, hz.1.2.trans_lt heρ⟩
  have hLc : IsCompact (Icc e e ×ℂ Icc 0 (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨z₀, hz₀, hmin⟩ := hLc.exists_isMinOn (f := fun ζ => (Ψ ζ).re) ⟨(e : ℂ), by simp [mem_reProdIm, hp.le]⟩
    (continuous_re.comp_continuousOn (H.cont.mono (hrect e he0 le_rfl)))
  have hz₀' := hrect e he0 le_rfl hz₀
  set x₁ := (Ψ z₀).re with hx₁
  have hx₁J : x₁ ∈ J := H.maps _ hz₀'
  have hline : ∀ ζ : ℂ, ζ.re = e → x₁ ≤ (Ψ ζ).re := fun ζ hζ => by
    obtain ⟨n, hn⟩ := exists_shift ζ
    have h1 : ζ ∈ vstrip ρ := ⟨by rw [hζ]; exact he0, by rw [hζ]; exact heρ⟩
    have h2 := hmin (a := ζ + n * (2 * π * I)) ⟨by simp [hζ], hn⟩
    simp only [mem_ofPred_eq, H.eqv_int h1] at h2
    simpa using h2
  refine ⟨x₁, hx₁J, ?_⟩
  set S : Set ℂ := {s | s.re ∈ J ∧ s.re < x₁} with hS
  set A : Set ℂ := Ψ '' vstrip e with hA
  have hSc : IsPreconnected S := by
    have : Convex ℝ S := (H.J_conn.convex.inter (convex_Iio x₁)).linear_preimage Complex.reLm
    exact this.isPreconnected
  have hsub : vstrip e ⊆ vstrip ρ := vstrip_mono heρ.le
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ζ, hζ, rfl⟩
    exact H.opn ζ (hsub hζ) _ (isOpen_vstrip.mem_nhds hζ)
  have key : S ⊆ A := by
    refine hSc.subset_of_closure_inter_subset hAo ?_ ?_
    · obtain ⟨d, hd, hd'⟩ := hl x₁ hx₁J
      set ζ : ℂ := ((min d e / 2 : ℝ) : ℂ) with hζ
      have hm : 0 < min d e := lt_min hd he0
      have h1 : ζ.re = min d e / 2 := by simp [hζ]
      have h2 : ζ ∈ vstrip e := ⟨by rw [h1]; positivity, by rw [h1]; have := min_le_right d e; linarith⟩
      exact ⟨Ψ ζ, ⟨H.maps _ (hsub h2), hd' ζ (hsub h2) (by rw [h1]; have := min_le_left d e; linarith)⟩, ζ, h2, rfl⟩
    · rintro s ⟨hsA, hsJ, hsx⟩
      obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ J, x₀ < s.re := by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 H.J_open _ hsJ
        exact ⟨s.re - ε / 2, hb (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith), by linarith⟩
      obtain ⟨d, hd, hd'⟩ := hl x₀ hx₀
      set a := min d e with ha
      have ha0 : 0 < a := lt_min hd he0
      have hRc : IsCompact (Icc a e ×ℂ Icc 0 (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
      have hIc : IsCompact ((fun ζ => exp (Ψ ζ)) '' (Icc a e ×ℂ Icc 0 (2 * π))) :=
        hRc.image_of_continuousOn (H.cont.mono (hrect a ha0 (min_le_right _ _))).cexp
      have h1 : exp s ∈ (fun ζ => exp (Ψ ζ)) '' (Icc a e ×ℂ Icc 0 (2 * π)) := by
        have h2 : s ∈ closure (A ∩ {z | x₀ < z.re}) :=
          IsOpen.closure_inter (isOpen_lt continuous_const continuous_re) ⟨hsA, hx₀s⟩
        have h3 : exp s ∈ closure (exp '' (A ∩ {z | x₀ < z.re})) := image_closure_subset_closure_image continuous_exp ⟨s, h2, rfl⟩
        refine hIc.isClosed.closure_subset_iff.2 ?_ h3
        rintro _ ⟨_, ⟨⟨ζ, hζ, rfl⟩, hx⟩, rfl⟩
        obtain ⟨n, hn⟩ := exists_shift ζ
        refine ⟨ζ + n * (2 * π * I), ⟨⟨?_, ?_⟩, hn⟩, ?_⟩
        · by_contra! h
          have h4 : ζ.re < d := by
            have h5 : (ζ + n * (2 * π * I)).re = ζ.re := by simp
            rw [h5] at h
            exact h.trans_le (min_le_left _ _)
          exact absurd (hd' ζ (hsub hζ) h4) (not_lt.2 (le_of_lt hx))
        · have h5 : (ζ + n * (2 * π * I)).re = ζ.re := by simp
          rw [h5]; exact hζ.2.le
        · simp only
          rw [H.eqv_int (hsub hζ), exp_add_int_I]
      obtain ⟨ζ, hζ, he'⟩ := h1
      have hζρ := hrect a ha0 (min_le_right _ _) hζ
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he'.symm
      rw [← H.eqv_int hζρ] at hn
      refine ⟨_, ⟨(add_int_mem hζρ n).1, ?_⟩, hn.symm⟩
      have h5 : (ζ + n * (2 * π * I)).re = ζ.re := by simp
      rw [h5]
      refine lt_of_le_of_ne hζ.1.2 fun h => ?_
      have := hline (ζ + n * (2 * π * I)) (by rw [h5, h])
      rw [← hn] at this; linarith
  intro s hs hsx
  obtain ⟨ζ, hζ, h⟩ := key ⟨hs, hsx⟩
  exact ⟨ζ, vstrip_mono heη.le hζ, h⟩

/-- If `Ψ` leaves every compact set, it tends to one of the ends. -/
lemma ends (hc : ∀ C ⊆ J, IsCompact C → ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re ∉ C) :
    ToLeft J ρ Ψ ∨ ∀ x ∈ J, ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → x < (Ψ ζ).re := by
  -- on one side of each level
  have side : ∀ x ∈ J, ∃ η > 0, η ≤ ρ ∧ ((∀ ζ ∈ vstrip η, (Ψ ζ).re < x) ∨ ∀ ζ ∈ vstrip η, x < (Ψ ζ).re) := by
    intro x hx
    obtain ⟨η, hη, h⟩ := hc {x} (singleton_subset_iff.2 hx) isCompact_singleton
    have hm : 0 < min η ρ := lt_min hη H.ρ_pos
    refine ⟨min η ρ, hm, min_le_right _ _, ?_⟩
    have hsub : vstrip (min η ρ) ⊆ vstrip ρ := vstrip_mono (min_le_right _ _)
    have hpre : IsPreconnected ((fun ζ => (Ψ ζ).re) '' vstrip (min η ρ)) :=
      convex_vstrip.isPreconnected.image _ (continuous_re.comp_continuousOn (H.cont.mono hsub))
    have hne : ∀ ζ ∈ vstrip (min η ρ), (Ψ ζ).re ≠ x := fun ζ hζ => h ζ (hsub hζ) (hζ.2.trans_le (min_le_left _ _))
    by_contra! hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨ζ, hζ, he⟩ := hpre.ordConnected.out ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ⟨hb', ha'⟩
    exact hne ζ hζ he
  have pt : ∀ η > 0, ∀ η' > 0, ∃ ζ ∈ vstrip η, ζ ∈ vstrip η' := fun η hη η' hη' => by
    have hm : 0 < min η η' := lt_min hη hη'
    have h1 : (((min η η' / 2 : ℝ)) : ℂ).re = min η η' / 2 := ofReal_re _
    have h2 := min_le_left η η'
    have h3 := min_le_right η η'
    exact ⟨((min η η' / 2 : ℝ) : ℂ), ⟨by rw [h1]; positivity, by rw [h1]; linarith⟩, ⟨by rw [h1]; positivity, by rw [h1]; linarith⟩⟩
  by_cases h : ∀ x ∈ J, ∃ η > 0, η ≤ ρ ∧ ∀ ζ ∈ vstrip η, (Ψ ζ).re < x
  · exact Or.inl fun x hx => by obtain ⟨η, h1, -, h2⟩ := h x hx; exact ⟨η, h1, fun ζ hζ hη => h2 ζ ⟨hζ.1, hη⟩⟩
  right
  push Not at h
  obtain ⟨x₀, hx₀, h0⟩ := h
  obtain ⟨η₀, hη₀, hη₀ρ, h1⟩ := side x₀ hx₀
  have h1 : ∀ ζ ∈ vstrip η₀, x₀ < (Ψ ζ).re := h1.resolve_left fun h => by
    obtain ⟨ζ, hζ, h'⟩ := h0 η₀ hη₀ hη₀ρ; exact absurd (h ζ hζ) (not_lt.2 h')
  intro x hx
  obtain ⟨η, hη, -, h2⟩ := side x hx
  rcases h2 with h2 | h2
  · exfalso
    obtain ⟨d, hd, h3⟩ := hc (Icc x₀ x) (H.J_conn.out hx₀ hx) isCompact_Icc
    obtain ⟨ζ, hζ1, hζ2⟩ := pt (min η₀ d) (lt_min hη₀ hd) η hη
    have h4 := vstrip_mono (min_le_left _ _) hζ1
    exact h3 ζ (vstrip_mono hη₀ρ h4) (hζ1.2.trans_le (min_le_right _ _)) ⟨(h1 ζ h4).le, (h2 ζ hζ2).le⟩
  · exact ⟨η, hη, fun ζ hζ h3 => h2 ζ ⟨hζ.1, h3⟩⟩

/-- the reflected map -/
lemma refl : Eqv (Neg.neg ⁻¹' J) ρ (fun ζ => -(starRingEnd ℂ) (Ψ ζ)) := by
  refine ⟨H.ρ_pos, H.J_open.preimage continuous_neg, ⟨fun x hx y hy z hz => ?_⟩, (continuous_conj.comp_continuousOn H.cont).neg, fun ζ hζ => ?_, fun ζ hζ N hN => ?_, fun ζ hζ => ?_⟩
  · exact H.J_conn.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  · simpa using H.maps ζ hζ
  · have h1 := H.opn ζ hζ N hN
    let r : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)
    have h2 : r '' (Ψ '' N) ∈ 𝓝 (r (Ψ ζ)) := by
      rw [← r.map_nhds_eq]; exact image_mem_map h1
    rw [image_image] at h2
    exact h2
  · rw [H.eqv ζ hζ]
    simp [Complex.conj_ofNat]; ring

end Eqv

/-! ## 3. The means, and the strip -/

lemma mean_shift {J : Set ℝ} (hJ : J.OrdConnected) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (re ⁻¹' J))
    (hw : ∀ s : ℂ, s.re ∈ J → g (s + 2 * π * I) = g s + 2 * π * I) {x x' : ℝ} (hx : x ∈ J) (hx' : x' ∈ J) :
    (∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re) - 2 * π * x = (∫ y in (0 : ℝ)..2 * π, (g (x' + y * I)).re) - 2 * π * x' := by
  have hsub : uIcc x x' ⊆ J := hJ.uIcc_subset hx hx'
  have hrect : uIcc x x' ×ℂ uIcc (0 : ℝ) (2 * π) ⊆ re ⁻¹' J := fun s hs => hsub hs.1
  have h := integral_boundary_rect_eq_zero_of_differentiableOn g (x + (0 : ℝ) * I) (x' + (2 * π : ℝ) * I) (by
    simpa using hg.mono hrect)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at h
  have h1 : ∫ u : ℝ in x..x', g (u + (2 * π : ℝ) * I) = (∫ u : ℝ in x..x', g (u + (0 : ℝ) * I)) + (x' - x) * (2 * π * I) := by
    have e1 : ∀ u ∈ uIcc x x', g (u + (2 * π : ℝ) * I) = g (u + (0 : ℝ) * I) + 2 * π * I := fun u hu => by
      have := hw (u + (0 : ℝ) * I) (by simpa using hsub hu)
      rw [← this]; congr 1; push_cast; ring
    rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_add]
    · simp; ring
    · refine ContinuousOn.intervalIntegrable (hg.continuousOn.comp (by fun_prop) fun u hu => ?_)
      simpa using hsub hu
    · exact intervalIntegrable_const
  rw [h1] at h
  have hi : ∀ a ∈ J, IntervalIntegrable (fun y : ℝ => g (a + y * I)) MeasureTheory.volume 0 (2 * π) := fun a ha =>
    ContinuousOn.intervalIntegrable (hg.continuousOn.comp (by fun_prop) fun u hu => by simpa using ha)
  have hr : ∀ a ∈ J, ∫ y in (0 : ℝ)..2 * π, (g (a + y * I)).re = (∫ y in (0 : ℝ)..2 * π, g (a + y * I)).re := fun a ha =>
    (Complex.reCLM.intervalIntegral_comp_comm (hi a ha))
  rw [hr x hx, hr x' hx']
  have h2 := congrArg Complex.im h
  simp at h2
  linarith

end GeneralMultibrot.CanonicalDeckStrip
