/-
SPDX-License-Identifier: Apache-2.0
Adapted from Kaarel Kurik, mandelbrot-mlc, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, lean/MLC/PrimModel.lean,
sections 1–3 (degree-independent arc and regulated-hull geometry).
Original author attribution and Apache-2.0 license retained in
project PROVENANCE.md and LICENSE. Namespace/imports adapted to the
actual arbitrary-degree development; no quadratic dynamics imported.
-/
module
public import GeneralMultibrot.CenterPhaseJordan

@[expose] public section
set_option autoImplicit true
set_option maxHeartbeats 5000000
section
open Set Filter Topology Metric
namespace GeneralMultibrot.PrimitiveRegulatedCore

/-! ## 1. Arcs -/

/-- `A` is an arc in the plane from `x` to `z` (the point `x` if `x = z`). -/
def Arc (x z : ℂ) (A : Set ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ γ a = x ∧ γ b = z ∧ γ '' Icc a b = A

namespace Arc
variable {x z u v w : ℂ} {A B : Set ℂ}

lemma symm (h : Arc x z A) : Arc z x A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => γ (-t), -b, -a, by linarith, hc.comp (by fun_prop) hm, fun s hs t ht h => ?_, by simp, by simp, ?_⟩
  · have := hi (hm hs) (hm ht) h; linarith
  · ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, hm ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

lemma refl (x : ℂ) : Arc x x {x} := ⟨fun _ => x, 0, 0, le_rfl, continuousOn_const, by simp, rfl, rfl, by simp⟩

lemma left_mem (h : Arc x z A) : x ∈ A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h; exact ⟨a, left_mem_Icc.2 hab, rfl⟩
lemma right_mem (h : Arc x z A) : z ∈ A := h.symm.left_mem

lemma isCompact (h : Arc x z A) : IsCompact A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h; exact isCompact_Icc.image_of_continuousOn hc

lemma isPreconnected (h : Arc x z A) : IsPreconnected A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h; exact isPreconnected_Icc.image _ hc

lemma eq_singleton (h : Arc x x A) : A = {x} := by
  obtain ⟨γ, a, b, hab, hc, hi, h1, h2, rfl⟩ := h
  have : a = b := hi (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) (h1.trans h2.symm)
  subst this; simp [h1]

lemma of_param {γ : ℝ → ℂ} {a b s t : ℝ} (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Arc (γ s) (γ t) (γ '' Icc s t) :=
  ⟨γ, s, t, hst, hc.mono (Icc_subset_Icc hs ht), hi.mono (Icc_subset_Icc hs ht), rfl, rfl, rfl⟩

lemma split (h : Arc x z A) (hu : u ∈ A) : ∃ A₁ A₂, Arc x u A₁ ∧ Arc u z A₂ ∧ A₁ ∪ A₂ = A ∧ A₁ ∩ A₂ = {u} := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hu
  refine ⟨_, _, of_param hc hi le_rfl hs.1 hs.2, of_param hc hi hs.1 hs.2 le_rfl, by rw [← image_union, Icc_union_Icc_eq_Icc hs.1 hs.2], ?_⟩
  ext w; constructor
  · rintro ⟨⟨t, ht, rfl⟩, ⟨t', ht', h⟩⟩
    have := hi ⟨hs.1.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.trans hs.2⟩ h
    have e : t = s := le_antisymm ht.2 (this ▸ ht'.1)
    rw [e]; rfl
  · rintro rfl; exact ⟨⟨s, right_mem_Icc.2 hs.1, rfl⟩, ⟨s, left_mem_Icc.2 hs.2, rfl⟩⟩

/-- the subarc between two points -/
lemma sub (h : Arc x z A) (hu : u ∈ A) (hv : v ∈ A) : ∃ A' ⊆ A, Arc u v A' := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hu
  obtain ⟨t, ht, rfl⟩ := hv
  rcases le_total s t with h | h
  · exact ⟨_, image_mono (Icc_subset_Icc hs.1 ht.2), of_param hc hi hs.1 h ht.2⟩
  · exact ⟨_, image_mono (Icc_subset_Icc ht.1 hs.2), (of_param hc hi ht.1 h hs.2).symm⟩

lemma concat (h : Arc x u A) (h' : Arc u z B) (hAB : A ∩ B = {u}) : Arc x z (A ∪ B) := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, hu, rfl⟩ := h
  obtain ⟨δ, c, d, hcd, hc', hi', hu', rfl, rfl⟩ := h'
  set σ : ℝ → ℝ := fun t => t - b + c with hσ
  have hm : MapsTo σ (Icc b (b + (d - c))) (Icc c d) := fun t ht => by
    simp only [hσ, mem_Icc] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  set g : ℝ → ℂ := fun t => if t ≤ b then γ t else δ (σ t) with hg
  have g1 : EqOn g γ (Icc a b) := fun t ht => ite_eq_left ht.2
  have g2 : EqOn g (fun t => δ (σ t)) (Icc b (b + (d - c))) := fun t ht => by
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst this; simp only [hg, le_rfl, ite_true, hσ]; rw [hu, sub_self, zero_add, hu']
    · exact ite_eq_right h
  have hU : Icc a (b + (d - c)) = Icc a b ∪ Icc b (b + (d - c)) := (Icc_union_Icc_eq_Icc hab (by linarith)).symm
  have i2 : g '' Icc b (b + (d - c)) = δ '' Icc c d := by
    rw [g2.image_eq]
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - c + b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp only [hσ]; congr 1; ring⟩
  have i1 : g '' Icc a b = γ '' Icc a b := g1.image_eq
  have j2 : InjOn g (Icc b (b + (d - c))) := fun s hs t ht h => by
    rw [g2 hs, g2 ht] at h
    have := hi' (hm hs) (hm ht) h
    simp only [hσ] at this; linarith
  have j1 : InjOn g (Icc a b) := fun s hs t ht h => by rw [g1 hs, g1 ht] at h; exact hi hs ht h
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc b (b + (d - c)), g s = g t → s = t := fun s hs t ht h => by
    have h1 : g s ∈ γ '' Icc a b := i1 ▸ mem_image_of_mem g hs
    have h2 : g s ∈ δ '' Icc c d := i2 ▸ h ▸ mem_image_of_mem g ht
    have h3 : g s = u := by have : g s ∈ γ '' Icc a b ∩ δ '' Icc c d := ⟨h1, h2⟩; rwa [hAB] at this
    have h4 : g b = u := (g1 (right_mem_Icc.2 hab)).trans hu
    rw [j1 hs (right_mem_Icc.2 hab) (h3.trans h4.symm), j2 ht (left_mem_Icc.2 (by linarith)) (h.symm.trans (h3.trans h4.symm))]
  refine ⟨g, a, b + (d - c), by linarith, ?_, ?_, g1 (left_mem_Icc.2 hab), ?_, by rw [hU, image_union, i1, i2]⟩
  · rw [hU]
    exact (hc.congr g1).union_of_isClosed ((hc'.comp (by fun_prop) hm).congr g2) isClosed_Icc isClosed_Icc
  · rw [hU]
    rintro s (hs | hs) t (ht | ht) h
    · exact j1 hs ht h
    · exact key s hs t ht h
    · exact (key t ht s hs h.symm).symm
    · exact j2 hs ht h
  · rw [g2 (right_mem_Icc.2 (by linarith))]; simp only [hσ]; congr 1; ring

/-- the first point of the arc in a closed set -/
lemma first (h : Arc x z A) (hB : IsClosed B) (hz : z ∈ B) : ∃ v ∈ B, ∃ A' ⊆ A, Arc x v A' ∧ A' ∩ B = {v} := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  have h1 : IsClosed (Icc a b ∩ γ ⁻¹' B) := hc.preimage_isClosed_of_isClosed isClosed_Icc hB
  have h2 : IsCompact (Icc a b ∩ γ ⁻¹' B) := isCompact_Icc.of_isClosed_subset h1 inter_subset_left
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := h2.exists_isLeast ⟨b, right_mem_Icc.2 hab, hz⟩
  refine ⟨γ s, hs', _, image_mono (Icc_subset_Icc le_rfl hs.2), of_param hc hi le_rfl hs.1 hs.2, ?_⟩
  ext w; constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [le_antisymm ht.2 (hmin ⟨⟨ht.1, ht.2.trans hs.2⟩, h⟩)]; rfl
  · rintro rfl; exact ⟨⟨s, right_mem_Icc.2 hs.1, rfl⟩, hs'⟩

lemma image (h : Arc x z A) {f : ℂ → ℂ} (hf : ContinuousOn f A) (hi : InjOn f A) : Arc (f x) (f z) (f '' A) := by
  obtain ⟨γ, a, b, hab, hc, hi', rfl, rfl, rfl⟩ := h
  exact ⟨f ∘ γ, a, b, hab, hf.comp hc (mapsTo_image _ _), hi.comp hi' (mapsTo_image _ _), rfl, rfl, image_comp _ _ _⟩

/-- the maximal subarc about `w` with no interior point on `B` -/
lemma maximal (h : Arc x z A) (hB : IsClosed B) (hx : x ∈ B) (hz : z ∈ B) (hw : w ∈ A) (hwB : w ∉ B) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∃ A' ⊆ A, Arc a b A' ∧ w ∈ A' ∧ A' ∩ B = {a, b} := by
  obtain ⟨A₁, A₂, h1, h2, h3, h4⟩ := h.split hw
  obtain ⟨a, ha, A₁', k1, k2, k3⟩ := h1.symm.first hB hx
  obtain ⟨b, hb, A₂', l1, l2, l3⟩ := h2.first hB hz
  have h5 : A₁' ∩ A₂' = {w} := Subset.antisymm ((inter_subset_inter k1 l1).trans h4.subset) (singleton_subset_iff.2 ⟨k2.left_mem, l2.left_mem⟩)
  refine ⟨a, ha, b, hb, fun h => ?_, A₁' ∪ A₂', union_subset (k1.trans (h3 ▸ subset_union_left)) (l1.trans (h3 ▸ subset_union_right)),
    k2.symm.concat l2 h5, Or.inl k2.left_mem, by rw [union_inter_distrib_right, k3, l3]; rfl⟩
  have : a ∈ A₁ ∩ A₂ := ⟨k1 k2.right_mem, l1 (h ▸ l2.right_mem)⟩
  rw [h4] at this
  exact hwB (this ▸ ha)

/-- the triangle: an arc from `x` to `z` in the union of two arcs with a common end -/
lemma triangle (h : Arc x w A) (h' : Arc w z B) : ∃ C ⊆ A ∪ B, Arc x z C := by
  obtain ⟨v, hv, A', h1, h2, h3⟩ := h.first h'.isCompact.isClosed h'.left_mem
  obtain ⟨B', h4, h5⟩ := h'.sub hv h'.right_mem
  refine ⟨A' ∪ B', union_subset_union h1 h4, h2.concat h5 (Subset.antisymm ((inter_subset_inter_right _ h4).trans h3.subset) ?_)⟩
  exact singleton_subset_iff.2 ⟨h2.right_mem, h5.left_mem⟩

end Arc

/-! ## 2. Arcs in finitely many radii -/

/-- the closed ray from `0` through `e` (`{0}` if `e = 0`) -/
def ray (e : ℂ) : Set ℂ := {u | ∃ t : ℝ, 0 ≤ t ∧ u = (t : ℂ) * e}

lemma isClosed_ray (e : ℂ) : IsClosed (ray e) := by
  by_cases he : e = 0
  · have : ray e = {0} := by
      ext u; constructor
      · rintro ⟨t, -, rfl⟩; simp [he]
      · rintro rfl; exact ⟨0, le_rfl, by simp⟩
    rw [this]; exact isClosed_singleton
  have : ray e = (fun u : ℂ => u / e) ⁻¹' (Complex.ofReal '' Ici 0) := by
    ext u; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by field_simp⟩
    · rintro ⟨t, ht, h⟩; refine ⟨t, ht, ?_⟩; rw [h]; field_simp
  rw [this]
  exact ((Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici)).preimage (by fun_prop)

lemma zero_mem_ray (e : ℂ) : (0 : ℂ) ∈ ray e := ⟨0, le_rfl, by simp⟩
lemma self_mem_ray (e : ℂ) : e ∈ ray e := ⟨1, zero_le_one, by simp⟩

lemma ray_eq {e u : ℂ} (h : u ∈ ray e) (h0 : u ≠ 0) : ray u = ray e := by
  obtain ⟨t, ht, rfl⟩ := h
  have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
  have ht' : t ≠ 0 := by exact_mod_cast ht0
  ext v; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s * t, by positivity, by push_cast; ring⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s / t, by positivity, by push_cast; field_simp⟩

lemma eq_of_ray {e u v : ℂ} (hu : u ∈ ray e) (hv : v ∈ ray e) (h : ‖u‖ = ‖v‖) : u = v := by
  obtain ⟨t, ht, rfl⟩ := hu
  obtain ⟨s, hs, rfl⟩ := hv
  by_cases he : e = 0
  · simp [he]
  have : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs] at h
  rw [mul_right_cancel₀ this h]

/-- A connected set in finitely many rays that misses `0` lies in one ray. -/
lemma one_ray {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∉ S) {E : Set ℂ} (hE : E.Finite) (h : S ⊆ ⋃ e ∈ E, ray e) {a : ℂ} (ha : a ∈ S) :
    S ⊆ ray a := by
  have hc : ContinuousOn (fun u : ℂ => u / (‖u‖ : ℂ)) S := continuousOn_id.div (by fun_prop) fun u hu => by
    simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]; exact fun h => h0 (h ▸ hu)
  have hm : ∀ u ∈ S, u / (‖u‖ : ℂ) ∈ (fun u : ℂ => u / (‖u‖ : ℂ)) '' E := fun u hu => by
    obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 (h hu)
    obtain ⟨t, ht, rfl⟩ := hue
    refine ⟨e, he, ?_⟩
    have h1 : (t : ℂ) * e ≠ 0 := fun h => h0 (h ▸ hu)
    have h2 := left_ne_zero_of_mul h1
    have h3 : (‖e‖ : ℂ) ≠ 0 := by simpa using right_ne_zero_of_mul h1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.ofReal_mul]
    field_simp
  intro u hu
  · have h1 : u / (‖u‖ : ℂ) = a / (‖a‖ : ℂ) := hS.constant_of_mapsTo ((hE.image _).isDiscrete) hc hm hu ha
    have hu0 : (‖u‖ : ℂ) ≠ 0 := by simpa using fun h : u = 0 => h0 (h ▸ hu)
    have ha0 : ‖a‖ ≠ 0 := by simpa using fun h : a = 0 => h0 (h ▸ ha)
    refine ⟨‖u‖ / ‖a‖, by positivity, ?_⟩
    rw [div_eq_iff hu0] at h1
    exact h1.trans (by push_cast; ring)

/-- An arc in finitely many rays lies in two of them (in the two through its ends). -/
lemma two_rays {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) {E : Set ℂ} (hE : E.Finite)
    (h : γ '' Icc a b ⊆ ⋃ e ∈ E, ray e) : γ '' Icc a b ⊆ ray (γ a) ∪ ray (γ b) := by
  by_cases h0 : ∃ s ∈ Icc a b, γ s = 0
  · obtain ⟨s, hs, hs0⟩ := h0
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_trichotomy t s with hts | rfl | hts
    · left
      have hsub : Ico a s ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩
      refine one_ray (isPreconnected_Ico.image γ (hc.mono hsub)) ?_ hE ((image_mono hsub).trans h) ⟨a, ⟨le_rfl, ht.1.trans_lt hts⟩, rfl⟩ ⟨t, ⟨ht.1, hts⟩, rfl⟩
      rintro ⟨t', h1, h2⟩; exact h1.2.ne (hi (hsub h1) hs (h2.trans hs0.symm))
    · rw [hs0]; exact Or.inl (zero_mem_ray _)
    · right
      have hsub : Ioc s b ⊆ Icc a b := fun t ht => ⟨hs.1.trans ht.1.le, ht.2⟩
      refine one_ray (isPreconnected_Ioc.image γ (hc.mono hsub)) ?_ hE ((image_mono hsub).trans h) ⟨b, ⟨hts.trans_le ht.2, le_rfl⟩, rfl⟩ ⟨t, ⟨hts, ht.2⟩, rfl⟩
      rintro ⟨t', h1, h2⟩; exact h1.1.ne' (hi (hsub h1) hs (h2.trans hs0.symm))
  · push Not at h0
    refine subset_union_of_subset_left (one_ray (isPreconnected_Icc.image γ hc) ?_ hE h ⟨a, left_mem_Icc.2 hab, rfl⟩) _
    rintro ⟨s, hs, hs0⟩; exact h0 s hs hs0

/-- The signed distance to `0` along a ray. -/
lemma signed_cont {E : Set ℂ} (hE : E.Finite) (d : ℂ) [∀ u, Decidable (u ∈ ray d)] : ContinuousOn (fun u => if u ∈ ray d then ‖u‖ else -‖u‖) (⋃ e ∈ E, ray e) := by
  have hsub : (⋃ e ∈ E, ray e) ⊆ ray d ∪ ⋃ e ∈ {e ∈ E | e ∉ ray d}, ray e := by
    intro u hu
    obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 hu
    by_cases h : e ∈ ray d
    · left
      by_cases he0 : e = 0
      · obtain ⟨t, -, rfl⟩ := hue; rw [he0, mul_zero]; exact zero_mem_ray d
      · rw [← ray_eq h he0]; exact hue
    · exact Or.inr (mem_iUnion₂.2 ⟨e, ⟨he, h⟩, hue⟩)
  refine ContinuousOn.mono ?_ hsub
  refine ContinuousOn.union_of_isClosed (continuous_norm.continuousOn.congr fun u hu => ite_eq_left hu) (continuous_norm.neg.continuousOn.congr fun u hu => ?_)
    (isClosed_ray d) ((hE.subset (sep_subset _ _)).isClosed_biUnion fun e _ => isClosed_ray e)
  obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 hu
  by_cases h : u ∈ ray d
  · by_cases h0 : u = 0
    · simp [h0]
    · exact absurd ((ray_eq h h0) ▸ (ray_eq hue h0).symm ▸ self_mem_ray e : e ∈ ray d) he.2
  · exact ite_eq_right h

/-- Two arcs with the same ends in finitely many rays agree. -/
lemma star_unique {a b : ℂ} {A B E : Set ℂ} (hE : E.Finite) (hA : Arc a b A) (hB : Arc a b B) (hAE : A ⊆ ⋃ e ∈ E, ray e) (hBE : B ⊆ ⋃ e ∈ E, ray e) : A ⊆ B := by
  classical
  intro w hw
  by_contra hwB
  have haw : a ≠ w := fun h => hwB (h ▸ hB.left_mem)
  have hbw : b ≠ w := fun h => hwB (h ▸ hB.right_mem)
  obtain ⟨d, hd, hd'⟩ : ∃ d, w ∈ ray d ∧ (w = 0 → a ∈ ray d) := by
    by_cases h : w = 0
    · exact ⟨a, h ▸ zero_mem_ray a, fun _ => self_mem_ray a⟩
    · exact ⟨w, self_mem_ray w, fun h' => absurd h' h⟩
  set g : ℂ → ℝ := fun u => if u ∈ ray d then ‖u‖ else -‖u‖ with hg
  have gc : ContinuousOn g (⋃ e ∈ E, ray e) := signed_cont hE d
  have gw : g w = ‖w‖ := ite_eq_left hd
  have gval : ∀ c : ℝ, 0 < c → ∀ u v, g u = c → g v = c → u = v := by
    intro c hc u v hu hv
    have : ∀ u, g u = c → u ∈ ray d ∧ ‖u‖ = c := fun u hu => by
      by_cases h : u ∈ ray d
      · exact ⟨h, by rw [← hu]; exact (ite_eq_left h).symm⟩
      · have : g u = -‖u‖ := ite_eq_right h
        linarith [norm_nonneg u]
    exact eq_of_ray (this u hu).1 (this v hv).1 ((this u hu).2.trans (this v hv).2.symm)
  have gne : ∀ u, u ≠ w → g u ≠ ‖w‖ := fun u hu h => by
    by_cases h0 : w = 0
    · rw [h0, norm_zero] at h
      by_cases h1 : u ∈ ray d
      · rw [hg] at h; simp only [h1, ite_true, norm_eq_zero] at h; exact hu (h.trans h0.symm)
      · rw [hg] at h; simp only [h1, ite_false, neg_eq_zero, norm_eq_zero] at h; exact hu (h.trans h0.symm)
    · exact hu (gval ‖w‖ (norm_pos_iff.2 h0) u w h gw)
  -- a level that `g` takes on both sides of `w`
  have key : ∀ c : ℝ, 0 < c → c ≠ ‖w‖ → (c ∈ uIcc (g a) (g w)) → (c ∈ uIcc (g w) (g b)) → False := by
    intro c hc hcw h1 h2
    obtain ⟨A₁, A₂, k1, k2, k3, k4⟩ := hA.split hw
    have c1 : ContinuousOn g A₁ := gc.mono ((k3 ▸ subset_union_left).trans hAE)
    have c2 : ContinuousOn g A₂ := gc.mono ((k3 ▸ subset_union_right).trans hAE)
    obtain ⟨u, hu, hu'⟩ := (k1.isPreconnected.image g c1).ordConnected.uIcc_subset ⟨a, k1.left_mem, rfl⟩ ⟨w, k1.right_mem, rfl⟩ h1
    obtain ⟨v, hv, hv'⟩ := (k2.isPreconnected.image g c2).ordConnected.uIcc_subset ⟨w, k2.left_mem, rfl⟩ ⟨b, k2.right_mem, rfl⟩ h2
    have huv := gval c hc u v hu' hv'
    have : u ∈ A₁ ∩ A₂ := ⟨hu, huv ▸ hv⟩
    rw [k4] at this
    rw [mem_singleton_iff.1 this, gw] at hu'
    exact hcw hu'.symm
  -- `B` misses `w`
  have hBg : ¬ ‖w‖ ∈ uIcc (g a) (g b) := fun h => by
    obtain ⟨u, hu, hu'⟩ := (hB.isPreconnected.image g (gc.mono hBE)).ordConnected.uIcc_subset ⟨a, hB.left_mem, rfl⟩ ⟨b, hB.right_mem, rfl⟩ h
    exact gne u (fun h => hwB (h ▸ hu)) hu'
  have h1 := gne a haw; have h2 := gne b hbw
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
  · have hw0 : 0 < ‖w‖ := by
      rcases (norm_nonneg w).eq_or_lt with h | h
      · have h3 := hd' (norm_eq_zero.1 h.symm)
        have : g a = ‖a‖ := ite_eq_left h3
        linarith [norm_nonneg a]
      · exact h
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hw0 (max_lt h1 h2))
    have m1 := (le_max_left _ _).trans_lt hc1
    have m2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hc1
    have m3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hc1
    exact key c m1 hc2.ne (gw ▸ mem_uIcc_of_le m2.le hc2.le) (gw ▸ mem_uIcc_of_ge m3.le hc2.le)
  · exact hBg (mem_uIcc_of_le h1.le h2.le)
  · exact hBg (mem_uIcc_of_ge h2.le h1.le)
  · obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min h1 h2)
    exact key c ((norm_nonneg w).trans_lt hc1) hc1.ne' (gw ▸ mem_uIcc_of_ge hc1.le (hc2.trans_le (min_le_left _ _)).le)
      (gw ▸ mem_uIcc_of_le hc1.le (hc2.trans_le (min_le_right _ _)).le)

/-- Two points of the plane are joined by a path that is a segment, or two radii: it is injective, in the rays through the points, and inside the open disk if the
points are in the closed one. -/
lemma exists_leg {p q : ℂ} (hpq : p ≠ q) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ InjOn l (Icc 0 1) ∧ l 0 = p ∧ l 1 = q ∧
    (∀ t ∈ Icc (0 : ℝ) 1, l t ∈ ray p ∪ ray q) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖l t‖ ≤ 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ‖l t‖ < 1 := by
  have cv : ∀ p q : ℂ, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → p ∈ ray q → p ≠ q → ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ InjOn l (Icc 0 1) ∧ l 0 = p ∧ l 1 = q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, l t ∈ ray p ∪ ray q) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖l t‖ ≤ 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ‖l t‖ < 1 := by
    rintro p q hp hq ⟨s, hs, rfl⟩ hpq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
    have hs1 : s ≠ 1 := by rintro rfl; simp at hpq
    have hqn := norm_pos_iff.2 hq0
    have e : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) * (s * q) + t * q = (((1 - t) * s + t : ℝ) : ℂ) * q := fun t => by push_cast; ring
    have hn : ‖(s : ℂ) * q‖ = s * ‖q‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * s + t := fun t ht => add_nonneg (mul_nonneg (by linarith [ht.2]) hs) ht.1
    have hnt : ∀ t ∈ Icc (0 : ℝ) 1, ‖(((1 - t) * s + t : ℝ) : ℂ) * q‖ = (1 - t) * (s * ‖q‖) + t * ‖q‖ := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos t ht)]; ring
    rw [hn] at hp
    refine ⟨fun t => (((1 - t) * s + t : ℝ) : ℂ) * q, by fun_prop, fun t ht t' ht' h => ?_, by simp, by simp, fun t ht => Or.inr ⟨_, hpos t ht, rfl⟩, fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := mul_right_cancel₀ hq0 h
      have h2 : (1 - t) * s + t = (1 - t') * s + t' := by exact_mod_cast h1
      have h3 : (t - t') * (1 - s) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd (by linarith) hs1
    · simp only; rw [hnt t ht]; nlinarith [ht.1, ht.2]
    · simp only; rw [hnt t ⟨ht.1.le, ht.2.le⟩]
      rcases lt_or_gt_of_ne (show s * ‖q‖ ≠ ‖q‖ from fun h => hs1 (by field_simp at h; exact h)) with h | h
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
  by_cases h1 : p ∈ ray q
  · exact cv p q hp hq h1 hpq
  by_cases h2 : q ∈ ray p
  · obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := cv q p hq hp h2 hpq.symm
    have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨fun t => l (1 - t), l1.comp (by fun_prop) hm, fun t ht t' ht' h => by have := l2 (hm ht) (hm ht') h; linarith, by simpa using l4, by simpa using l3,
      fun t ht => (l5 _ (hm ht)).symm, fun t ht => l6 _ (hm ht), fun t ht => l7 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hp0 : p ≠ 0 := fun h => h1 (h ▸ zero_mem_ray q)
  have hq0 : q ≠ 0 := fun h => h2 (h ▸ zero_mem_ray p)
  have hpn := norm_pos_iff.2 hp0; have hqn := norm_pos_iff.2 hq0
  -- `max 0 (1 - 2 t) p + max 0 (2 t - 1) q`
  have e1 : ∀ t : ℝ, t ≤ 1 / 2 → ((max 0 (1 - 2 * t) : ℝ) : ℂ) * p + ((max 0 (2 * t - 1) : ℝ) : ℂ) * q = ((1 - 2 * t : ℝ) : ℂ) * p := fun t ht => by
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]; simp
  have e2 : ∀ t : ℝ, 1 / 2 ≤ t → ((max 0 (1 - 2 * t) : ℝ) : ℂ) * p + ((max 0 (2 * t - 1) : ℝ) : ℂ) * q = ((2 * t - 1 : ℝ) : ℂ) * q := fun t ht => by
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]; simp
  have n1 : ∀ t : ℝ, t ≤ 1 / 2 → ‖((1 - 2 * t : ℝ) : ℂ) * p‖ = (1 - 2 * t) * ‖p‖ := fun t ht => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ∀ t : ℝ, 1 / 2 ≤ t → ‖((2 * t - 1 : ℝ) : ℂ) * q‖ = (2 * t - 1) * ‖q‖ := fun t ht => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have cross : ∀ t t' : ℝ, t ≤ 1 / 2 → 1 / 2 ≤ t' → ((1 - 2 * t : ℝ) : ℂ) * p = ((2 * t' - 1 : ℝ) : ℂ) * q → t = t' := fun t t' h h' heq => by
    rcases h.eq_or_lt with h3 | h3
    · subst h3
      have : ((2 * t' - 1 : ℝ) : ℂ) = 0 := by
        have h4 : ((2 * t' - 1 : ℝ) : ℂ) * q = 0 := by rw [← heq]; norm_num
        exact (mul_eq_zero.1 h4).resolve_right hq0
      have : 2 * t' - 1 = 0 := by exact_mod_cast this
      linarith
    · exfalso; refine h1 ⟨(2 * t' - 1) / (1 - 2 * t), div_nonneg (by linarith) (by linarith), ?_⟩
      have h4 : ((1 - 2 * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - 2 * t ≠ 0)
      rw [Complex.ofReal_div, div_mul_eq_mul_div, ← heq]; field_simp
  refine ⟨fun t => ((max 0 (1 - 2 * t) : ℝ) : ℂ) * p + ((max 0 (2 * t - 1) : ℝ) : ℂ) * q, by fun_prop, fun t ht t' ht' h => ?_, by norm_num, by norm_num, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only at h
    rcases le_total t (1 / 2) with k | k <;> rcases le_total t' (1 / 2) with k' | k'
    · rw [e1 t k, e1 t' k'] at h
      have : 1 - 2 * t = 1 - 2 * t' := by exact_mod_cast mul_right_cancel₀ hp0 h
      linarith
    · rw [e1 t k, e2 t' k'] at h; exact cross t t' k k' h
    · rw [e2 t k, e1 t' k'] at h; exact (cross t' t k' k h.symm).symm
    · rw [e2 t k, e2 t' k'] at h
      have : 2 * t - 1 = 2 * t' - 1 := by exact_mod_cast mul_right_cancel₀ hq0 h
      linarith
  · simp only
    rcases le_total t (1 / 2) with k | k
    · rw [e1 t k]; exact Or.inl ⟨_, by linarith, rfl⟩
    · rw [e2 t k]; exact Or.inr ⟨_, by linarith, rfl⟩
  · simp only
    rcases le_total t (1 / 2) with k | k
    · rw [e1 t k, n1 t k]; nlinarith [ht.1]
    · rw [e2 t k, n2 t k]; nlinarith [ht.2]
  · simp only
    rcases le_total t (1 / 2) with k | k
    · rw [e1 t k, n1 t k]; nlinarith [ht.1]
    · rw [e2 t k, n2 t k]; nlinarith [ht.2]

end GeneralMultibrot.PrimitiveRegulatedCore
end

section
open Set Filter Topology Metric
namespace GeneralMultibrot.PrimitiveRegulatedCore

/-! ## 3. Full locally connected continua and regulated arcs -/

/-- `V` is a component of the interior of `K`. For a filled Julia set these are the bounded Fatou components. -/
def Comp (K V : Set ℂ) : Prop := ∃ w ∈ interior K, V = connectedComponentIn (interior K) w

/-- A Jordan curve in a full compact set lies in the closure of one component of the interior: the curve bounds a domain (Jordan curve theorem), whose points are not in the
unbounded connected set `Kᶜ`. The curve is given as two arcs with common ends. PROVED (`PlaneRest.jordanFact`; textbook). -/
def JordanFact : Prop := ∀ K : Set ℂ, IsCompact K → IsPreconnected Kᶜ → ∀ x z A B, x ≠ z → Arc x z A → Arc x z B → A ∩ B = {x, z} → A ∪ B ⊆ K →
  ∃ V, Comp K V ∧ A ∪ B ⊆ closure V

/-- A connected relatively open subset `U` of a locally connected compact set is arcwise connected (Mazurkiewicz-Moore-Menger). PROVED (`PlaneRest.arcFact`; textbook). -/
def ArcFact : Prop := ∀ K : Set ℂ, IsCompact K → LocallyConnectedSpace K → ∀ O : Set ℂ, IsOpen O → IsPreconnected (K ∩ O) →
  ∀ x ∈ K ∩ O, ∀ z ∈ K ∩ O, ∃ A ⊆ K ∩ O, Arc x z A

/-- A full locally connected continuum `K` with coordinates `φ V` on the closures of the components `V` of its interior. The preimages under `φ V` of the radii are the internal rays of `V`.
For `K = K(P)`, `P` hyperbolic, ALL FIELDS ARE ACCEPTED, with the citations of Appendix A.3:
* `compact`, `conn`, `full`: [Mil90, 6.7, §17]; `lc`: [Mil90, Theorem 17.5];
* `null`: the diameters of the components of the interior tend to `0` [Lyu, Exercises 1.33 and 1.34];
* `one`: each component of `K \ V̄` has closure meeting `V̄` in one point [Mil00b, Lemma 4.6];
* `cont`, `inj`, `im`, `im'`: `V` is a Jordan domain [Mil00b, Lemma 4.6], so that a Riemann map (here: a Böttcher coordinate of the first return, pulled back) extends to the closure (Carathéodory). -/
structure Cont (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  full : IsPreconnected Kᶜ
  lc : LocallyConnectedSpace K
  null : ∀ ε > 0, {V | Comp K V ∧ ε < diam V}.Finite
  one : ∀ V, Comp K V → ∀ w ∈ K \ closure V, (closure (connectedComponentIn (K \ closure V) w) ∩ closure V).Subsingleton
  cont : ∀ V, Comp K V → ContinuousOn (φ V) (closure V)
  inj : ∀ V, Comp K V → InjOn (φ V) (closure V)
  im : ∀ V, Comp K V → φ V '' closure V = closedBall 0 1
  im' : ∀ V, Comp K V → φ V '' V = ball 0 1

/-- `A ⊆ K` is regulated: it meets the closure of every component of the interior in finitely many internal rays. For arcs this is the definition of the paper, with two internal rays: `Cont.two`. -/
def Reg (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (A : Set ℂ) : Prop := A ⊆ K ∧ ∀ V, Comp K V → ∃ E : Set ℂ, E.Finite ∧ ∀ w ∈ A ∩ closure V, φ V w ∈ ⋃ e ∈ E, ray e

variable {K : Set ℂ} {φ : Set ℂ → ℂ → ℂ} {A B V W : Set ℂ} {x z u v w : ℂ}

lemma Reg.mono (h : Reg K φ A) (hB : B ⊆ A) : Reg K φ B :=
  ⟨hB.trans h.1, fun V hV => by obtain ⟨E, h1, h2⟩ := h.2 V hV; exact ⟨E, h1, fun w hw => h2 w ⟨hB hw.1, hw.2⟩⟩⟩

lemma Reg.union (h : Reg K φ A) (h' : Reg K φ B) : Reg K φ (A ∪ B) :=
  ⟨union_subset h.1 h'.1, fun V hV => by
    obtain ⟨E, h1, h2⟩ := h.2 V hV
    obtain ⟨E', h1', h2'⟩ := h'.2 V hV
    refine ⟨E ∪ E', h1.union h1', fun w hw => ?_⟩
    rw [biUnion_union]
    exact hw.1.imp (fun h => h2 w ⟨h, hw.2⟩) fun h => h2' w ⟨h, hw.2⟩⟩

namespace Comp
lemma isOpen (h : Comp K V) : IsOpen V := by obtain ⟨w, hw, rfl⟩ := h; exact isOpen_interior.connectedComponentIn
lemma nonempty (h : Comp K V) : V.Nonempty := by obtain ⟨w, hw, rfl⟩ := h; exact ⟨w, mem_connectedComponentIn hw⟩
lemma conn (h : Comp K V) : IsPreconnected V := by obtain ⟨w, hw, rfl⟩ := h; exact isPreconnected_connectedComponentIn
lemma sub_int (h : Comp K V) : V ⊆ interior K := by obtain ⟨w, hw, rfl⟩ := h; exact connectedComponentIn_subset _ _
lemma sub (h : Comp K V) : V ⊆ K := h.sub_int.trans interior_subset
lemma eq_comp (h : Comp K V) (hw : w ∈ V) : V = connectedComponentIn (interior K) w := by
  obtain ⟨w', hw', rfl⟩ := h; exact connectedComponentIn_eq hw
lemma absorb (h : Comp K V) {S : Set ℂ} (hS : IsPreconnected S) (hSK : S ⊆ interior K) (h1 : (S ∩ V).Nonempty) : S ⊆ V := by
  obtain ⟨w, hw, hw'⟩ := h1
  rw [h.eq_comp hw']; exact hS.subset_connectedComponentIn hw hSK
lemma eq_of (h : Comp K V) (h' : Comp K W) (h1 : (V ∩ W).Nonempty) : V = W :=
  Subset.antisymm (h'.absorb h.conn h.sub_int h1) (h.absorb h'.conn h'.sub_int (inter_comm V W ▸ h1))
lemma disj (h : Comp K V) (h' : Comp K W) (h1 : V ≠ W) : Disjoint V (closure W) :=
  Disjoint.closure_right (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h2 => h1 (h.eq_of h' h2))) h.isOpen
/-- an interior point in the closure of a component lies in the component -/
lemma mem_of_int (h : Comp K V) (hw : w ∈ closure V) (hw' : w ∈ interior K) : w ∈ V := by
  have h1 : Comp K (connectedComponentIn (interior K) w) := ⟨w, hw', rfl⟩
  have h2 := mem_connectedComponentIn hw'
  rw [h.eq_of h1 ?_]; exact h2
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 hw _ h1.isOpen h2
  exact ⟨u, hu', hu⟩
end Comp

/-- the inverse of a continuous injection of a compact set -/
lemma exists_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X] {S : Set X} (hS : IsCompact S) {g : X → Y} (hg : ContinuousOn g S) (hi : InjOn g S) :
    ∃ ψ : Y → X, ContinuousOn ψ (g '' S) ∧ ∀ w ∈ S, ψ (g w) = w := by
  have h1 : ∀ w ∈ S, Function.invFunOn g S (g w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  refine ⟨Function.invFunOn g S, continuousOn_iff_isClosed.2 fun t ht => ⟨g '' (S ∩ t), ((hS.inter_right ht).image_of_continuousOn (hg.mono inter_subset_left)).isClosed, ?_⟩, h1⟩
  ext w; constructor
  · rintro ⟨h2, ⟨v, hv, rfl⟩⟩
    rw [mem_preimage, h1 v hv] at h2
    exact ⟨⟨v, ⟨hv, h2⟩, rfl⟩, ⟨v, hv, rfl⟩⟩
  · rintro ⟨⟨v, hv, rfl⟩, h3⟩
    exact ⟨by rw [mem_preimage, h1 v hv.1]; exact hv.2, h3⟩

namespace Cont
variable (H : Cont K φ)
include H

lemma cl_sub (hV : Comp K V) : closure V ⊆ K := closure_minimal hV.sub H.compact.isClosed

lemma cl_inter (hV : Comp K V) (hW : Comp K W) (h : V ≠ W) : (closure V ∩ closure W).Subsingleton := by
  obtain ⟨w, hw⟩ := hW.nonempty
  have h1 : W ⊆ K \ closure V := fun v hv => ⟨hW.sub hv, fun h2 => disjoint_left.1 (hW.disj hV h.symm) hv h2⟩
  refine (H.one V hV w (h1 hw)).anti ?_
  rw [inter_comm]
  exact inter_subset_inter_left _ (closure_mono (hW.conn.subset_connectedComponentIn hw h1))

/-- An arc in `K` meets the closure of a component in a connected set. -/
lemma ordConn (hV : Comp K V) {γ : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (hK : MapsTo γ (Icc a b) K) {s t r : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hs' : γ s ∈ closure V) (ht' : γ t ∈ closure V) (h1 : s ≤ r) (h2 : r ≤ t) : γ r ∈ closure V := by
  by_contra hr
  have m1 : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.1 (h2.trans ht.2)
  have m2 : Icc r t ⊆ Icc a b := Icc_subset_Icc (hs.1.trans h1) ht.2
  obtain ⟨s', ⟨k1, k2⟩, k3⟩ := (isCompact_Icc.of_isClosed_subset ((hc.mono m1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left).exists_isGreatest
    ⟨s, left_mem_Icc.2 h1, hs'⟩
  obtain ⟨t', ⟨l1, l2⟩, l3⟩ := (isCompact_Icc.of_isClosed_subset ((hc.mono m2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left).exists_isLeast
    ⟨t, right_mem_Icc.2 h2, ht'⟩
  have hsr : s' < r := lt_of_le_of_ne k1.2 fun h => hr (h ▸ k2)
  have hrt : r < t' := lt_of_le_of_ne l1.1 fun h => hr (h ▸ l2)
  have hI : Icc s' t' ⊆ Icc a b := Icc_subset_Icc (m1 k1).1 (m2 l1).2
  have h3 : γ '' Ioo s' t' ⊆ K \ closure V := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hK (hI ⟨hq.1.le, hq.2.le⟩), fun h => ?_⟩
    rcases le_total q r with h4 | h4
    · exact absurd (k3 ⟨⟨k1.1.trans hq.1.le, h4⟩, h⟩) (not_le.2 hq.1)
    · exact absurd (l3 ⟨⟨h4, hq.2.le.trans l1.2⟩, h⟩) (not_le.2 hq.2)
  have h4 : γ '' Ioo s' t' ⊆ connectedComponentIn (K \ closure V) (γ r) :=
    (isPreconnected_Ioo.image _ (hc.mono (Ioo_subset_Icc_self.trans hI))).subset_connectedComponentIn ⟨r, ⟨hsr, hrt⟩, rfl⟩ h3
  have h5 : γ '' Icc s' t' ⊆ closure (connectedComponentIn (K \ closure V) (γ r)) := by
    have e : closure (Ioo s' t') = Icc s' t' := closure_Ioo (hsr.trans hrt).ne
    refine Subset.trans ?_ (closure_mono h4)
    rw [← e]; exact ContinuousOn.image_closure (e ▸ hc.mono hI)
  have hst := (hsr.trans hrt).le
  have := H.one V hV (γ r) (h3 ⟨r, ⟨hsr, hrt⟩, rfl⟩) ⟨h5 ⟨s', left_mem_Icc.2 hst, rfl⟩, k2⟩ ⟨h5 ⟨t', right_mem_Icc.2 hst, rfl⟩, l2⟩
  exact (hsr.trans hrt).ne (hi (hI (left_mem_Icc.2 hst)) (hI (right_mem_Icc.2 hst)) this)

/-- the modification of an arc in one component -/
lemma modify (hV : Comp K V) {γ : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) (hK : MapsTo γ (Icc a b) K) :
    ∃ (S : Set ℝ) (g : ℝ → ℂ), IsOpen S ∧ S ⊆ Icc a b ∧ (∀ t ∈ S, γ t ∈ closure V ∧ g t ∈ V) ∧ (∀ t ∉ S, g t = γ t) ∧ ContinuousOn g (Icc a b) ∧
      (∀ t ∈ S, ∀ t' ∈ Icc a b, γ t' ∈ closure V → g t = g t' → t = t') ∧
      ∃ E : Set ℂ, E.Finite ∧ ∀ t ∈ Icc a b, γ t ∈ closure V → φ V (g t) ∈ ⋃ e ∈ E, ray e := by
  set I := Icc a b ∩ γ ⁻¹' closure V with hI
  by_cases hsub : I.Subsingleton
  · refine ⟨∅, γ, isOpen_empty, empty_subset _, by simp, by simp, hc, by simp, (fun t => φ V (γ t)) '' I, hsub.finite.image _, fun t ht ht' => ?_⟩
    exact mem_iUnion₂.2 ⟨_, ⟨t, ⟨ht, ht'⟩, rfl⟩, self_mem_ray _⟩
  have hIc : IsCompact I := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  have hIne : I.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro h; rw [h] at hsub; exact hsub subsingleton_empty
  obtain ⟨s, hs, hs'⟩ := hIc.exists_isLeast hIne
  obtain ⟨t, ht, ht'⟩ := hIc.exists_isGreatest hIne
  have hst : s < t := by
    refine lt_of_le_of_ne (hs' ht) fun h => hsub fun q hq q' hq' => ?_
    rw [le_antisymm (h ▸ ht' hq) (hs' hq), le_antisymm (h ▸ ht' hq') (hs' hq')]
  have hst' : 0 < t - s := by linarith
  have hsubI : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1.1 ht.1.2
  have hIcc : ∀ r ∈ Icc s t, γ r ∈ closure V := fun r hr => H.ordConn hV hc hi hK hs.1 ht.1 hs.2 ht.2 hr.1 hr.2
  have hcl : IsCompact (closure V) := H.compact.of_isClosed_subset isClosed_closure (H.cl_sub hV)
  obtain ⟨ψ, p1, p2⟩ := exists_inv hcl (H.cont V hV) (H.inj V hV)
  have hn : ∀ w ∈ closure V, ‖φ V w‖ ≤ 1 := fun w hw => by
    have : φ V w ∈ closedBall (0 : ℂ) 1 := H.im V hV ▸ mem_image_of_mem _ hw
    simpa using this
  have hne : φ V (γ s) ≠ φ V (γ t) := fun h => hst.ne (hi hs.1 ht.1 (H.inj V hV hs.2 ht.2 h))
  obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := exists_leg hne (hn _ hs.2) (hn _ ht.2)
  set τ : ℝ → ℝ := fun r => (r - s) / (t - s) with hτ
  have hτm : MapsTo τ (Icc s t) (Icc 0 1) := fun r hr => ⟨div_nonneg (by linarith [hr.1]) hst'.le, (div_le_one hst').2 (by linarith [hr.2])⟩
  have hτo : ∀ r ∈ Ioo s t, τ r ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨div_pos (by linarith [hr.1]) hst', (div_lt_one hst').2 (by linarith [hr.2])⟩
  have hτi : ∀ r r', τ r = τ r' → r = r' := fun r r' h => by
    simp only [hτ] at h; field_simp at h; linarith
  have ψφ : ∀ u : ℂ, ‖u‖ ≤ 1 → ψ u ∈ closure V ∧ φ V (ψ u) = u := fun u hu => by
    have : u ∈ φ V '' closure V := by rw [H.im V hV]; simpa using hu
    obtain ⟨w, hw, rfl⟩ := this
    rw [p2 w hw]; exact ⟨hw, rfl⟩
  have ψV : ∀ u : ℂ, ‖u‖ < 1 → ψ u ∈ V := fun u hu => by
    have : u ∈ φ V '' V := by rw [H.im' V hV]; simpa using hu
    obtain ⟨w, hw, rfl⟩ := this
    rw [p2 w (subset_closure hw)]; exact hw
  classical
  set g : ℝ → ℂ := fun r => if r ∈ Icc s t then ψ (l (τ r)) else γ r with hg
  have g1 : ∀ r ∈ Icc s t, g r = ψ (l (τ r)) := fun r hr => ite_eq_left hr
  have g2 : ∀ r ∉ Icc s t, g r = γ r := fun r hr => ite_eq_right hr
  have gs : g s = γ s := by rw [g1 s (left_mem_Icc.2 hst.le)]; simp only [hτ, sub_self, zero_div, l3]; exact p2 _ hs.2
  have gt : g t = γ t := by rw [g1 t (right_mem_Icc.2 hst.le)]; simp only [hτ, div_self hst'.ne', l4]; exact p2 _ ht.2
  have g3 : ∀ r ∉ Ioo s t, g r = γ r := fun r hr => by
    by_cases h : r ∈ Icc s t
    · rcases h.1.eq_or_lt with h1 | h1
      · rw [← h1, gs]
      · rcases h.2.eq_or_lt with h2 | h2
        · rw [h2, gt]
        · exact absurd ⟨h1, h2⟩ hr
    · exact g2 r h
  have gc : ContinuousOn g (Icc s t) := by
    refine ContinuousOn.congr ?_ g1
    exact p1.comp (l1.comp (by fun_prop) hτm) fun r hr => by rw [H.im V hV]; simpa using l6 _ (hτm hr)
  refine ⟨Ioo s t, g, isOpen_Ioo, Ioo_subset_Icc_self.trans hsubI, fun r hr => ⟨hIcc r ⟨hr.1.le, hr.2.le⟩, ?_⟩, g3, ?_, fun r hr r' hr' h1 h2 => ?_,
    {φ V (γ s), φ V (γ t)}, by simp, fun r hr hr' => ?_⟩
  · rw [g1 r ⟨hr.1.le, hr.2.le⟩]; exact ψV _ (l7 _ (hτo r hr))
  · have e : Icc a b = (Icc a s ∪ Icc t b) ∪ Icc s t := by
      ext r; constructor
      · intro hr
        rcases le_total r s with h | h
        · exact Or.inl (Or.inl ⟨hr.1, h⟩)
        · rcases le_total r t with h' | h'
          · exact Or.inr ⟨h, h'⟩
          · exact Or.inl (Or.inr ⟨h', hr.2⟩)
      · rintro ((h | h) | h)
        · exact ⟨h.1, h.2.trans hs.1.2⟩
        · exact ⟨ht.1.1.trans h.1, h.2⟩
        · exact hsubI h
    have e' : Icc a s ∪ Icc t b ⊆ Icc a b := e ▸ subset_union_left
    have h3 : ContinuousOn g (Icc a s ∪ Icc t b) := (hc.mono e').congr fun r hr => g3 r fun h => by
      rcases hr with hr | hr
      · exact absurd hr.2 (not_le.2 h.1)
      · exact absurd hr.1 (not_le.2 h.2)
    rw [e]; exact h3.union_of_isClosed gc (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  · have hr'' : r' ∈ Icc s t := ⟨hs' ⟨hr', h1⟩, ht' ⟨hr', h1⟩⟩
    have hr3 : r ∈ Icc s t := ⟨hr.1.le, hr.2.le⟩
    rw [g1 r hr3, g1 r' hr''] at h2
    have h3 := congrArg (φ V) h2
    rw [(ψφ _ (l6 _ (hτm hr3))).2, (ψφ _ (l6 _ (hτm hr''))).2] at h3
    exact hτi _ _ (l2 (hτm hr3) (hτm hr'') h3)
  · have hr'' : r ∈ Icc s t := ⟨hs' ⟨hr, hr'⟩, ht' ⟨hr, hr'⟩⟩
    rw [g1 r hr'', (ψφ _ (l6 _ (hτm hr''))).2]
    rcases l5 _ (hτm hr'') with h | h
    · exact mem_iUnion₂.2 ⟨_, Or.inl rfl, h⟩
    · exact mem_iUnion₂.2 ⟨_, Or.inr rfl, h⟩

/-- **Existence of regulated arcs**: an arc in `K` can be replaced by a regulated arc with the same ends, changing it only inside the components of the interior. -/
theorem straighten (hA : Arc x z A) (hAK : A ⊆ K) : ∃ B, Arc x z B ∧ Reg K φ B ∧ B ⊆ A ∪ interior K := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := hA
  have hK : MapsTo γ (Icc a b) K := fun t ht => hAK ⟨t, ht, rfl⟩
  have hex := fun (V : Set ℂ) (hV : Comp K V) => H.modify hV hc hi hK
  choose! S g hSo hSI hSV hgS hgc hgi E hE hgE using hex
  have hdis : ∀ V, Comp K V → ∀ W, Comp K W → ∀ t, t ∈ S V → t ∈ S W → V = W := by
    intro V hV W hW t h1 h2
    by_contra hne
    have ho : S V ∩ S W ∈ 𝓝 t := ((hSo V hV).inter (hSo W hW)).mem_nhds ⟨h1, h2⟩
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ho
    have h3 : t + ε / 2 ∈ S V ∩ S W := hb (by rw [mem_ball, Real.dist_eq]; simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith)
    have := H.cl_inter hV hW hne ⟨(hSV V hV t h1).1, (hSV W hW t h2).1⟩ ⟨(hSV V hV _ h3.1).1, (hSV W hW _ h3.2).1⟩
    have := hi (hSI V hV h1) (hSI V hV h3.1) this
    linarith
  classical
  set G : ℝ → ℂ := fun t => if h : ∃ V, Comp K V ∧ t ∈ S V then g h.choose t else γ t with hG
  have G1 : ∀ V, Comp K V → ∀ t ∈ S V, G t = g V t := fun V hV t ht => by
    have h : ∃ V, Comp K V ∧ t ∈ S V := ⟨V, hV, ht⟩
    have : h.choose = V := hdis _ h.choose_spec.1 V hV t h.choose_spec.2 ht
    simp only [hG, dite_eq_left h, this]
  have G2 : ∀ t, (¬ ∃ V, Comp K V ∧ t ∈ S V) → G t = γ t := fun t h => dite_eq_right h
  have hbd : ∀ V, Comp K V → Bornology.IsBounded (closure V) := fun V hV => H.compact.isBounded.subset (H.cl_sub hV)
  have Gc : ContinuousOn G (Icc a b) := by
    refine continuousOn_of_uniform_approx_of_continuousOn fun U hU => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
    have hF := H.null (ε / 2) (by positivity)
    refine ⟨fun t => γ t + ∑ V ∈ hF.toFinset, (g V t - γ t), hc.add (continuousOn_finsetSum _ fun V hV => (hgc V ((hF.mem_toFinset.1 hV).1)).sub hc), fun t ht => hU ?_⟩
    by_cases h : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h
      have h0 : ∀ W ∈ hF.toFinset, W ≠ V → g W t - γ t = 0 := fun W hW hne => by
        have hW' := (hF.mem_toFinset.1 hW).1
        rw [hgS W hW' t fun h => hne (hdis W hW' V hV t h hVt), sub_self]
      rw [G1 V hV t hVt]
      beta_reduce
      by_cases hm : V ∈ hF.toFinset
      · rw [Finset.sum_eq_single_of_mem V hm h0]; simpa using hε
      · rw [Finset.sum_eq_zero fun W hW => h0 W hW fun h => hm (h ▸ hW), add_zero]
        have h1 : ¬ ε / 2 < diam V := fun h => hm (hF.mem_toFinset.2 ⟨hV, h⟩)
        have h2 := dist_le_diam_of_mem (hbd V hV) (subset_closure (hSV V hV t hVt).2) (hSV V hV t hVt).1
        rw [diam_closure] at h2
        linarith
    · beta_reduce
      rw [G2 t h, Finset.sum_eq_zero fun W hW => ?_]
      · simpa using hε
      · have hW' := (hF.mem_toFinset.1 hW).1
        rw [hgS W hW' t fun h' => h ⟨W, hW', h'⟩, sub_self]
  -- a point of a component is on `G` only at its own parameters
  have Gi' : ∀ V, Comp K V → ∀ t ∈ S V, ∀ t' ∈ Icc a b, G t = G t' → t = t' := by
    intro V hV t ht t' ht' h
    rw [G1 V hV t ht] at h
    have h1 := (hSV V hV t ht).2
    by_cases h2 : ∃ W, Comp K W ∧ t' ∈ S W
    · obtain ⟨W, hW, hWt⟩ := h2
      rw [G1 W hW t' hWt] at h
      have : V = W := hV.eq_of hW ⟨g V t, h1, h ▸ (hSV W hW t' hWt).2⟩
      subst this
      exact hgi V hV t ht t' ht' (hSV V hV t' hWt).1 h
    · rw [G2 t' h2] at h
      refine hgi V hV t ht t' ht' (subset_closure (h ▸ h1)) ?_
      rw [h, hgS V hV t' fun h' => h2 ⟨V, hV, h'⟩]
  have Gends : ∀ t ∈ Icc a b, (∀ V, Comp K V → t ∉ S V) → G t = γ t := fun t _ h => G2 t fun ⟨V, hV, h'⟩ => h V hV h'
  have hopen : ∀ V, Comp K V → a ∉ S V ∧ b ∉ S V := fun V hV => by
    constructor
    · intro h
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((hSo V hV).mem_nhds h)
      have := (hSI V hV (hb (show a - ε / 2 ∈ ball a ε by rw [mem_ball, Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg]; rw [abs_of_pos (by linarith)]; linarith))).1
      linarith
    · intro h
      obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhds_iff.1 ((hSo V hV).mem_nhds h)
      have := (hSI V hV (hb' (show b + ε / 2 ∈ ball b ε by rw [mem_ball, Real.dist_eq]; simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith))).2
      linarith
  refine ⟨G '' Icc a b, ⟨G, a, b, hab, Gc, fun t ht t' ht' h => ?_, Gends a (left_mem_Icc.2 hab) fun V hV => (hopen V hV).1, Gends b (right_mem_Icc.2 hab) fun V hV => (hopen V hV).2, rfl⟩, ⟨?_, fun V hV => ⟨E V, hE V hV, ?_⟩⟩, ?_⟩
  · by_cases h1 : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h1; exact Gi' V hV t hVt t' ht' h
    · by_cases h2 : ∃ V, Comp K V ∧ t' ∈ S V
      · obtain ⟨V, hV, hVt⟩ := h2; exact (Gi' V hV t' hVt t ht h.symm).symm
      · rw [G2 t h1, G2 t' h2] at h; exact hi ht ht' h
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h1; rw [G1 V hV t hVt]; exact hV.sub (hSV V hV t hVt).2
    · rw [G2 t h1]; exact hK ht
  · rintro _ ⟨⟨t, ht, rfl⟩, h⟩
    by_cases h1 : ∃ W, Comp K W ∧ t ∈ S W
    · obtain ⟨W, hW, hWt⟩ := h1
      have h2 := (hSV W hW t hWt).2
      rw [G1 W hW t hWt] at h ⊢
      have : V = W := by
        by_contra hne
        exact disjoint_left.1 (hW.disj hV (Ne.symm hne)) h2 h
      subst this
      exact hgE V hV t ht (hSV V hV t hWt).1
    · rw [G2 t h1] at h ⊢
      have := hgE V hV t ht h
      rwa [hgS V hV t fun h' => h1 ⟨V, hV, h'⟩] at this
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h1; rw [G1 V hV t hVt]; exact Or.inr (hV.sub_int (hSV V hV t hVt).2)
    · rw [G2 t h1]; exact Or.inl ⟨t, ht, rfl⟩

/-- A regulated arc that ends at the center of a component meets its closure in one internal ray. -/
lemma one' (hA : Arc x z A) (hR : Reg K φ A) (hV : Comp K V) (hz : z ∈ closure V) (h0 : φ V z = 0) : ∃ e : ℂ, ∀ w ∈ A ∩ closure V, φ V w ∈ ray e := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := hA
  obtain ⟨E, hE, hE'⟩ := hR.2 V hV
  have hK : MapsTo γ (Icc a b) K := fun t ht => hR.1 ⟨t, ht, rfl⟩
  set I := Icc a b ∩ γ ⁻¹' closure V with hI
  have hIc : IsCompact I := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  have hb : b ∈ I := ⟨right_mem_Icc.2 hab, hz⟩
  obtain ⟨s, hs, hs'⟩ := hIc.exists_isLeast ⟨b, hb⟩
  have hsubI : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1.1 le_rfl
  have hIcc : ∀ r ∈ Icc s b, γ r ∈ closure V := fun r hr => H.ordConn hV hc hi hK hs.1 hb.1 hs.2 hb.2 hr.1 hr.2
  have := two_rays (γ := fun r => φ V (γ r)) (hs' hb) ((H.cont V hV).comp (hc.mono hsubI) hIcc) (fun r hr r' hr' h => hi (hsubI hr) (hsubI hr') (H.inj V hV (hIcc r hr) (hIcc r' hr') h)) hE
    (by rintro _ ⟨r, hr, rfl⟩; exact hE' _ ⟨⟨r, hsubI hr, rfl⟩, hIcc r hr⟩)
  refine ⟨φ V (γ s), ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, h'⟩
  rcases this ⟨r, ⟨hs' ⟨hr, h'⟩, hr.2⟩, rfl⟩ with h | h
  · exact h
  · simp only [h0] at h
    obtain ⟨t, -, h⟩ := h
    rw [h, mul_zero]; exact zero_mem_ray _

/-- **Uniqueness of regulated arcs.** -/
theorem unique (hJ : JordanFact) (hA : Arc x z A) (hB : Arc x z B) (hA' : Reg K φ A) (hB' : Reg K φ B) : A = B := by
  have key : ∀ {A B : Set ℂ}, Arc x z A → Arc x z B → Reg K φ A → Reg K φ B → A ⊆ B := by
    intro A B hA hB hA' hB' w hw
    by_contra hwB
    obtain ⟨a, ha, b, hb, hab, A₁, h1, h2, h3, h4⟩ := hA.maximal hB.isCompact.isClosed hB.left_mem hB.right_mem hw hwB
    obtain ⟨B₁, h5, h6⟩ := hB.sub ha hb
    have h7 : A₁ ∩ B₁ = {a, b} := Subset.antisymm ((inter_subset_inter_right _ h5).trans h4.subset) (by
      rintro u (rfl | rfl)
      · exact ⟨h2.left_mem, h6.left_mem⟩
      · exact ⟨h2.right_mem, h6.right_mem⟩)
    obtain ⟨V, hV, hV'⟩ := hJ K H.compact H.full a b A₁ B₁ hab h2 h6 h7 (union_subset (h1.trans hA'.1) (h5.trans hB'.1))
    have hAV := subset_union_left.trans hV'
    have hBV := subset_union_right.trans hV'
    obtain ⟨E, e1, e2⟩ := hA'.2 V hV
    obtain ⟨E', e1', e2'⟩ := hB'.2 V hV
    have h8 := star_unique (e1.union e1') (h2.image ((H.cont V hV).mono hAV) ((H.inj V hV).mono hAV)) (h6.image ((H.cont V hV).mono hBV) ((H.inj V hV).mono hBV))
      (by rintro _ ⟨u, hu, rfl⟩; rw [biUnion_union]; exact Or.inl (e2 u ⟨h1 hu, hAV hu⟩))
      (by rintro _ ⟨u, hu, rfl⟩; rw [biUnion_union]; exact Or.inr (e2' u ⟨h5 hu, hBV hu⟩))
    obtain ⟨w', h9, h10⟩ := h8 ⟨w, h3, rfl⟩
    exact hwB (H.inj V hV (hBV h9) (hAV h3) h10 ▸ h5 h9)
  exact Subset.antisymm (key hA hB hA' hB') (key hB hA hB' hA')

end Cont

open Classical in
/-- the regulated arc `[x, z]` -/
noncomputable def seg (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (x z : ℂ) : Set ℂ := if h : ∃ A, Arc x z A ∧ Reg K φ A then h.choose else ∅

namespace Cont
variable (H : Cont K φ) (hJ : JordanFact) (hAF : ArcFact)
include H hAF

lemma seg_spec (hx : x ∈ K) (hz : z ∈ K) : Arc x z (seg K φ x z) ∧ Reg K φ (seg K φ x z) := by
  have h : ∃ A, Arc x z A ∧ Reg K φ A := by
    obtain ⟨A, h1, h2⟩ := hAF K H.compact H.lc univ isOpen_univ (by rw [inter_univ]; exact H.conn) x ⟨hx, trivial⟩ z ⟨hz, trivial⟩
    obtain ⟨B, h3, h4, -⟩ := H.straighten h2 (h1.trans inter_subset_left)
    exact ⟨B, h3, h4⟩
  rw [seg, dite_eq_left h]; exact h.choose_spec

lemma seg_self (hx : x ∈ K) : seg K φ x x = {x} := (H.seg_spec hAF hx hx).1.eq_singleton

include hJ

lemma seg_eq (hA : Arc x z A) (hR : Reg K φ A) : seg K φ x z = A := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF (hR.1 hA.left_mem) (hR.1 hA.right_mem)
  exact H.unique hJ h1 hA h2 hR

lemma seg_symm (hx : x ∈ K) (hz : z ∈ K) : seg K φ z x = seg K φ x z := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  exact H.seg_eq hJ hAF h1.symm h2

/-- subarcs of regulated arcs are regulated -/
lemma seg_split (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) :
    seg K φ x u ∪ seg K φ u z = seg K φ x z ∧ seg K φ x u ∩ seg K φ u z = {u} := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨A₁, A₂, k1, k2, k3, k4⟩ := h1.split hu
  rw [H.seg_eq hJ hAF k1 (h2.mono (k3 ▸ subset_union_left)), H.seg_eq hJ hAF k2 (h2.mono (k3 ▸ subset_union_right))]
  exact ⟨k3, k4⟩

lemma seg_sub (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (hv : v ∈ seg K φ x z) : seg K φ u v ⊆ seg K φ x z := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨A', h3, h4⟩ := h1.sub hu hv
  rw [H.seg_eq hJ hAF h4 (h2.mono h3)]; exact h3

lemma seg_triangle (hx : x ∈ K) (hw : w ∈ K) (hz : z ∈ K) : seg K φ x z ⊆ seg K φ x w ∪ seg K φ w z := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hw
  obtain ⟨h3, h4⟩ := H.seg_spec hAF hw hz
  obtain ⟨C, h5, h6⟩ := h1.triangle h3
  rw [H.seg_eq hJ hAF h6 ((h2.union h4).mono h5)]; exact h5

/-- the arcs from `x` are linearly ordered -/
lemma seg_linear (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (hv : v ∈ seg K φ x z) : u ∈ seg K φ x v ∨ v ∈ seg K φ x u := by
  have hK : ∀ w ∈ seg K φ x z, w ∈ K := fun w hw => (H.seg_spec hAF hx hz).2.1 hw
  obtain ⟨h1, h2⟩ := H.seg_split hJ hAF hx hz hu
  obtain ⟨h3, h4⟩ := H.seg_split hJ hAF hx hz hv
  rcases h1 ▸ hv with h | h
  · exact Or.inr h
  rcases h3 ▸ hu with h' | h'
  · exact Or.inl h'
  · obtain ⟨-, h5⟩ := H.seg_split hJ hAF (hK u hu) hz h
    have : u ∈ seg K φ u v ∩ seg K φ v z := ⟨(H.seg_spec hAF (hK u hu) (hK v hv)).1.left_mem, h'⟩
    rw [h5] at this
    rw [mem_singleton_iff.1 this]
    exact Or.inl (H.seg_spec hAF hx (hK v hv)).1.right_mem

/-- if `u ∈ [x, z]` and `x ∈ [u, z]` then `u = x` -/
lemma seg_antisymm (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (h : x ∈ seg K φ u z) : u = x := by
  have h2 := (H.seg_split hJ hAF hx hz hu).2
  have : x ∈ seg K φ x u ∩ seg K φ u z := ⟨(H.seg_spec hAF hx ((H.seg_spec hAF hx hz).2.1 hu)).1.left_mem, h⟩
  rw [h2] at this; exact (mem_singleton_iff.1 this).symm

/-- an end of `[x, z]` is not inside a subarc -/
lemma seg_end (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (hv : v ∈ seg K φ x z) (h : x ∈ seg K φ u v) : x = u ∨ x = v := by
  have hK : ∀ w ∈ seg K φ x z, w ∈ K := fun w hw => (H.seg_spec hAF hx hz).2.1 hw
  rcases H.seg_linear hJ hAF hx hz hu hv with h1 | h1
  · exact Or.inl (H.seg_antisymm hJ hAF hx (hK v hv) h1 h).symm
  · exact Or.inr (H.seg_antisymm hJ hAF hx (hK u hu) h1 (H.seg_symm hJ hAF (hK v hv) (hK u hu) ▸ h)).symm

/-- if the arcs from `y` to `u` and to `v` meet only at `y`, then `y ∈ [u, v]` -/
lemma seg_branch {y : ℂ} (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K) (h : y ∉ seg K φ u v) : ∃ w ≠ y, w ∈ seg K φ y u ∧ w ∈ seg K φ y v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hy hu
  obtain ⟨h3, h4⟩ := H.seg_spec hAF hy hv
  have h5 : seg K φ y u ∩ seg K φ y v = {y} := Subset.antisymm (fun w hw => by
    by_contra hne; exact hcon w hne hw.1 hw.2) (singleton_subset_iff.2 ⟨h1.left_mem, h3.left_mem⟩)
  refine h ?_
  rw [H.seg_eq hJ hAF (h1.symm.concat h3 h5) (h2.union h4)]
  exact Or.inl h1.left_mem

/-- `[u, w]` is small for `u ∈ [x, z]` near `w` -/
lemma seg_small (hx : x ∈ K) (hz : z ∈ K) (hw : w ∈ seg K φ x z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ u ∈ seg K φ x z, dist u w < η → seg K φ u w ⊆ ball w δ := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨γ, a, b, hab, hc, hi, e1, e2, e3⟩ := h1
  rw [← e3] at hw ⊢
  obtain ⟨s, hs, rfl⟩ := hw
  obtain ⟨ψ, p1, p2⟩ := exists_inv isCompact_Icc hc hi
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousOn_iff.1 hc s hs δ hδ
  obtain ⟨η, hη, hη'⟩ := Metric.continuousOn_iff.1 p1 (γ s) ⟨s, hs, rfl⟩ ρ hρ
  refine ⟨η, hη, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hd
  have h3 := hη' _ ⟨t, ht, rfl⟩ hd
  rw [p2 t ht, p2 s hs] at h3
  have h4 : ∀ r ∈ uIcc t s, r ∈ Icc a b ∧ dist r s < ρ := fun r hr => by
    refine ⟨uIcc_subset_Icc ht hs hr, lt_of_le_of_lt ?_ h3⟩
    rw [uIcc_comm] at hr
    rw [dist_comm r, dist_comm t]; exact Real.dist_left_le_of_mem_uIcc hr
  have h5 : Arc (γ t) (γ s) (γ '' uIcc t s) := by
    rcases le_total t s with h | h
    · rw [uIcc_of_le h]; exact Arc.of_param hc hi ht.1 h hs.2
    · rw [uIcc_of_ge h]; exact (Arc.of_param hc hi hs.1 h ht.2).symm
  rw [H.seg_eq hJ hAF h5 (h2.mono (e3 ▸ image_mono fun r hr => (h4 r hr).1))]
  rintro _ ⟨r, hr, rfl⟩
  exact hρ' r (h4 r hr).1 (h4 r hr).2

omit hJ in
/-- `[x, z]` has points near `x` -/
lemma seg_near (hx : x ∈ K) (hz : z ∈ K) (hne : x ≠ z) {ρ : ℝ} (hρ : 0 < ρ) : ∃ u ∈ seg K φ x z, u ≠ x ∧ dist u x < ρ := by
  obtain ⟨γ, a, b, hab, hc, hi, e1, e2, e3⟩ := (H.seg_spec hAF hx hz).1
  have hab' : a < b := lt_of_le_of_ne hab fun h => hne (by rw [← e1, ← e2, h])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hc a (left_mem_Icc.2 hab) ρ hρ
  have ht : a < min b (a + δ / 2) := lt_min hab' (by linarith)
  have ht' : min b (a + δ / 2) ∈ Icc a b := ⟨ht.le, min_le_left _ _⟩
  refine ⟨γ (min b (a + δ / 2)), e3 ▸ ⟨_, ht', rfl⟩, fun h => ht.ne' (hi ht' (left_mem_Icc.2 hab) (h.trans e1.symm)), ?_⟩
  rw [← e1]
  refine hδ' _ ht' ?_
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith [min_le_right b (a + δ / 2)]

/-- there is a last point of a closed set on `[x, z]` -/
lemma seg_last (hx : x ∈ K) (hz : z ∈ K) {C : Set ℂ} (hC : IsClosed (C ∩ seg K φ x z)) (hv : v ∈ C ∩ seg K φ x z) :
    ∃ y ∈ C ∩ seg K φ x z, v ∈ seg K φ x y ∧ ∀ y' ∈ C ∩ seg K φ x z, y ∈ seg K φ x y' → y' = y := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨γ, a, b, hab, hc, hi, e1, e2, e3⟩ := h1
  have hsg : ∀ s ∈ Icc a b, seg K φ x (γ s) = γ '' Icc a s := fun s hs => by
    rw [← e1]; exact H.seg_eq hJ hAF (Arc.of_param hc hi le_rfl hs.1 hs.2) (h2.mono (e3 ▸ image_mono (Icc_subset_Icc le_rfl hs.2)))
  have hI : IsCompact (Icc a b ∩ γ ⁻¹' (C ∩ seg K φ x z)) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left
  obtain ⟨t, ht, rfl⟩ : v ∈ γ '' Icc a b := e3 ▸ hv.2
  obtain ⟨s, ⟨hs, hsC⟩, hs'⟩ := hI.exists_isGreatest ⟨t, ht, hv⟩
  refine ⟨γ s, hsC, ?_, fun y' hy' h => ?_⟩
  · rw [hsg s hs]; exact ⟨t, ⟨ht.1, hs' ⟨ht, hv⟩⟩, rfl⟩
  · obtain ⟨r, hr, rfl⟩ : y' ∈ γ '' Icc a b := e3 ▸ hy'.2
    rw [hsg r hr] at h
    obtain ⟨q, hq, hq'⟩ := h
    have : q = s := hi ⟨hq.1, hq.2.trans hr.2⟩ hs hq'
    rw [le_antisymm (hs' ⟨hr, hy'⟩) (this ▸ hq.2)]

/-- **Lemma A.2 (a)**, first statement: every arc in `K` from `x` to `z` contains `[x, z] ∩ J`. -/
theorem lemma_A_2a (hA : Arc x z A) (hAK : A ⊆ K) : seg K φ x z ∩ frontier K ⊆ A := by
  obtain ⟨B, h1, h2, h3⟩ := H.straighten hA hAK
  rintro w ⟨hw, hw'⟩
  rw [H.seg_eq hJ hAF h1 h2] at hw
  exact (h3 hw).resolve_right fun h => hw'.2 h

/-- **Lemma A.2 (a)**, second statement: a point `w ∈ J` of `[x, z] \ {x, z}` separates `x` from `z` in `K`. -/
theorem lemma_A_2a' (hx : x ∈ K) (hz : z ∈ K) (hw : w ∈ seg K φ x z) (hwJ : w ∈ frontier K) (hwx : w ≠ x) (hwz : w ≠ z) : z ∉ connectedComponentIn (K \ {w}) x := by
  intro hmem
  have := H.lc
  set F : Set K := Subtype.val ⁻¹' ({w}ᶜ : Set ℂ) with hF
  set C := connectedComponentIn F ⟨x, hx⟩ with hC
  have hFo : IsOpen F := isOpen_compl_singleton.preimage continuous_subtype_val
  have hCo : IsOpen C := hFo.connectedComponentIn
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hCo
  have e : K ∩ O = Subtype.val '' C := by rw [← hOC, Subtype.image_preimage_coe]
  have hzC : (⟨z, hz⟩ : K) ∈ C := by
    set D := connectedComponentIn (K \ {w}) x with hD
    have hDK : D ⊆ K \ {w} := connectedComponentIn_subset _ _
    have h1 : IsPreconnected (Subtype.val ⁻¹' D : Set K) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_right.2 (hDK.trans sdiff_subset)]
      exact isPreconnected_connectedComponentIn
    have hxD : (⟨x, hx⟩ : K) ∈ (Subtype.val ⁻¹' D : Set K) := mem_connectedComponentIn (show x ∈ K \ {w} from ⟨hx, hwx.symm⟩)
    have hzD : (⟨z, hz⟩ : K) ∈ (Subtype.val ⁻¹' D : Set K) := hmem
    exact h1.subset_connectedComponentIn hxD (fun u hu => (hDK hu).2) hzD
  have hpre : IsPreconnected (K ∩ O) := by
    rw [e]; exact isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  have hxO : x ∈ K ∩ O := by rw [e]; exact ⟨⟨x, hx⟩, mem_connectedComponentIn (show (⟨x, hx⟩ : K) ∈ F from hwx.symm), rfl⟩
  have hzO : z ∈ K ∩ O := by rw [e]; exact ⟨⟨z, hz⟩, hzC, rfl⟩
  obtain ⟨A, h1, h2⟩ := hAF K H.compact H.lc O hO hpre x hxO z hzO
  have h3 := h1 (H.lemma_A_2a hJ hAF h2 (h1.trans inter_subset_left) ⟨hw, hwJ⟩)
  rw [e] at h3
  obtain ⟨u, hu, rfl⟩ := h3
  exact connectedComponentIn_subset _ _ hu rfl

end Cont
end GeneralMultibrot.PrimitiveRegulatedCore
end
