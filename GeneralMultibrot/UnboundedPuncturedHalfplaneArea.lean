/-
Private GeneralMultibrot research development.
Port of degree-neutral Kaarel Kurik source MLC/Thick.lean,
MLC/DiskModel.lean, MLC/GaussA.lean, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Exact area transfer through actual upper-halfplane covers.
-/
module
public import GeneralMultibrot.UnboundedPuncturedArea

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
namespace GeneralMultibrot.UnboundedPuncturedHalfplaneArea
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedCuspTheory hiding Cov
set_option maxHeartbeats 2000000

-- A bookkeeping typeclass occurs in some degree-neutral source
-- declarations because they share the dynamics namespace; it has
-- no occurrence in the actual geometry theorem.
local instance : DynamicsDegree := ⟨2,by decide⟩

variable {Y : Set ℂ} {p : ℍ→ℂ}
lemma ycay_surj (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ∃ z : ℍ, ycay a z = u := by
  refine ⟨⟨cay a u, cay_im a hu⟩, ?_⟩
  have h1 := UnboundedFiniteOrbitArea.one_sub_ne hu
  have h2 := conj_sub_ne ⟨cay a u, cay_im a hu⟩ a
  rw [ycay, div_eq_iff h2]
  change cay a u - a = u * (cay a u - conj (a : ℂ))
  rw [cay]; field_simp; ring

/-- a universal covering by the half-plane, read in the disk -/
noncomputable def disk (p : ℍ → ℂ) (a : ℍ) (u : ℂ) : ℂ := p (UpperHalfPlane.ofComplex (cay a u))

lemma disk_ycay (p : ℍ → ℂ) (a z : ℍ) : disk p a (ycay a z) = p z := by
  rw [disk, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma disk_zero (p : ℍ → ℂ) (a : ℍ) : disk p a 0 = p a := by rw [disk, cay_zero, UpperHalfPlane.ofComplex_apply]

lemma hd_disk {q : ℍ → ℂ} (hq : Hol q) (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt (fun u => q (UpperHalfPlane.ofComplex (cay a u))) (dh q ⟨cay a u, cay_im a hu⟩ * deriv (cay a) u) u := by
  have e1 := hq.hd ⟨cay a u, cay_im a hu⟩
  have e2 := (diff_cay a hu).hasDerivAt
  exact HasDerivAt.comp (h₂ := q ∘ UpperHalfPlane.ofComplex) (h := cay a) u e1 e2

lemma deriv_cay_ne (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : deriv (cay a) u ≠ 0 := fun h0 => by
  have h1 := hd_ycay a ⟨cay a u, cay_im a hu⟩
  have h2 := HasDerivAt.comp (h₂ := fun w : ℂ => (w - a) / (w - conj (a : ℂ))) (h := cay a) u h1 (diff_cay a hu).hasDerivAt
  have h3 : ((fun w : ℂ => (w - a) / (w - conj (a : ℂ))) ∘ cay a) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu)] with v hv
    obtain ⟨z, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hv)
    simp only [Function.comp_apply, cay_ycay, id]; rfl
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id u)
  rw [h0, mul_zero] at h4; exact zero_ne_one h4

lemma hol_ycay {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (a : ℍ) : Hol fun z => g (ycay a z) := fun z => by
  set m : ℂ → ℂ := fun w => (w - a) / (w - conj (a : ℂ)) with hm
  have e : m (z : ℂ) = ycay a z := by rw [hm, ycay]
  have h1 : DifferentiableAt ℂ m z := (hd_ycay a z).differentiableAt
  have h2 : DifferentiableAt ℂ g (m z) := by
    rw [e]; exact hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_ycay_lt a z)))
  have h3 : DifferentiableAt ℂ (g ∘ m) (z : ℂ) := h2.comp (z : ℂ) h1
  have h4 : ((fun z => g (ycay a z)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)] g ∘ m := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show (z : ℂ) ∈ {w : ℂ | (0 : ℝ) < w.im} from z.im_pos)] with w hw
    rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, hm, ycay]
  exact h3.congr_of_eventuallyEq h4

lemma diff_disk_map {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    DifferentiableAt ℂ (fun u => ycay a (F (UpperHalfPlane.ofComplex (cay a u)))) u := by
  have e2 := (hd_disk hF a hu).differentiableAt
  have e3 := (hd_ycay a (F (UpperHalfPlane.ofComplex (cay a u)))).differentiableAt
  exact DifferentiableAt.comp (g := fun w : ℂ => (w - a) / (w - conj (a : ℂ))) u e3 e2

lemma cov_univ (h : Cov Y p) (a : ℍ) : Univ Y (disk p a) where
  diff := fun u hu => (hd_disk h.hol a (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt
  maps := fun u _ => h.maps _
  deriv_ne := fun u hu => by
    have hu' := mem_ball_zero_iff.1 hu
    have h1 : deriv (disk p a) u = _ := (hd_disk h.hol a hu').deriv
    rw [h1]; exact mul_ne_zero (h.dh_ne _) (deriv_cay_ne a hu')
  lift := fun f hf hfm x hx b hb hab => by
    obtain ⟨x, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hx)
    obtain ⟨b, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hb)
    rw [disk_ycay] at hab
    obtain ⟨F, h1, h2, h3⟩ := h.lift (hol_ycay hf a) (fun z => hfm (mem_ball_zero_iff.2 (norm_ycay_lt a z))) (a := x) (b := b) hab
    refine ⟨fun u => ycay a (F (UpperHalfPlane.ofComplex (cay a u))), fun u hu => (diff_disk_map h1 a (mem_ball_zero_iff.1 hu)).differentiableWithinAt,
      fun u _ => mem_ball_zero_iff.2 (norm_ycay_lt _ _), fun u hu => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hu)
      simp only [disk_ycay, h2, cay_ycay, UpperHalfPlane.ofComplex_apply]
    · simp only [cay_ycay, UpperHalfPlane.ofComplex_apply, h3]

/-- the covering is a local isometry -/
lemma lam_dh (h : Cov Y p) (hY : IsOpen Y) (z : ℍ) : lam Y (p z) * ‖dh p z‖ = 1 / z.im := by
  have h1 := (cov_univ h z).lam_mul hY (mem_ball_self one_pos)
  have h2 : HasDerivAt (disk p z) (dh p z * (2 * I * z.im)) 0 := by
    have h3 : HasDerivAt (p ∘ UpperHalfPlane.ofComplex) (dh p z) (cay z 0) := by rw [cay_zero]; exact h.hol.hd z
    exact h3.comp 0 (hd_cay z)
  have hz := z.im_pos
  rw [disk_zero, h2.deriv, norm_zero, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hz.le] at h1
  rw [eq_div_iff hz.ne']
  norm_num at h1
  linarith

/-- the area of a set on which the covering is injective is the area of its image -/
theorem volume_eq (h : Cov Y p) (hY : IsOpen Y) {E : Set ℍ} (hE : MeasurableSet E) (hi : InjOn p E) :
    volume E = ∫⁻ w in p '' E, ENNReal.ofReal (lam Y w ^ 2) := by
  set G := p ∘ UpperHalfPlane.ofComplex
  have hG : ∀ z : ℍ, G z = p z := fun z => by simp [G]
  set M : Set ℂ := (↑) '' E
  have hM : MeasurableSet M := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hE
  have hGM : p '' E = G '' M := by rw [image_image]; exact image_congr fun z _ => (hG z).symm
  have hinj : InjOn G M := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hG, hG] at h
    rw [hi hz hw h]
  rw [UpperHalfPlane.volume_eq_lintegral, hGM, UnboundedCuspTheory.lintegral_image_holo hM (by rintro _ ⟨z, _, rfl⟩; exact h.hol z) hinj]
  refine setLIntegral_congr_fun hM ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := lam_dh h hY z
  beta_reduce
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, hG, mul_comm ‖_‖, show deriv G z = dh p z from rfl, h1, ENNReal.ofReal, ENNReal.coe_inj, ← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [UpperHalfPlane.coe_im, Real.norm_of_nonneg z.im_pos.le]

/-- **`GaussBonnet`** from the bound `≤` for the area -/
theorem gaussBonnet (hA : ∀ E : Finset ℂ, (E : Set ℂ).Nontrivial → ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) ≤ ENNReal.ofReal (2 * π * (E.card - 1))) :
    GaussBonnet := fun S hS p hp E hE hi => by
  rw [volume_eq hp S.finite_toSet.isClosed.isOpen_compl hE hi]
  exact (lintegral_mono_set (by rintro _ ⟨z, _, rfl⟩; exact hp.maps z)).trans (hA S (by rwa [Finset.nontrivial_coe, ← Finset.one_lt_card_iff_nontrivial]))


/-- Actual curvature -1 area bound for an injective chart region
of any upper-halfplane covering of the punctured plane. -/
theorem actual_GaussBonnet : GaussBonnet :=
  gaussBonnet fun E hE=>(GeneralMultibrot.UnboundedPuncturedArea.actual_area E hE).le

end GeneralMultibrot.UnboundedPuncturedHalfplaneArea
