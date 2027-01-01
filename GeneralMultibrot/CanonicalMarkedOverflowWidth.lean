/-
Private general-degree Multibrot. AL §5.1.1, 5.1.3, 5.1.4 for actual
universal covers and physical smooth proper side families. The complete
marked HP quadrilateral supplies true side limits, and the existing
holomorphic immersion overflow theorem pushes the admissible flat
metric through all sheets. No finite-sheet assumption in (W3).
-/
module
public import GeneralMultibrot.CanonicalHPFourSides
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth
public import GeneralMultibrot.HolomorphicRectangleWidth

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open FoliatedRectangleFlow (Bx isOpen_Bx)
open ParametricWidth (Curve width length)
open RectangularTrimming (smoothCurve actual_smooth_overflow_window flatMetric unit_of_coordinate)

lemma isOpen_upperHP : IsOpen upperHP := isOpen_lt continuous_const continuous_im

/-- Physical side family represented by actual smooth proper lifts in
one universal half-plane (possibly many sheet projections). -/
def SmoothHPMarkedSide (P : ℂ→ℂ) (Pd : DifferentiableOn ℂ P upperHP)
    (A B : Set ℝ) (γ : Curve PathI ℂ) : Prop :=
  ∃ (f : ℝ→ℂ) (fd : DifferentiableOn ℝ f PathI) (fm : MapsTo f PathI upperHP),
    γ=smoothCurve (P∘f) (Pd.continuousOn.comp fd.continuousOn fm) ∧
    (∃ x∈A,Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) ∧
    (∃ x∈B,Tendsto f (𝓝[<] 1) (𝓝 (x:ℂ)))

/-- Exact intrinsic width bound, for arbitrary actual physical side
families, including nonembedded families of pieces and infinitely many
covering sheets. -/
theorem physical_marked_HP_width {W : ℝ} {A B : Set ℝ} {F G P : ℂ→ℂ}
    (H : FullMarkedHPRectangle W A B F G)
    (Pd : DifferentiableOn ℂ P upperHP) (Pne : ∀ z∈upperHP,deriv P z≠0)
    (Γ : Set (Curve PathI ℂ)) (hΓ : ∀ γ∈Γ,SmoothHPMarkedSide P Pd A B γ) :
    width volume Γ≤ENNReal.ofReal W := by
  let U := Bx W
  have hU : IsOpen U := isOpen_Bx _
  have : PolishSpace U := hU.polishSpace
  let Q := P ∘ F
  have Qd : DifferentiableOn ℂ Q U := Pd.comp H.rect.d H.rect.m
  have Fi : InjOn F U := by
    intro z hz w hw e
    rw [← H.rect.l z hz,← H.rect.l w hw,e]
  have Qne : ∀ z∈U,deriv Q z≠0 := by
    intro z hz
    rw [show deriv Q z=deriv P (F z)*deriv F z from
      ((Pd.differentiableAt (isOpen_upperHP.mem_nhds (H.rect.m hz))).hasDerivAt.comp z
        (H.rect.d.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (Pne _ (H.rect.m hz))
      (TauCeti.deriv_ne_zero_of_injOn H.rect.d hU Fi hz)
  refine (actual_smooth_overflow_window hU hU.measurableSet Qd Qne Γ ?_).trans_eq ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hEq,⟨x,hx,hxlim⟩,⟨y,hy,hylim⟩⟩ := hΓ γ hγ
    let g := G ∘ f
    have gd : DifferentiableOn ℝ g PathI := (H.rect.d'.restrictScalars ℝ).comp fd fm
    have gm : MapsTo g PathI U := H.rect.m'.comp fm
    have hfg : EqOn (P∘f) (Q∘g) PathI := fun t ht=>by
      change P (f t)=P (F (G (f t)))
      rw [H.rect.r _ (fm ht)]
    have hbot := (H.bot x hx).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim,(show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t∈PathI from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>fm ht)⟩)
    have htop := (H.top y hy).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hylim,(show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈PathI from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>fm ht)⟩)
    refine ⟨g,gd,gm,hEq.trans (smoothCurve_eqOn hfg),?_⟩
    apply unit_of_coordinate gd hU.measurableSet imCLM abs_im_le_norm (a:=0)
    intro t ht
    have ht' : t∈Ioo (0:ℝ) 1 := by simpa using ht
    obtain ⟨s,hs,hs'⟩ := (ev_lo hbot).1 t ht'.1
    obtain ⟨v,hv,hv'⟩ := (ev_hi htop).2 t ht'.2
    obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hs hv
      (continuous_im.comp_continuousOn gd.continuousOn) ⟨hs'.le,hv'.le⟩
    exact ⟨u,⟨hu,gm hu⟩,he⟩
  change volume (Bx W)=_
  rw [Bx,vol_Bx'];simp

/-- For genuine marked side rectangles on two different surfaces, any
actual holomorphic lift carrying their two marked ends to the prescribed
ends (with ordinary interior-side limits) gives the required monotonic
width inequality. The surface lift is not required to be injective. -/
theorem actual_marked_HP_monotone {W V : ℝ} {A B C D : Set ℝ} {F G P Q T : ℂ→ℂ}
    (H : FullMarkedHPRectangle W A B F G)
    (K : FullMarkedHPRectangle V C D P Q)
    (Td : DifferentiableOn ℂ T upperHP) (Tm : MapsTo T upperHP upperHP)
    (Tb : ∀ x∈A,∃ y∈C,Tendsto T (𝓝[upperHP] (x:ℂ)) (𝓝 (y:ℂ)))
    (Te : ∀ x∈B,∃ y∈D,Tendsto T (𝓝[upperHP] (x:ℂ)) (𝓝 (y:ℂ))) :
    W≤V := by
  let R := Q ∘ T ∘ F
  have Rd : DifferentiableOn ℂ R (Bx W) :=
    K.rect.d'.comp (Td.comp H.rect.d H.rect.m) (Tm.comp H.rect.m)
  have Rm : MapsTo R (Bx W) (Bx V) := K.rect.m'.comp (Tm.comp H.rect.m)
  apply HolomorphicRectangleWidth.noninjective_holomorphic_width H.rect.pos K.rect.pos Rd Rm
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := H.rect.start s hs
    obtain ⟨y,hy,hl⟩ := Tb x hx
    have hF : Tendsto (fun t : ℝ=>F (s+t*I)) (𝓝[>] 0) (𝓝[upperHP] (x:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,(show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t∈PathI from Ioo_mem_nhdsGT one_pos).mono
        (fun t ht=>H.rect.m (bx_pt hs ht))⟩
    have hT : Tendsto (fun t : ℝ=>T (F (s+t*I))) (𝓝[>] 0) (𝓝[upperHP] (y:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl.comp hF,(show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t∈PathI from Ioo_mem_nhdsGT one_pos).mono
        (fun t ht=>Tm (H.rect.m (bx_pt hs ht)))⟩
    exact (K.bot y hy).comp hT
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := H.rect.fin s hs
    obtain ⟨y,hy,hl⟩ := Te x hx
    have hF : Tendsto (fun t : ℝ=>F (s+t*I)) (𝓝[<] 1) (𝓝[upperHP] (x:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,(show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈PathI from Ioo_mem_nhdsLT one_pos).mono
        (fun t ht=>H.rect.m (bx_pt hs ht))⟩
    have hT : Tendsto (fun t : ℝ=>T (F (s+t*I))) (𝓝[<] 1) (𝓝[upperHP] (y:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl.comp hF,(show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈PathI from Ioo_mem_nhdsLT one_pos).mono
        (fun t ht=>Tm (H.rect.m (bx_pt hs ht)))⟩
    exact (K.top y hy).comp hT

/-- True physical marked wide families cannot have interlacing ideal
side classes. This also controls any self-link by a nontrivial deck
translate once both lifts are put in the same universal coordinate. -/
theorem actual_linked_physical_width {W V : ℝ} {A B C D : Set ℝ}
    {F G P Q p : ℂ→ℂ}
    (H : FullMarkedHPRectangle W A B F G)
    (K : FullMarkedHPRectangle V C D P Q)
    (pd : DifferentiableOn ℂ p upperHP) (pne : ∀ z∈upperHP,deriv p z≠0)
    (Γ Δ : Set (Curve PathI ℂ))
    (hΓ : ∀ γ∈Γ,SmoothHPMarkedSide p pd A B γ)
    (hΔ : ∀ γ∈Δ,SmoothHPMarkedSide p pd C D γ)
    (horder : ∀ a∈A,∀ b∈B,∀ c∈C,∀ d∈D,a<c∧c<b∧d∉Icc a b) :
    width volume Γ*width volume Δ≤1 := by
  have hW := physical_marked_HP_width H pd pne Γ hΓ
  have hV := physical_marked_HP_width K pd pne Δ hΔ
  have h := actual_linked_rectangle_width H.rect K.rect horder
  refine (mul_le_mul' hW hV).trans ?_
  rw [← ENNReal.ofReal_mul H.rect.pos.le,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

end GeneralMultibrot.CanonicalIdeal
