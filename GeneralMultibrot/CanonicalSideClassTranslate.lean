/-
Private general-degree Multibrot. Actual marked proper side paths respect
the genuine flower deck-class equivalence, with the same physical speed
curve and both explicit integer offsets. Wide physical side families force
their underlying flower width >2, enabling use of the actual complete list.
-/
module
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth (Curve width)

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} (H : Sys Y N P h) {a b : Arc P h}

/-- Actual side-path equivalence with explicit physical deck translations.
The same curve (including speed measure) is represented at the new flower. -/
theorem smooth_marked_side_translate {n m : ℤ}
    (he : a.e=b.e) (hf : a.f=b.f)
    (eq : ∀ z∈S (h a.e),b.T (z+n)=a.T z+m)
    {l u l' u' : ℝ} {γ : Curve PathI ℂ}
    (D : SmoothMarkedSide (H:=H) a l u l' u' γ) :
    SmoothMarkedSide (H:=H) b (l+n) (u+n) (l'+m) (u'+m) γ := by
  obtain ⟨f,fd,fm,hγ,⟨x,hx,hxlim⟩,⟨y,hy,hylim⟩⟩ := D
  let g : ℝ→ℂ := fun t=>f t+n
  have gd : DifferentiableOn ℝ g PathI := fd.add_const _
  have gm : MapsTo g PathI (S (h b.e)) := fun t ht=>he ▸ add_mem (fm ht) n
  have hfg : EqOn (P a.e ∘ f) (P b.e ∘ g) PathI := fun t ht=>by
    change P a.e (f t)=P b.e (f t+n)
    rw [← he,(H.af a.e).per (fm ht)]
  refine ⟨g,gd,gm,hγ.trans (smoothCurve_eqOn hfg),⟨x+n,?_,?_⟩,⟨y+m,?_,?_⟩⟩
  · exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · have h := hxlim.add_const (n:ℂ)
    simpa [g,ofReal_add,ofReal_intCast] using h
  · exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · have h : Tendsto (fun t=>a.T (f t)+(m:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 ((y+m:ℝ):ℂ)) := by
      simpa [Function.comp_def,ofReal_add,ofReal_intCast] using hylim.add_const (m:ℂ)
    refine h.congr' ?_
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈PathI from Ioo_mem_nhdsLT one_pos] with t ht
    exact (eq _ (fm ht)).symm

/-- A physical side family wider than four has underlying nontrivial
flower width >2; no completeness of curve lifts is postulated. -/
theorem physical_side_wide_flower {l u l' u' : ℝ} (Γ : Set (Curve PathI ℂ))
    (hΓ : ∀ γ∈Γ,SmoothMarkedSide (H:=H) a l u l' u' γ)
    (hW : 4<width volume Γ) : 2<a.wid := by
  obtain ⟨M⟩ := exists_marked_flower H a
  have e := physical_side_family_width M Γ hΓ
  have h1 := (M.lowerMaps (mem_univ l)).1
  have h2 := (M.lowerMaps (mem_univ u)).2
  have H : max 0 (min (M.lower u) (M.upper l')-max (M.lower l) (M.upper u'))≤M.R.W := by
    refine max_le M.R.q.pos.le ?_
    have he : min (M.lower u) (M.upper l')≤M.lower u := min_le_left _ _
    have he' : M.lower l≤max (M.lower l) (M.upper u') := le_max_left _ _
    linarith
  by_contra! hh
  have hw : M.R.W≤2 := by rw [← M.R.wid]; exact hh
  have hb : width volume Γ≤4 := e.trans (by
    have h4 : max 0 (min (M.lower u) (M.upper l')-max (M.lower l) (M.upper u'))+2≤4 := by linarith
    exact (ENNReal.ofReal_le_ofReal h4).trans_eq (by norm_num))
  exact (not_lt_of_ge hb) hW

end GeneralMultibrot.CanonicalIdeal
