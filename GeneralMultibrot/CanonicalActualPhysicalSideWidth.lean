/-
Private general-degree Multibrot. The width bound for an arbitrary
physical smooth proper marked side family, not just embedded rectangular
leaves. Actual source/far end limits determine the canonical window;
exact smooth speed transport and arbitrary-sheet W3 push its metric to
the physical domain without a multiplicity loss.
-/
module
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ParametricWidth (Curve width)
open GeneralMultibrot.RectangularTrimming (smoothCurve window_trim actual_smooth_overflow_window flatMetric)

abbrev PathI := Ioo (0:ℝ) 1

lemma smoothCurve_eqOn {g f : ℝ→ℂ} {hg : ContinuousOn g PathI} {hf : ContinuousOn f PathI}
    (he : EqOn g f PathI) : smoothCurve g hg=smoothCurve f hf := by
  have hd : ∀ t : PathI,deriv g t=deriv f t := fun t=>
    (Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨PathI,isOpen_Ioo.mem_nhds t.2,he⟩))
  unfold smoothCurve
  congr 1
  · ext t; exact he t.2
  · congr 1; funext t; rw [hd t]

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} {H : Sys Y N P h} {a : Arc P h}

/-- A genuine smooth curve in the physical flower, with its marked source
universal lift given as an actual path. -/
def SmoothMarkedSide (a : Arc P h) (l u l' u' : ℝ) (γ : Curve PathI ℂ) : Prop :=
  ∃ (f : ℝ→ℂ) (fd : DifferentiableOn ℝ f PathI) (fm : MapsTo f PathI (S (h a.e))),
    γ=smoothCurve (P a.e ∘ f) (((H.af a.e).diff.continuousOn).comp fd.continuousOn fm) ∧
    (∃ x∈Ioo l u,Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))) ∧
    (∃ x∈Ioo l' u',Tendsto (a.T ∘ f) (𝓝[<] 1) (𝓝 (x:ℂ)))

/-- Actual physical proper side family has width ≤ overlap+2. The family
may be arbitrary, including nonmeasurable selection of lifted pieces. -/
theorem physical_side_family_width (M : MarkedFlower H a) {l u l' u' : ℝ}
    (Γ : Set (Curve PathI ℂ)) (hΓ : ∀ γ∈Γ,SmoothMarkedSide (H:=H) a l u l' u' γ) :
    width volume Γ≤ENNReal.ofReal (max 0 (min (M.lower u) (M.upper l')-max (M.lower l) (M.upper u'))+2) := by
  let A := max (M.lower l) (M.upper u')
  let B := min (M.lower u) (M.upper l')
  let L := min A B-1
  let R := B+1
  have hLR : L+2≤R := by dsimp [L,R]; linarith [min_le_right A B]
  have hor : R-L=max 0 (B-A)+2 := by
    dsimp [R,L]
    rcases le_total A B with hh|hh
    · rw [min_eq_left hh,max_eq_right (sub_nonneg.mpr hh)]; ring
    · rw [min_eq_right hh,max_eq_left (sub_nonpos.mpr hh)]; ring
  let U := Bx M.R.W
  let S₀ := Icc L R ×ℂ Ioo 0 1
  have hU : IsOpen U := isOpen_Bx _
  have : PolishSpace U := hU.polishSpace
  have hS : MeasurableSet S₀ := by
    change MeasurableSet ((re ⁻¹' Icc L R)∩(im ⁻¹' Ioo 0 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  let Q := P a.e ∘ M.R.Φ
  have Qd : DifferentiableOn ℂ Q U := (H.af _).diff.comp M.R.q.d M.R.q.m
  have Φinj : InjOn M.R.Φ U := by
    intro z hz w hw he; rw [← M.R.q.l _ hz,← M.R.q.l _ hw,he]
  have Qne : ∀ z∈U,deriv Q z≠0 := by
    intro z hz
    rw [show deriv Q z=deriv (P a.e) (M.R.Φ z)*deriv M.R.Φ z from
      (((H.af _).diff.differentiableAt ((isOpen_S _).mem_nhds (M.R.q.m hz))).hasDerivAt.comp z
        (M.R.q.d.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero ((H.af _).deriv_ne _ (M.R.q.m hz))
      (TauCeti.deriv_ne_zero_of_injOn M.R.q.d hU Φinj hz)
  refine (actual_smooth_overflow_window hU hS Qd Qne Γ ?_).trans_eq ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hγf,⟨x,hx,hbot⟩,⟨y,hy,htop⟩⟩ := hΓ γ hγ
    let g := M.R.Ψ ∘ f
    have gd : DifferentiableOn ℝ g PathI := (M.R.q.d'.restrictScalars ℝ).comp fd fm
    have gm : MapsTo g PathI U := M.R.q.m'.comp fm
    have hfg : EqOn (P a.e ∘ f) (Q ∘ g) PathI := fun t ht=>by
      change P a.e (f t)=P a.e (M.R.Φ (M.R.Ψ (f t)))
      rw [M.R.q.r _ (fm ht)]
    have hEv0 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t∈PathI := Ioo_mem_nhdsGT one_pos
    have hEv1 : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈PathI := Ioo_mem_nhdsLT one_pos
    have hbot' : Tendsto g (𝓝[>] 0) (𝓝 (M.lower x:ℂ)) :=
      (M.lowerLim x).comp (tendsto_nhdsWithin_iff.mpr ⟨hbot,hEv0.mono fun t ht=>fm ht⟩)
    have ht : Tendsto (a.T ∘ f) (𝓝[<] 1) (𝓝[S (h a.f)] (y:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htop,hEv1.mono fun t ht=>a.L.m (fm ht)⟩
    have htop' : Tendsto g (𝓝[<] 1) (𝓝 ((M.upper y:ℂ)+I)) := by
      refine ((M.upperLim y).comp ht).congr' ?_
      filter_upwards [hEv1] with t ht
      change M.R.Ψ (a.T' (a.T (f t)))=M.R.Ψ (f t)
      rw [a.L.l _ (fm ht)]
    have hx' : M.lower x∈Ioo (M.lower l) (M.lower u) := ⟨M.lowerMono hx.1,M.lowerMono hx.2⟩
    have hy' : M.upper y∈Ioo (M.upper u') (M.upper l') := ⟨M.upperAnti hy.2,M.upperAnti hy.1⟩
    refine ⟨g,gd,gm,hγf.trans (smoothCurve_eqOn hfg),?_⟩
    apply window_trim hLR gd gm
    · rcases le_total (M.lower l) (M.upper u') with e|e
      · have e' : L+1<M.upper y := by dsimp [L,A]; rw [max_eq_right e]; linarith [min_le_left (M.upper u') B,hy'.1]
        exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp htop')).2 _ e'
      · have e' : L+1<M.lower x := by dsimp [L,A]; rw [max_eq_left e]; linarith [min_le_left (M.lower l) B,hx'.1]
        exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hbot')).2 _ e'
    · rcases le_total (M.lower u) (M.upper l') with e|e
      · have e' : M.lower x<R-1 := by dsimp [R,B]; rw [min_eq_left e]; linarith [hx'.2]
        exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hbot')).1 _ e'
      · have e' : M.upper y<R-1 := by dsimp [R,B]; rw [min_eq_right e]; linarith [hy'.2]
        exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp htop')).1 _ e'
    · exact (ev_lo (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hbot')).1
    · exact (ev_hi (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp htop')).2
  change volume (Icc L R ×ℂ Ioo 0 1)=_
  rw [strip_vol measurableSet_Icc,Real.volume_Icc,ENNReal.ofReal_one,mul_one,hor]

end GeneralMultibrot.CanonicalIdeal
