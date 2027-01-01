/-
Private general-degree Multibrot. Actual conformal width bound for marked
side rectangles in flower coordinates. The support metric is a single
unit-height window; vertical leaves either stay in it and cross vertically,
or exit and traverse one of its two unit horizontal margins. The
measurable partition and length-area estimate are derived, not assumed.
-/
module
public import GeneralMultibrot.CanonicalIntrinsicWidth

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)

/-- A marked side family crossing an actual flower rectangle has width at
most the area of a unit-height window. The endpoint marks guarantee one
point of every leaf to the right of the left margin and one to the left of
the right margin; vertical crossing is also required. -/
theorem rectangle_window_width {W B L R : ℝ} (hW : 0<W)
    (hLR : L+2≤R) {G : ℂ→ℂ} (gd : DifferentiableOn ℂ G (Bx W))
    (gm : MapsTo G (Bx W) (Bx B)) (gi : InjOn G (Bx W))
    (hR : ∀ s∈Ioo 0 W,∃ y∈Ioo (0:ℝ) 1,L+1<(G (s+y*I)).re)
    (hL : ∀ s∈Ioo 0 W,∃ y∈Ioo (0:ℝ) 1,(G (s+y*I)).re<R-1)
    (hbot : ∀ s∈Ioo 0 W,∀ t>0,∃ y∈Ioo (0:ℝ) 1,(G (s+y*I)).im<t)
    (htop : ∀ s∈Ioo 0 W,∀ t<1,∃ y∈Ioo (0:ℝ) 1,t<(G (s+y*I)).im) :
    W≤R-L := by
  classical
  let D := Bx W
  let low : Set ℝ := {s|s∈Ioo 0 W ∧ ∃ y∈Ioo (0:ℝ) 1,(G (s+y*I)).re<L}
  let high : Set ℝ := {s|s∈Ioo 0 W ∧ ∃ y∈Ioo (0:ℝ) 1,R<(G (s+y*I)).re}
  let A₀ := low
  let A₁ := high\low
  let A₂ := Ioo 0 W \ (low∪high)
  have hD : IsOpen D := isOpen_Bx W
  have loO : IsOpen low := by
    have he : low=⋃ y∈Ioo (0:ℝ) 1,Ioo 0 W ∩ (fun s : ℝ=>(G (s+y*I)).re)⁻¹'Iio L := by
      ext s; simp [low]
    rw [he]
    apply isOpen_biUnion
    intro y hy
    have hc : ContinuousOn (fun s : ℝ=>(G (s+y*I)).re) (Ioo 0 W) :=
      continuous_re.comp_continuousOn (gd.continuousOn.comp (by fun_prop) (fun s hs=>bx_pt hs hy))
    exact hc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hiO : IsOpen high := by
    have he : high=⋃ y∈Ioo (0:ℝ) 1,Ioo 0 W ∩ (fun s : ℝ=>(G (s+y*I)).re)⁻¹'Ioi R := by
      ext s; simp [high]
    rw [he]
    apply isOpen_biUnion
    intro y hy
    have hc : ContinuousOn (fun s : ℝ=>(G (s+y*I)).re) (Ioo 0 W) :=
      continuous_re.comp_continuousOn (gd.continuousOn.comp (by fun_prop) (fun s hs=>bx_pt hs hy))
    exact hc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have m₀ : MeasurableSet A₀ := loO.measurableSet
  have m₁ : MeasurableSet A₁ := hiO.measurableSet.diff loO.measurableSet
  have m₂ : MeasurableSet A₂ := measurableSet_Ioo.diff (loO.union hiO).measurableSet
  have s₀ : A₀⊆Ioo 0 W := fun s hs=>hs.1
  have s₁ : A₁⊆Ioo 0 W := fun s hs=>hs.1.1
  have s₂ : A₂⊆Ioo 0 W := sdiff_subset
  have d₀₁ : Disjoint A₀ A₁ := disjoint_left.mpr fun s h0 h1=>h1.2 h0
  have d₀₂ : Disjoint A₀ A₂ := disjoint_left.mpr fun s h0 h2=>h2.2 (Or.inl h0)
  have d₁₂ : Disjoint A₁ A₂ := disjoint_left.mpr fun s h1 h2=>h2.2 (Or.inr h1.1)
  have Aall : A₀∪A₁∪A₂=Ioo 0 W := by
    refine subset_antisymm (union_subset (union_subset s₀ s₁) s₂) ?_
    intro s hs
    by_cases h0 : s∈low
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : s∈high
      · exact Or.inl (Or.inr ⟨h1,h0⟩)
      · exact Or.inr ⟨hs,fun h=>h.elim h0 h1⟩
  let Z := Icc L R ×ℂ Ioo (0:ℝ) 1
  have Zm : MeasurableSet Z := (Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Ioo))
  let E := D∩G⁻¹'Z
  let Ğ : ℂ→ℂ := D.piecewise G (fun _=>0)
  have hmG : Measurable Ğ := gd.continuousOn.measurable_piecewise continuousOn_const hD.measurableSet
  have Em : MeasurableSet E := by
    have he : E=D∩Ğ⁻¹'Z := by ext z; by_cases hz : z∈D <;> simp [E,Ğ,hz]
    rw [he]; exact hD.measurableSet.inter (hmG Zm)
  have ED : E⊆D := inter_subset_left
  let e (A : Set ℝ) := E∩re⁻¹'A
  have em (A : Set ℝ) (hA : MeasurableSet A) : MeasurableSet (e A) :=
    Em.inter (continuous_re.measurable hA)
  have ed (A : Set ℝ) : e A⊆D := inter_subset_left.trans ED
  have eDis {A C : Set ℝ} (h : Disjoint A C) : Disjoint (e A) (e C) :=
    disjoint_left.mpr fun z hz hw=>disjoint_left.mp h hz.2 hw.2
  have eall : e A₀∪e A₁∪e A₂=E := by
    ext z; constructor
    · intro hz; exact hz.elim (fun hz=>hz.elim (fun h=>h.1) (fun h=>h.1)) (fun h=>h.1)
    · intro hz
      have h : z.re∈A₀∪A₁∪A₂ := by rw [Aall]; exact hz.1.1
      rcases h with h|h
      · rcases h with h|h
        · exact Or.inl (Or.inl ⟨hz,h⟩)
        · exact Or.inl (Or.inr ⟨hz,h⟩)
      · exact Or.inr ⟨hz,h⟩
  have cre (s : ℝ) (hs : s∈Ioo 0 W) : ContinuousOn (fun y : ℝ=>(G (s+y*I)).re) (Ioo 0 1) :=
    continuous_re.comp_continuousOn (gd.continuousOn.comp (by fun_prop) (fun y hy=>bx_pt hs hy))
  have cim (s : ℝ) (hs : s∈Ioo 0 W) : ContinuousOn (fun y : ℝ=>(G (s+y*I)).im) (Ioo 0 1) :=
    continuous_im.comp_continuousOn (gd.continuousOn.comp (by fun_prop) (fun y hy=>bx_pt hs hy))
  have plo : ∀ s∈A₀,Ioo L (L+1)⊆(fun y : ℝ=>reCLM (G (s+y*I))) ''
      {y : ℝ|(s+y*I:ℂ)∈e A₀} := by
    intro s hs t ht
    obtain ⟨y1,hy1,h1⟩ := hs.2
    obtain ⟨y2,hy2,h2⟩ := hR s (s₀ hs)
    obtain ⟨y,hy,he⟩ := isPreconnected_Ioo.intermediate_value hy1 hy2 (cre _ (s₀ hs))
      ⟨(h1.trans ht.1).le,(ht.2.trans h2).le⟩
    have hz := bx_pt (s₀ hs) hy
    refine ⟨y,⟨⟨hz,⟨?_,(gm hz).2⟩⟩,by simpa using hs⟩,he⟩
    change (G (s+y*I)).re∈Icc L R
    change (G (s+y*I)).re=t at he
    rw [he]; exact ⟨ht.1.le,by linarith [ht.2]⟩
  have phi : ∀ s∈A₁,Ioo (R-1) R⊆(fun y : ℝ=>reCLM (G (s+y*I))) ''
      {y : ℝ|(s+y*I:ℂ)∈e A₁} := by
    intro s hs t ht
    obtain ⟨y2,hy2,h2⟩ := hs.1.2
    obtain ⟨y1,hy1,h1⟩ := hL s (s₁ hs)
    obtain ⟨y,hy,he⟩ := isPreconnected_Ioo.intermediate_value hy1 hy2 (cre _ (s₁ hs))
      ⟨(h1.trans ht.1).le,(ht.2.trans h2).le⟩
    have hz := bx_pt (s₁ hs) hy
    refine ⟨y,⟨⟨hz,⟨?_,(gm hz).2⟩⟩,by simpa using hs⟩,he⟩
    change (G (s+y*I)).re∈Icc L R
    change (G (s+y*I)).re=t at he
    rw [he]; exact ⟨by linarith [ht.1],ht.2.le⟩
  have pmid : ∀ s∈A₂,Ioo (0:ℝ) 1⊆(fun y : ℝ=>imCLM (G (s+y*I))) ''
      {y : ℝ|(s+y*I:ℂ)∈e A₂} := by
    intro s hs t ht
    obtain ⟨y1,hy1,h1⟩ := hbot s (s₂ hs) t ht.1
    obtain ⟨y2,hy2,h2⟩ := htop s (s₂ hs) t ht.2
    obtain ⟨y,hy,he⟩ := isPreconnected_Ioo.intermediate_value hy1 hy2 (cim _ (s₂ hs)) ⟨h1.le,h2.le⟩
    have hz := bx_pt (s₂ hs) hy
    refine ⟨y,⟨⟨hz,⟨?_,(gm hz).2⟩⟩,by simpa using hs⟩,he⟩
    constructor
    · by_contra! hh; exact hs.2 (Or.inl ⟨s₂ hs,y,hy,hh⟩)
    · by_contra! hh; exact hs.2 (Or.inr ⟨s₂ hs,y,hy,hh⟩)
  let η : ℂ→ℝ≥0∞ := fun z=>ENNReal.ofReal ‖deriv G z‖
  have l₀ : volume A₀≤∫⁻ z in e A₀,η z := by
    have H := vert_len hD gd (em _ m₀) (ed _) reCLM (fun z=>by simpa using abs_re_le_norm z)
      m₀ (ℓ:=1) (fun s hs=>by have := measure_mono (μ:=volume) (plo s hs); rwa [Real.volume_Ioo,add_sub_cancel_left,ENNReal.ofReal_one] at this)
    simpa [η] using H
  have l₁ : volume A₁≤∫⁻ z in e A₁,η z := by
    have H := vert_len hD gd (em _ m₁) (ed _) reCLM (fun z=>by simpa using abs_re_le_norm z)
      m₁ (ℓ:=1) (fun s hs=>by have := measure_mono (μ:=volume) (phi s hs); rwa [Real.volume_Ioo,sub_sub_cancel,ENNReal.ofReal_one] at this)
    simpa [η] using H
  have l₂ : volume A₂≤∫⁻ z in e A₂,η z := by
    have H := vert_len hD gd (em _ m₂) (ed _) imCLM (fun z=>by simpa using abs_im_le_norm z)
      m₂ (ℓ:=1) (fun s hs=>by have := measure_mono (μ:=volume) (pmid s hs); rwa [Real.volume_Ioo,sub_zero,ENNReal.ofReal_one] at this)
    simpa [η] using H
  have hmeasure : volume (Ioo 0 W) = volume A₀+volume A₁+volume A₂ := by
    rw [← Aall,measure_union (disjoint_union_left.mpr ⟨d₀₂,d₁₂⟩) m₂,measure_union d₀₁ m₁]
  have hint : (∫⁻ z in E,η z)=(∫⁻ z in e A₀,η z)+(∫⁻ z in e A₁,η z)+(∫⁻ z in e A₂,η z) := by
    rw [← eall,lintegral_union (em _ m₂) (disjoint_union_left.mpr ⟨eDis d₀₂,eDis d₁₂⟩),
      lintegral_union (em _ m₁) (eDis d₀₁)]
  have hw : ENNReal.ofReal W≤∫⁻ z in E,η z := by
    rw [← sub_zero W,← Real.volume_Ioo,hmeasure,hint]
    exact add_le_add (add_le_add l₀ l₁) l₂
  have harea : volume E≤ENNReal.ofReal W := (measure_mono ED).trans (by change volume (Ioo (0:ℝ) W ×ℂ Ioo (0:ℝ) 1)≤_; rw [vol_Bx']; simp)
  have hvZ : volume (G '' E)≤ENNReal.ofReal (R-L) := by
    have hsub : G '' E⊆Z := by rintro _ ⟨z,hz,rfl⟩; exact hz.2
    have H := measure_mono (μ:=volume) hsub
    rw [show Z=Icc L R ×ℂ Ioo (0:ℝ) 1 from rfl,strip_vol measurableSet_Icc,Real.volume_Icc,
      ENNReal.ofReal_one,mul_one] at H
    exact H
  have hsq : ENNReal.ofReal (W^2)≤ENNReal.ofReal (W*(R-L)) := by
    rw [ENNReal.ofReal_pow hW.le,ENNReal.ofReal_mul hW.le]
    exact (pow_le_pow_left' hw 2).trans ((LA hD gd gi Em ED).trans (mul_le_mul' harea hvZ))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW.le (by linarith : 0≤R-L))] at hsq
  nlinarith

/-- Side width is at most the horizontal overlap length of its precise
endpoint intervals in flower rectangle coordinates, plus two. Derived from
the actual conformal family. For disjoint endpoint intervals the upper
bound is exactly two. -/
theorem side_width_overlap {W B a b c d : ℝ} (hW : 0<W)
    {G : ℂ→ℂ} (gd : DifferentiableOn ℂ G (Bx W)) (gm : MapsTo G (Bx W) (Bx B))
    (gi : InjOn G (Bx W))
    (bot : ∀ s∈Ioo 0 W,∃ x∈Ioo a b,Tendsto (fun y : ℝ=>G (s+y*I)) (𝓝[>] 0) (𝓝 (x:ℂ)))
    (top : ∀ s∈Ioo 0 W,∃ x∈Ioo c d,Tendsto (fun y : ℝ=>G (s+y*I)) (𝓝[<] 1) (𝓝 ((x:ℂ)+I))) :
    W≤max 0 (min b d-max a c)+2 := by
  let u := max a c
  let v := min b d
  let L := min u v-1
  let R := v+1
  have hLR : L+2≤R := by dsimp [L,R]; linarith [min_le_right u v]
  have hor : R-L=max 0 (v-u)+2 := by
    dsimp [R,L]
    rcases le_total u v with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]; ring
  refine (rectangle_window_width hW hLR gd gm gi ?_ ?_ ?_ ?_).trans_eq hor
  · intro s hs
    rcases le_total a c with h|h
    · obtain ⟨x,hx,hl⟩ := top s hs
      have e : L+1<x := by dsimp [L,u]; rw [max_eq_right h]; linarith [min_le_left c v,hx.1]
      exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hl)).2 _ e
    · obtain ⟨x,hx,hl⟩ := bot s hs
      have e : L+1<x := by dsimp [L,u]; rw [max_eq_left h]; linarith [min_le_left a v,hx.1]
      exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hl)).2 _ e
  · intro s hs
    rcases le_total b d with h|h
    · obtain ⟨x,hx,hl⟩ := bot s hs
      have e : x<R-1 := by dsimp [R,v]; rw [min_eq_left h]; linarith [hx.2]
      exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hl)).1 _ e
    · obtain ⟨x,hx,hl⟩ := top s hs
      have e : x<R-1 := by dsimp [R,v]; rw [min_eq_right h]; linarith [hx.2]
      exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hl)).1 _ e
  · intro s hs
    obtain ⟨x,hx,hl⟩ := bot s hs
    exact (ev_lo (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hl)).1
  · intro s hs
    obtain ⟨x,hx,hl⟩ := top s hs
    exact (ev_hi (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hl)).2

end GeneralMultibrot.CanonicalIdeal
