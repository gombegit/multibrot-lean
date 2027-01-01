/-
SPDX-License-Identifier: Apache-2.0
True compactness of all coincidence parameters for simultaneous horizontal
and vertical proper homotopies in the universal cover. The only separation
input concerns their different marked lower-collar components; no winding,
intersection count, or desired global disjointness is presumed.
-/
module
public import GeneralMultibrot.PrimitiveIntersectionInvariant
public import GeneralMultibrot.PrimitiveCanonicalLiftedCuts

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot.PrimitiveIntersectionInvariant

namespace GeneralMultibrot.PrimitiveIntersectionCompactness
noncomputable section
set_option maxHeartbeats 5000000

/-- Uniform approach to the actual disk boundary at the low end. -/
def LowerNear (D : Set ℂ) (f : ℝ×ℝ→ℂ) : Prop :=
  ∀ O : Set ℂ,IsOpen O→D⊆O→∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≤m,f (s,t)∈O

/-- Uniform approach to the actual disk boundary at the high end of a
horizontal arc. -/
def UpperNear (D : Set ℂ) (f : ℝ×ℝ→ℂ) : Prop :=
  ∀ O : Set ℂ,IsOpen O→D⊆O→∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≥m,f (s,t)∈O

/-- True uniform escape to infinity at the high end of a vertical ray. -/
def UpperEscape (f : ℝ×ℝ→ℂ) : Prop :=
  ∀ R : ℝ,∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≥m,R<‖f (s,t)‖

theorem compact_horizontal_bound {D : Set ℂ} (hD : IsCompact D) {f : ℝ×ℝ→ℂ}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) (hL : LowerNear D f) (hU : UpperNear D f) :
    ∃ R : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t : ℝ,‖f (s,t)‖≤R := by
  obtain ⟨R,hDsub⟩ := hD.isBounded.subset_ball (0:ℂ)
  obtain ⟨lo,hlo⟩ := hL _ isOpen_ball hDsub
  obtain ⟨hi,hhi⟩ := hU _ isOpen_ball hDsub
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc lo hi) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hf.mono (prod_mono_right (subset_univ _)))
  refine ⟨max R C,fun s hs t=>?_⟩
  by_cases h1 : t≤lo
  · exact (mem_ball_zero_iff.1 (hlo s hs t h1)).le.trans (le_max_left _ _)
  by_cases h2 : hi≤t
  · exact (mem_ball_zero_iff.1 (hhi s hs t h2)).le.trans (le_max_left _ _)
  exact (hC _ ⟨hs,le_of_not_ge h1,le_of_not_ge h2⟩).trans (le_max_right _ _)

/-- If the lifted ray's lower collar is distinct from both lifted arc-end
collars, every possible physical lifted coincidence stays in a fixed compact
parameter rectangle throughout both homotopies. -/
theorem actual_coincidences_bounded {D : Set ℂ} (hD : IsCompact D)
    (P : ℂ→↥(Dᶜ)) (hP : Continuous P) {V H : ℝ×ℝ→ℂ}
    (hV : ContinuousOn V (Icc 0 1 ×ˢ univ)) (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hVL : LowerNear D (fun z=>(P (V z):ℂ))) (hVT : UpperEscape (fun z=>(P (V z):ℂ)))
    (hHL : LowerNear D (fun z=>(P (H z):ℂ))) (hHU : UpperNear D (fun z=>(P (H z):ℂ)))
    (hSeparate : ∃ m>0,∀ s∈Icc (0:ℝ) 1,∀ x≤-m,∀ y : ℝ,m≤|y|→V (s,x)≠H (s,y)) :
    ∃ M>0,∀ s∈Icc (0:ℝ) 1,∀ x y : ℝ,V (s,x)=H (s,y)→|x|<M∧|y|<M := by
  let v : ℝ×ℝ→ℂ := fun z=>(P (V z):ℂ)
  let h : ℝ×ℝ→ℂ := fun z=>(P (H z):ℂ)
  have hvc : ContinuousOn v (Icc 0 1 ×ˢ univ) := (continuous_subtype_val.comp hP).continuousOn.comp hV (mapsTo_univ _ _)
  have hhc : ContinuousOn h (Icc 0 1 ×ˢ univ) := (continuous_subtype_val.comp hP).continuousOn.comp hH (mapsTo_univ _ _)
  have hOutV (z : ℝ×ℝ) : v z∉D := (P (V z)).property
  have hOutH (z : ℝ×ℝ) : h z∉D := (P (H z)).property
  obtain ⟨m,hm,hSep⟩ := hSeparate
  obtain ⟨R,hR⟩ := compact_horizontal_bound hD hhc hHL hHU
  obtain ⟨hi,hhi⟩ := hVT R
  let K := h '' (Icc (0:ℝ) 1 ×ˢ Icc (-m) m)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hhc.mono (prod_mono_right (subset_univ _)))
  have hDK : D⊆Kᶜ := by
    rintro z hz ⟨w,hw,rfl⟩
    exact hOutH w hz
  obtain ⟨lo,hlo⟩ := hVL (Kᶜ) hK.isClosed.isOpen_compl hDK
  let a := max |lo| (max m |hi|)+1
  have ha : 0<a := by dsimp [a];linarith [abs_nonneg lo,le_max_left |lo| (max m |hi|)]
  have hXa (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (x y : ℝ) (he : V (s,x)=H (s,y)) : |x|<a := by
    have he' : v (s,x)=h (s,y) := congrArg (fun z=>(P z:ℂ)) he
    by_contra! hn
    have hh : x≤-a∨a≤x := (le_abs.1 hn).elim Or.inr (fun h=>Or.inl (by linarith))
    rcases hh with hneg|hpos
    · have hxm : x≤-m := by dsimp [a] at hneg;linarith [le_max_left m |hi|,le_max_right |lo| (max m |hi|)]
      by_cases hym : m≤|y|
      · exact hSep s hs x hxm y hym he
      · have hKmem : h (s,y)∈K := ⟨(s,y),⟨hs,abs_le.1 (le_of_not_ge hym)⟩,rfl⟩
        have hxlo : x≤lo := by dsimp [a] at hneg;linarith [neg_abs_le lo,le_max_left |lo| (max m |hi|)]
        exact hlo s hs x hxlo (show v (s,x)∈K from he'.symm ▸ hKmem)
    · have hxhi : hi≤x := by dsimp [a] at hpos;linarith [le_abs_self hi,le_max_right m |hi|,le_max_right |lo| (max m |hi|)]
      exact (not_lt_of_ge (hR s hs y)) (he' ▸ hhi s hs x hxhi)
  let K' := v '' (Icc (0:ℝ) 1 ×ˢ Icc (-a) a)
  have hK' : IsCompact K' := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hvc.mono (prod_mono_right (subset_univ _)))
  have hDK' : D⊆K'ᶜ := by
    rintro z hz ⟨w,hw,rfl⟩
    exact hOutV w hz
  obtain ⟨lo',hlo'⟩ := hHL _ hK'.isClosed.isOpen_compl hDK'
  obtain ⟨hi',hhi'⟩ := hHU _ hK'.isClosed.isOpen_compl hDK'
  let b := max |lo'| |hi'|+1
  have hb : 0<b := by dsimp [b];linarith [abs_nonneg lo',le_max_left |lo'| |hi'|]
  have hYb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (x y : ℝ) (he : V (s,x)=H (s,y)) : |y|<b := by
    have hx := hXa s hs x y he
    have hKmem : v (s,x)∈K' := ⟨(s,x),⟨hs,abs_le.1 hx.le⟩,rfl⟩
    have he' : v (s,x)=h (s,y) := congrArg (fun z=>(P z:ℂ)) he
    by_contra! hn
    have hh : y≤-b∨b≤y := (le_abs.1 hn).elim Or.inr (fun h=>Or.inl (by linarith))
    rcases hh with hneg|hpos
    · have hyl : y≤lo' := by dsimp [b] at hneg;linarith [neg_abs_le lo',le_max_left |lo'| |hi'|]
      exact hlo' s hs y hyl (show h (s,y)∈K' from he' ▸ hKmem)
    · have hyh : hi'≤y := by dsimp [b] at hpos;linarith [le_abs_self hi',le_max_right |lo'| |hi'|]
      exact hhi' s hs y hyh (show h (s,y)∈K' from he' ▸ hKmem)
  refine ⟨max a b,ha.trans_le (le_max_left _ _),fun s hs x y he=>
    ⟨(hXa s hs x y he).trans_le (le_max_left _ _),(hYb s hs x y he).trans_le (le_max_right _ _)⟩⟩

/-- The compact coincidence bound and the actual moving intersection
obstruction yield a true final physical intersection. -/
theorem actual_proper_intersection_obstruction {D : Set ℂ} (hD : IsCompact D)
    (P : ℂ→↥(Dᶜ)) (hP : Continuous P) (e : ℂ≃ₜℂ) {V H : ℝ×ℝ→ℂ}
    (hV : ContinuousOn V (Icc 0 1 ×ˢ univ)) (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hVL : LowerNear D (fun z=>(P (V z):ℂ))) (hVT : UpperEscape (fun z=>(P (V z):ℂ)))
    (hHL : LowerNear D (fun z=>(P (H z):ℂ))) (hHU : UpperNear D (fun z=>(P (H z):ℂ)))
    (hSeparate : ∃ m>0,∀ s∈Icc (0:ℝ) 1,∀ x≤-m,∀ y : ℝ,m≤|y|→V (s,x)≠H (s,y))
    (hInitial : ∀ x : ℝ,V (0,x)=e (x:ℂ))
    (hEnds : ∃ B : ℝ,∀ y : ℝ,
      (y≤-B→((e.symm) (H (0,y))).im<0)∧(B≤y→0<((e.symm) (H (0,y))).im)) :
    ∃ x y : ℝ,P (V (1,x))=P (H (1,y)) := by
  obtain ⟨x,y,he⟩ := actual_lifted_intersection_invariant e hV hH hInitial
    (actual_coincidences_bounded hD P hP hV hH hVL hVT hHL hHU hSeparate) hEnds
  exact ⟨x,y,congrArg P he⟩

end
end GeneralMultibrot.PrimitiveIntersectionCompactness
