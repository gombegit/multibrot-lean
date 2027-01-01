/-
SPDX-License-Identifier: Apache-2.0
Actual geometric intersection obstruction for two simultaneously moving
proper lifted paths, without differentiability or transverse crossings.
The shell extension reduces bounded-zero homotopy invariance to the
already-checked plane Poincare–Miranda theorem: a homotopy removing all
zeros would fill the original signed boundary without zeros, impossible.
-/
module
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.PrimitiveLineSimultaneous

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.UnboundedPLYLin

namespace GeneralMultibrot.PrimitiveIntersectionInvariant
noncomputable section
set_option maxHeartbeats 5000000

abbrev Square : Set (ℝ×ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

def squareRadius (z : ℝ×ℝ) : ℝ := max |z.1| |z.2|

theorem radius_cont : Continuous squareRadius := by unfold squareRadius;fun_prop

theorem radius_le_one {z : ℝ×ℝ} (hz : z∈Square) : squareRadius z≤1 :=
  max_le (abs_le.2 hz.1) (abs_le.2 hz.2)

/-- Signed initial boundary and no boundary zeros during the homotopy
force a zero in the final map. The single continuous formula below
fills the inner half-square with the final map and the outer shell
with the boundary homotopy. -/
theorem signed_boundary_homotopy_zero {F : ℝ×(ℝ×ℝ)→ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Square))
    (hBoundary : ∀ s∈Icc (0:ℝ) 1,∀ z∈Square,squareRadius z=1→F (s,z)≠0)
    (hLeft : ∀ y∈Icc (-1:ℝ) 1,(F (0,(y,-1))).re<0)
    (hRight : ∀ y∈Icc (-1:ℝ) 1,0<(F (0,(y,1))).re)
    (hBottom : ∀ x∈Icc (-1:ℝ) 1,0≤(F (0,(-1,x))).im)
    (hTop : ∀ x∈Icc (-1:ℝ) 1,(F (0,(1,x))).im≤0) :
    ∃ z∈Square,F (1,z)=0 := by
  by_contra! hNo
  let R : ℝ×ℝ→ℝ := fun z=>max (1/2) (squareRadius z)
  let s : ℝ×ℝ→ℝ := fun z=>min 1 (2*(1-squareRadius z))
  let u : ℝ×ℝ→(ℝ×ℝ) := fun z=>(z.1/R z,z.2/R z)
  have hR (z : ℝ×ℝ) : 0<R z := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  have hRc : Continuous R := continuous_const.max radius_cont
  have hsC : Continuous s := continuous_const.min (continuous_const.mul (continuous_const.sub radius_cont))
  have huC : Continuous u := (continuous_fst.div hRc fun z=>ne_of_gt (hR z)).prodMk
    (continuous_snd.div hRc fun z=>ne_of_gt (hR z))
  have hS (z : ℝ×ℝ) (hz : z∈Square) : s z∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.2 (radius_le_one hz))),min_le_left _ _⟩
  have hU (z : ℝ×ℝ) : u z∈Square := by
    have ha : |z.1|≤R z := (le_max_left _ _).trans (le_max_right _ _)
    have hb : |z.2|≤R z := (le_max_right _ _).trans (le_max_right _ _)
    constructor <;> apply abs_le.1 <;> rw [abs_div,abs_of_pos (hR _)] <;> exact (div_le_one (hR _)).2 (by assumption)
  let G : ℝ×ℝ→ℂ := fun z=>F (s z,u z)
  have hGc : ContinuousOn G Square := hF.comp (hsC.prodMk huC).continuousOn fun z hz=>⟨hS z hz,hU z⟩
  have hG0 (z : ℝ×ℝ) (hz : z∈Square) : G z≠0 := by
    by_cases hr : squareRadius z≤1/2
    · have hs : s z=1 := min_eq_left (by linarith)
      change F (s z,u z)≠0
      rw [hs]
      exact hNo _ (hU z)
    · have hRr : R z=squareRadius z := max_eq_right (by linarith)
      have hUR : squareRadius (u z)=1 := by
        change max |z.1/R z| |z.2/R z|=1
        rw [abs_div,abs_div,abs_of_pos (hR _),max_div_div_right (hR _).le]
        change squareRadius z / R z=1
        rw [hRr,div_self (by rw [←hRr];exact ne_of_gt (hR z))]
      exact hBoundary _ (hS z hz) _ (hU z) hUR
  have hGBoundary (z : ℝ×ℝ) (hr : squareRadius z=1) : G z=F (0,z) := by
    have hR1 : R z=1 := by norm_num [R,hr]
    have hs0 : s z=0 := by simp [s,hr]
    have hu0 : u z=z := by apply Prod.ext <;> simp [u,hR1]
    change F (s z,u z)=F (0,z)
    rw [hs0,hu0]
  have hRadL (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : squareRadius (y,-1)=1 := by
    change max |y| |(-1:ℝ)|=1
    rw [abs_neg,abs_one,max_eq_right (abs_le.2 hy)]
  have hRadR (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : squareRadius (y,1)=1 := by
    change max |y| |(1:ℝ)|=1
    rw [abs_one,max_eq_right (abs_le.2 hy)]
  have hRadB (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : squareRadius (-1,x)=1 := by
    change max |(-1:ℝ)| |x|=1
    rw [abs_neg,abs_one,max_eq_left (abs_le.2 hx)]
  have hRadT (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : squareRadius (1,x)=1 := by
    change max |(1:ℝ)| |x|=1
    rw [abs_one,max_eq_left (abs_le.2 hx)]
  obtain ⟨y,hy,x,hx,he⟩ := exists_zero_of_signs (h:=G) (t₀:=(-1:ℝ)) (t₁:=1) (b₀:=(-1:ℝ)) (b₁:=1)
    (by norm_num) (by simpa [uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] using hGc)
    (fun y hy=>by rw [uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] at hy;rw [hGBoundary _ (hRadL y hy)];exact hLeft y hy)
    (fun y hy=>by rw [uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] at hy;rw [hGBoundary _ (hRadR y hy)];exact hRight y hy)
    (fun x hx=>by rw [hGBoundary _ (hRadB x hx)];exact hBottom x hx)
    (fun x hx=>by rw [hGBoundary _ (hRadT x hx)];exact hTop x hx)
  rw [uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] at hy
  exact hG0 (y,x) ⟨hy,hx⟩ he

/-- If an initially straightened proper lifted ray separates the two ends
of an initially given lifted horizontal path, simultaneous homotopies
cannot remove all their intersections while every coincidence remains
uniformly inside a compact parameter rectangle. -/
theorem actual_lifted_intersection_invariant
    (e : ℂ≃ₜℂ) {V H : ℝ×ℝ→ℂ}
    (hV : ContinuousOn V (Icc 0 1 ×ˢ univ)) (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hInitial : ∀ x : ℝ,V (0,x)=e (x:ℂ))
    (hBound : ∃ M>0,∀ s∈Icc (0:ℝ) 1,∀ x y : ℝ,V (s,x)=H (s,y)→|x|<M∧|y|<M)
    (hEnds : ∃ B : ℝ,∀ y : ℝ,
      (y≤-B→((e.symm) (H (0,y))).im<0)∧(B≤y→0<((e.symm) (H (0,y))).im)) :
    ∃ x y : ℝ,V (1,x)=H (1,y) := by
  obtain ⟨M,hM,hBound⟩ := hBound
  obtain ⟨B,hEnds⟩ := hEnds
  let R := max M |B|+1
  have hR : 0<R := by dsimp [R];linarith [le_max_left M |B|]
  have hRM : M<R := by dsimp [R];linarith [le_max_left M |B|]
  have hRB : B<R := by dsimp [R];linarith [le_abs_self B,le_max_right M |B|]
  let h : ℝ→ℂ := fun y=>e.symm (H (0,y))
  have hc : ContinuousOn h (Icc (-R) R) := e.symm.continuous.continuousOn.comp
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht=>⟨by simp,trivial⟩) (mapsTo_univ _ _)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn hc
  let S := max M |C|+1
  have hS : 0<S := by dsimp [S];linarith [le_max_left M |C|]
  have hSM : M<S := by dsimp [S];linarith [le_max_left M |C|]
  have hSC : C<S := by dsimp [S];linarith [le_abs_self C,le_max_right M |C|]
  let F : ℝ×(ℝ×ℝ)→ℂ := fun z=>e.symm (V (z.1,S*z.2.2))-e.symm (H (z.1,R*z.2.1))
  have hVc : ContinuousOn (fun z : ℝ×(ℝ×ℝ)=>V (z.1,S*z.2.2)) (Icc 0 1 ×ˢ Square) :=
    hV.comp (by fun_prop : Continuous (fun z : ℝ×(ℝ×ℝ)=>(z.1,S*z.2.2))).continuousOn
      (fun z hz=>⟨hz.1,trivial⟩)
  have hHc : ContinuousOn (fun z : ℝ×(ℝ×ℝ)=>H (z.1,R*z.2.1)) (Icc 0 1 ×ˢ Square) :=
    hH.comp (by fun_prop : Continuous (fun z : ℝ×(ℝ×ℝ)=>(z.1,R*z.2.1))).continuousOn
      (fun z hz=>⟨hz.1,trivial⟩)
  have hFc : ContinuousOn F (Icc 0 1 ×ˢ Square) :=
    (e.symm.continuous.continuousOn.comp hVc (mapsTo_univ _ _)).sub
      (e.symm.continuous.continuousOn.comp hHc (mapsTo_univ _ _))
  have hBdry (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : ℝ×ℝ) (hz : z∈Square) (hr : squareRadius z=1) : F (s,z)≠0 := by
    intro he
    have heq : V (s,S*z.2)=H (s,R*z.1) := e.symm.injective (sub_eq_zero.1 he)
    obtain ⟨hx,hy⟩ := hBound s hs _ _ heq
    have hxy : |z.1|=1∨|z.2|=1 := by
      unfold squareRadius at hr
      rcases max_choice |z.1| |z.2| with h|h
      · exact Or.inl (h.symm.trans hr)
      · exact Or.inr (h.symm.trans hr)
    rcases hxy with hy1|hx1
    · rw [abs_mul,abs_of_pos hR,hy1,mul_one] at hy;linarith
    · rw [abs_mul,abs_of_pos hS,hx1,mul_one] at hx;linarith
  have hF0 (y x : ℝ) : F (0,(y,x))=(S*x:ℝ)-h (R*y) := by
    change e.symm (V (0,S*x))-h (R*y)=_
    rw [hInitial,e.symm_apply_apply]
  have hRe {y : ℝ} (hy : y∈Icc (-1:ℝ) 1) : |(h (R*y)).re|≤C := by
    refine (Complex.abs_re_le_norm _).trans (hC _ ?_)
    refine ⟨?_,?_⟩ <;> nlinarith [hy.1,hy.2,hR]
  obtain ⟨z,hz,he⟩ := signed_boundary_homotopy_zero hFc hBdry
    (fun y hy=>by rw [hF0];simp only [mul_neg,mul_one,Complex.sub_re,Complex.ofReal_re];linarith [neg_abs_le (h (R*y)).re,hRe hy])
    (fun y hy=>by rw [hF0];simp only [mul_one,Complex.sub_re,Complex.ofReal_re];linarith [le_abs_self (h (R*y)).re,hRe hy])
    (fun x hx=>by rw [hF0];simp only [mul_neg,mul_one,Complex.sub_im,Complex.ofReal_im,zero_sub];linarith [(hEnds (-R)).1 (by linarith)])
    (fun x hx=>by rw [hF0];simp only [mul_one,Complex.sub_im,Complex.ofReal_im,zero_sub];linarith [(hEnds R).2 hRB.le])
  exact ⟨S*z.2,R*z.1,e.symm.injective (sub_eq_zero.1 he)⟩

end
end GeneralMultibrot.PrimitiveIntersectionInvariant
