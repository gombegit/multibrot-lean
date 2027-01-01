/-
Private general-degree Multibrot.
Proper homotopy with endpoints sliding on specified actual ideal
intervals of a canonical strip. All continuity is in canonical ideal
coordinates, not in physical Julia-boundary points. This is the exact
same-lift comparison for coarser/finer marked side classes and permits
the initial and terminal fan-hop slides along their admissible side.
-/
module
public import GeneralMultibrot.CanonicalActualGapLimits

@[expose] public section
open Set Filter Topology Metric Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal

/-- Actual ideal-coordinate path on a universal strip. The finite
endpoint imaginary levels are the prescribed ideal lines (0 or h),
and the endpoint real coordinates belong to the actual marked intervals.
No physical boundary extension is part of the type. -/
structure ProperIdealPath (h e f : ℝ) (J K : Set ℝ) where
  path : C(I,ℂ)
  interior : ∀ t∈Ioo (0:I) 1,path t∈S h
  start : (path 0).re∈J ∧ (path 0).im=e
  finish : (path 1).re∈K ∧ (path 1).im=f

/-- True same-lift proper homotopy for marked intervals: convex
interpolation on the one universal strip. Both interior endpoints and
all intermediate curves are in the actual correct strip. In particular
same-end flower-trivial paths and two-end paths use the same proof. -/
theorem proper_ideal_slide_homotopy {h e f : ℝ} {J K : Set ℝ}
    (hJ : Convex ℝ J) (hK : Convex ℝ K) (α β : ProperIdealPath h e f J K) :
    ∃ H : C(I×I,ℂ),
      (∀ t,H (0,t)=α.path t) ∧ (∀ t,H (1,t)=β.path t) ∧
      (∀ s,∀ t∈Ioo (0:I) 1,H (s,t)∈S h) ∧
      (∀ s,(H (s,0)).re∈J ∧ (H (s,0)).im=e) ∧
      ∀ s,(H (s,1)).re∈K ∧ (H (s,1)).im=f := by
  let H : C(I×I,ℂ) :=
    ⟨fun q=>(1-(q.1:ℝ)) • α.path q.2+(q.1:ℝ) • β.path q.2,by fun_prop⟩
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro t; change (1-(0:I):ℝ) • α.path t+(0:ℝ) • β.path t=α.path t; simp
  · intro t; change (1-(1:I):ℝ) • α.path t+(1:ℝ) • β.path t=β.path t; simp
  · intro s t ht
    exact (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h)
      (α.interior t ht) (β.interior t ht) (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
  · intro s
    change ((1-(s:ℝ)) • α.path 0+(s:ℝ) • β.path 0).re∈J ∧
      ((1-(s:ℝ)) • α.path 0+(s:ℝ) • β.path 0).im=e
    constructor
    · rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      exact hJ α.start.1 β.start.1 (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
    · rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,α.start.2,β.start.2]
      ring
  · intro s
    change ((1-(s:ℝ)) • α.path 1+(s:ℝ) • β.path 1).re∈K ∧
      ((1-(s:ℝ)) • α.path 1+(s:ℝ) • β.path 1).im=f
    constructor
    · rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      exact hK α.finish.1 β.finish.1 (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
    · rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,α.finish.2,β.finish.2]
      ring

end GeneralMultibrot.CanonicalFullContinuum
