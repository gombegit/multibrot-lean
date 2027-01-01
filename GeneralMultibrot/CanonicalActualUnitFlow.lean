/-
Private general-degree Multibrot. The actual measured canonical
family provides the literal identity physical flow with true
unit distortion and Euclidean plane area. On every actual leaf
the position is the original conformal chart and speed is its
actual complex derivative norm on the original height parameter.
-/
module
public import GeneralMultibrot.CanonicalMeasuredFamily

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow

/-- Exact actual no-distortion physical flow of the canonical
rectangles. This is the concrete Flow used in point capacity
and outer physical bad-leaf mass estimates. -/
theorem MeasuredCanonicalFamily.actual_unit_physical_flow
    {ι:Type*} {Y:Set ℂ} {N:ι→Filter ℂ} {P:ι→ℂ→ℂ} {h:ι→ℝ}
    {H:Sys Y N P h} {m:ℕ} {a:Fin m→Arc P h}
    (D:MeasuredCanonicalFamily H a) :
    ∃ F:Flow (lm D.X) volume 1,
      (∀ell∈Lv D.X,∀t∈Ioo (0:ℝ) 1,F.pos (ell,t)=D.q ell.1 ((ell.2:ℂ)+t*Complex.I))∧
      (∀ell∈Lv D.X,∀t∈Ioo (0:ℝ) 1,F.speed (ell,t)=‖deriv (D.q ell.1) ((ell.2:ℂ)+t*Complex.I)‖ₑ) := by
  let T:Set ((Fin m × ℝ) × ℝ):=Lv D.X×ˢ Ioo (0:ℝ) 1
  have hTm:MeasurableSet T:=meas_Lv.prod measurableSet_Ioo
  have hD:∀z∈(univ:Set ℂ),‖fderiv ℝ (id:ℂ→ℂ) z‖^2≤(1:ℝ)*(fderiv ℝ (id:ℂ→ℂ) z).det := by
    intro z hz
    simp [ContinuousLinearMap.det]
  have hArea:AN (id:ℂ→ℂ) univ=volume:=by
    unfold AN
    rw [Measure.restrict_univ]
    have he : (fun z:ℂ=>ENNReal.ofReal ((fderiv ℝ (id:ℂ→ℂ) z).det))=1 := by
      funext z;simp [ContinuousLinearMap.det]
    rw [he,withDensity_one]
  obtain ⟨F,hPos,hSp,_⟩:=D.flow (V:=univ) (g:=id) (κ:=1)
    zero_le_one hD hTm (fun z hz=>hz) (fun z hz=>mem_univ _)
  let F₀:Flow (lm D.X) volume 1:=⟨F.pos,F.speed,F.pos_meas,F.speed_meas,fun S hS=>by
    simpa [hArea] using F.area_le S hS⟩
  refine ⟨F₀,fun ell hell t ht=>?_,fun ell hell t ht=>?_⟩
  · exact hPos (ell,t) ⟨hell,ht⟩
  · have he:=hSp (ell,t) ⟨hell,ht⟩
    simpa [F₀,lp,norm_mul,ofReal_norm] using he

end GeneralMultibrot.CanonicalIdeal
