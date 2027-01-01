/- Recovery reconstruction: actual escaping original labels are
cleaned only by genuine null sets: the contour Sard labels and
the finite real projections of actual regular-source punctures.
The transverse mass is EXACTLY unchanged. The whole positive
maximal source interval then lies in the same regular domain. -/
module
public import GeneralMultibrot.ActualALEscapeNullRegistry
public import GeneralMultibrot.ActualALSewnRegularCover
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALEscapeNullRegistry
namespace GeneralMultibrot.ActualALEscapeCleanLabels
set_option maxHeartbeats 2500000
variable {m n:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)
variable (hInj:∀i,InjOn (q i) (Bx (X i)))
variable {E:Set ℂ}(hE:E.Finite)
variable (Γ:Fin n→ℝ→ℂ)(hΓ:∀i t,DifferentiableAt ℝ (Γ i) t)

include hInj hE in
theorem actual_puncture_bad_finite(i:Fin m):
    (Complex.re '' ((L i).Good∩(L i).endpoint⁻¹'E)).Finite:=by
  have hO:=(L i).actual_partial_lift_open_holomorphic
  have hI:InjOn (L i).endpoint (L i).Good:=by
    intro z hz w hw he
    apply hInj i (hO.2.1 hz) (hO.2.1 hw)
    rw[←((L i).endpoint_maps_eq hz).2,←((L i).endpoint_maps_eq hw).2,he]
  exact (Set.Finite.of_finite_image (hE.subset (by rintro _ ⟨z,hz,rfl⟩;exact hz.2)) (hI.mono inter_subset_left)).image Complex.re

include hInj hE hΓ in
theorem actual_escape_clean_labels {Bad:Set (Fin m×ℝ)}(hBad:MeasurableSet Bad):
    ∃S₀:Set (Fin m×ℝ),MeasurableSet S₀∧S₀⊆Bad∧lm X S₀=lm X Bad∧
      (∀ℓ∈S₀,∀t:ℝ,linePt ℓ.2 t∈(L ℓ.1).Good→(L ℓ.1).endpoint (linePt ℓ.2 t)∉E)∧
      ∀ℓ∈S₀,∀a b:ℝ,(∀t∈Icc a b,linePt ℓ.2 t∈(L ℓ.1).Good)→
        {t∈Icc a b|∃i,(L ℓ.1).endpoint (linePt ℓ.2 t)∈Γ i '' Icc 0 1}.Finite:=by
  choose N hNm hN hFin using fun i=>actual_escape_null_registry (L i) Γ hΓ (hInj i)
  let V(i:Fin m):Set ℝ:=Complex.re '' ((L i).Good∩(L i).endpoint⁻¹'E)
  have hV(i:Fin m):(V i).Finite:=actual_puncture_bad_finite L hInj hE i
  let U(i:Fin m):Set ℝ:=N i∪V i
  have hUm(i:Fin m):MeasurableSet (U i):=(hNm i).union (hV i).measurableSet
  have hUn(i:Fin m):volume (U i)=0:=measure_union_null (hN i) ((hV i).measure_zero volume)
  let B₀:Set (Fin m×ℝ):={z|z.2∈U z.1}
  have hBm:MeasurableSet B₀:=by
    rw[show B₀=⋃i:Fin m,({i}:Set (Fin m))×ˢU i by ext z;simp[B₀]]
    exact MeasurableSet.iUnion fun i=>(measurableSet_singleton i).prod (hUm i)
  have hB:lm X B₀=0:=by
    rw[lm_apply hBm]
    apply Finset.sum_eq_zero
    intro i hi
    exact measure_mono_null inter_subset_left (hUn i)
  let S₀:=Bad\B₀
  have hAE:∀ᵐ z ∂lm X,z∉B₀:=ae_iff.2 (by simpa only[not_not,Set.setOf_mem_eq] using hB)
  have hMass:lm X S₀=lm X Bad:=by
    apply measure_congr
    filter_upwards[hAE] with z hz
    simp[S₀,hz]
  refine ⟨S₀,hBad.diff hBm,diff_subset,hMass,?_,?_⟩
  · intro ℓ hℓ t ht hz
    apply hℓ.2
    right
    exact ⟨linePt ℓ.2 t,⟨ht,hz⟩,by simp[linePt]⟩
  · intro ℓ hℓ a b hGood
    exact hFin ℓ.1 ℓ.2 (fun h=>hℓ.2 (Or.inl h)) a b hGood
end GeneralMultibrot.ActualALEscapeCleanLabels
