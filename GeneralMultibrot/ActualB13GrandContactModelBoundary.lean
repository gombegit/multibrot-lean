/- Actual model frontier of a genuine return with countable early contacts of a boundary
all-repelling parameter, with the independent full supported
coefficient obstruction retained. No assertion of model frontier
is used in the proof of that coefficient obstruction. -/
module
public import GeneralMultibrot.ActualB13GrandContactNullModelNoInvariantCoefficient
public import GeneralMultibrot.ActualPrimitiveModelBoundaryFromExteriorMotion
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveModelNoInvariantCoefficient
open GeneralMultibrot.ActualPrimitiveModelBoundaryFromExteriorMotion
open GeneralMultibrot.RigidityCoefficientSpread
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPrimitiveModelBoundary
set_option maxHeartbeats 1800000

theorem actual_grand_contact_model_frontier {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (R:MarkedReturnData d p a)
    (hContact:∀j:ℕ,0<j→j<p→(littleFill R.L∩((criticalIter d a)^[j] '' littleFill R.L)).Countable)
    {H:ℂ≃ₜℂ}{γ:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H γ)(hH0:H 0=0)
    {O:Set ℂ}(hO:IsOpen O)(hKO:littleFill R.L⊆O)
    (hImage:H '' littleFill R.L=filledJuliaSet d b)
    (hConj:∀z∈O,H ((criticalIter d a)^[p] z)=criticalIter d b (H z))
    (hHybrid:∀ᵐ z:ℂ,z∈littleFill R.L → DifferentiableAt ℂ H z):
    b∈frontier (multibrotSet d)∧interior (filledJuliaSet d b)=∅∧
      ∀β:NoWanderingDomains.BeltramiCoeff,
        (∀z∉filledJuliaSet d b,β.μ z=0) → 
        (∀ᵐ z:ℂ,β.μ (criticalIter d b z)*conj (dd d z)=β.μ z*dd d z) → 
        ∀ᵐ z:ℂ,β.μ z=0:=by
  have hβ:=actual_grand_contact_null_model_no_invariant_coefficient hd hp ha haB R hContact hH hH0 hO hKO hImage hConj hHybrid
  have hAEmpty:=actual_repellingInfinite_boundary_no_interior hd ha haB
  have hBEmpty:interior (filledJuliaSet d b)=∅:=by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    let W:=H⁻¹'interior (filledJuliaSet d b)
    have hWo:IsOpen W:=isOpen_interior.preimage H.continuous
    have hW:W⊆filledJuliaSet d a:=by
      intro w hw
      obtain ⟨u,hu,he⟩:=hImage.symm ▸ interior_subset hw
      have he':u=w:=H.injective he
      exact littleCycle_subset_filled hp R.L (mem_littleCycle.2 ⟨0,hp,w,he' ▸ hu,by simp⟩)
    have hZ:H.symm z∈W:=by change H (H.symm z)∈interior (filledJuliaSet d b);rwa [H.apply_symm_apply]
    have hInt:H.symm z∈interior (filledJuliaSet d a):=(interior_maximal hW hWo) hZ
    rw [hAEmpty] at hInt
    exact hInt
  have hb:b∈multibrotSet d:=by
    apply (mem_multibrotSet_iff_zero_mem_filled d b).2
    rw [←hImage,←hH0];exact mem_image_of_mem _ R.zero
  exact ⟨actual_empty_interior_no_invariant_model_frontier hd hb hBEmpty hβ,hBEmpty,hβ⟩

end GeneralMultibrot.ActualPrimitiveModelBoundary
