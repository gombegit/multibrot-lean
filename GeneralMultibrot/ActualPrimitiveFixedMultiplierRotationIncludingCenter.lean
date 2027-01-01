/- Exact marked model alignment for equal fixed-point multipliers,
also at zero: the zero case forces both unicritical parameters to
be the actual center 0, so no rotation is needed. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierLabelRotation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveFixedMultiplierLabelRotation
namespace GeneralMultibrot.ActualPrimitiveFixedMultiplierRotationIncludingCenter

theorem actual_same_fixed_multiplier_align_hybrid_all {d:ℕ}(hd:2≤d)
    {a b x z:ℂ}(hx:criticalIter d a x=x)(hz:criticalIter d b z=z)
    (hMul:(d:ℂ)*x^(d-1)=(d:ℂ)*z^(d-1))
    {K N:Set ℂ}{F:ℂ→ℂ}{J:ℂ≃ₜℂ}{β:BeltramiCoeff}
    (hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''K=filledJuliaSet d b)
    (hConj:∀w∈N,J (F w)=criticalIter d b (J w))
    (hHybrid:∀ᵐ w:ℂ,w∈K→DifferentiableAt ℂ J w):
    ∃H:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic H γ∧H 0=0∧
      H ''K=filledJuliaSet d a∧
      (∀w∈N,H (F w)=criticalIter d a (H w))∧
      (∀ᵐ w:ℂ,w∈K→DifferentiableAt ℂ H w):=by
  by_cases hz0:z=0
  · have hx0:x=0:=by
      by_contra he
      rw[hz0,zero_pow (by omega),mul_zero] at hMul
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ he) hMul
    have ha:a=0:=by simpa[criticalIter,hx0,zero_pow (by omega:d≠0)] using hx
    have hb:b=0:=by simpa[criticalIter,hz0,zero_pow (by omega:d≠0)] using hz
    have he:a=b:=ha.trans hb.symm
    rw[he]
    exact ⟨J,β,hJ,hJ0,hMap,hConj,hHybrid⟩
  · exact actual_same_fixed_multiplier_align_hybrid hd hx hz hz0 hMul hJ hJ0 hMap hConj hHybrid

end GeneralMultibrot.ActualPrimitiveFixedMultiplierRotationIncludingCenter
