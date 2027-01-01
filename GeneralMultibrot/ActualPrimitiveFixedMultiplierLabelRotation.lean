/- For unicritical degree d, a nonzero fixed-point multiplier
determines the parameter up to the genuine (d−1)-root rotation.
The rotation is a global conformal marked conjugacy; it upgrades a
true straightening with the same multiplier to the exact chosen label. -/
module
public import GeneralMultibrot.ActualAKLSModelRotation
public import GeneralMultibrot.RigidityLocalQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveFixedMultiplierLabelRotation
set_option maxHeartbeats 1600000

theorem actual_fixed_multiplier_label_rotation {d:ℕ}(hd:2≤d){a b x z:ℂ}
    (hx:criticalIter d a x=x)(hz:criticalIter d b z=z)
    (hz0:z≠0)(hMul:(d:ℂ)*x^(d-1)=(d:ℂ)*z^(d-1)):
    ∃ω:ℂ,ω^(d-1)=1∧ω*b=a∧ω*z=x:=by
  have hd0:(d:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hPow:x^(d-1)=z^(d-1):=mul_left_cancel₀ hd0 hMul
  let ω:=x/z
  have hω:ω^(d-1)=1:=by rw[show ω=x/z from rfl,div_pow,hPow,div_self (pow_ne_zero _ hz0)]
  have hωz:ω*z=x:=div_mul_cancel₀ _ hz0
  have hStep:criticalIter d (ω*b) x=x:=by
    rw[←hωz]
    change (ω*z)^d+ω*b=ω*z
    rw[rotation_step (by omega:1≤d) hω b z]
    change ω*(criticalIter d b z)=ω*z
    rw[hz]
  have hAb:ω*b=a:=by
    have he:=hStep.trans hx.symm
    change x^d+ω*b=x^d+a at he
    exact add_left_cancel he
  exact ⟨ω,hω,hAb,hωz⟩

theorem actual_same_fixed_multiplier_align_hybrid {d:ℕ}(hd:2≤d)
    {a b x z:ℂ}(hx:criticalIter d a x=x)(hz:criticalIter d b z=z)
    (hz0:z≠0)(hMul:(d:ℂ)*x^(d-1)=(d:ℂ)*z^(d-1))
    {K N:Set ℂ}{F:ℂ→ℂ}{J:ℂ≃ₜℂ}{β:BeltramiCoeff}
    (hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''K=filledJuliaSet d b)
    (hConj:∀w∈N,J (F w)=criticalIter d b (J w))
    (hHybrid:∀ᵐ w:ℂ,w∈K→DifferentiableAt ℂ J w):
    ∃H:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic H γ∧H 0=0∧
      H ''K=filledJuliaSet d a∧
      (∀w∈N,H (F w)=criticalIter d a (H w))∧
      (∀ᵐ w:ℂ,w∈K→DifferentiableAt ℂ H w):=by
  obtain ⟨ω,hω,hωb,hωz⟩:=actual_fixed_multiplier_label_rotation hd hx hz hz0 hMul
  have hω0:ω≠0:=fun he=>by rw[he,zero_pow (by omega)] at hω;exact zero_ne_one hω
  let S:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ ω hω0
  let H:=J.trans S
  obtain ⟨γ₀,hγ₀⟩:=qc_affine hω0 0
  have hSq:IsQCAnalytic S γ₀:=by
    simpa [S] using hγ₀
  obtain ⟨γ,hγ⟩:=qc_comp hSq hJ
  have hHmap:H ''K=filledJuliaSet d a:=by
    change (S∘J) ''K=_
    rw[image_comp,hMap]
    change (fun z:ℂ=>ω*z) ''filledJuliaSet d b=filledJuliaSet d a
    rw[←hωb]
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩;exact (actual_filled_rotation_iff hd hω b w).2 hw
    · intro w hw
      have hdiv:ω*(w/ω)=w:=by rw[mul_comm,div_mul_cancel₀ _ hω0]
      exact ⟨w/ω,(actual_filled_rotation_iff hd hω b _).1 (hdiv.symm ▸ hw),hdiv⟩
  refine ⟨H,γ,hγ,by change ω*(J 0)=0;rw[hJ0,mul_zero],hHmap,?_,?_⟩
  · intro w hw
    change ω*(J (F w))=criticalIter d a (ω*(J w))
    rw[hConj w hw,←hωb]
    exact (rotation_step (by omega:1≤d) hω b (J w)).symm
  · filter_upwards[hHybrid] with w hw hK
    change DifferentiableAt ℂ (fun t=>ω*J t) w
    exact (hw hK).const_mul ω

end GeneralMultibrot.ActualPrimitiveFixedMultiplierLabelRotation
