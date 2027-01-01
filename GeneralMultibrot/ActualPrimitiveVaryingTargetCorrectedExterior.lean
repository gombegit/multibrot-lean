/- Correct the raw QC hybrid limit without assuming fixed model
filled interiors. Exact exterior equality and the corrected core
image identify BOTH exterior limits. In particular joint convergence
of inverse charts on the true model exterior survives the correction.
No convergence assertion is made inside changing filled sets. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedTargetRawHybridEquality

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
set_option autoImplicit false

theorem corrected_exterior_image_and_inverse
    {Kphys Kmodel:Set ℂ}{H Jraw:ℂ≃ₜℂ}
    (hHMap:H '' Kphys=Kmodel)(hOutside:EqOn H Jraw Kphysᶜ):
    Jraw '' Kphys=Kmodel ∧ EqOn H.symm Jraw.symm Kmodelᶜ:=by
  have hIm:Jraw ''Kphysᶜ=H ''Kphysᶜ:=
    image_congr (fun z hz=>(hOutside hz).symm)
  have hCompl:(Jraw ''Kphys)ᶜ=Kmodelᶜ:=by
    rw[←Jraw.image_compl,hIm,H.image_compl,hHMap]
  have hRawMap:Jraw '' Kphys=Kmodel:=compl_injective hCompl
  refine ⟨hRawMap,?_⟩
  intro w hw
  have hw':Jraw.symm w∉Kphys:=by
    intro hz
    exact hw (hRawMap ▸ ⟨Jraw.symm w,hz,Jraw.apply_symm_apply w⟩)
  apply H.injective
  rw[H.apply_symm_apply,hOutside hw',Jraw.apply_symm_apply]

theorem actual_varying_target_corrected_exterior_joint
    {ι:Type*}{l:Filter ι}{Kphys Kmodel:Set ℂ}
    {J:ι→ℂ≃ₜℂ}{Jraw H:ℂ≃ₜℂ}
    (hHMap:H '' Kphys=Kmodel)(hOutside:EqOn H Jraw Kphysᶜ)
    (hJ:∀w:ℂ,Tendsto (fun q:ι × ℂ=>J q.1 q.2)
        (l×ˢ𝓝 w) (𝓝 (Jraw w)))
    (hInv:∀w:ℂ,Tendsto (fun q:ι × ℂ=>(J q.1).symm q.2)
        (l×ˢ𝓝 w) (𝓝 (Jraw.symm w))):
    Jraw '' Kphys=Kmodel ∧
      (∀w∉Kphys,Tendsto (fun q:ι × ℂ=>J q.1 q.2)
        (l×ˢ𝓝 w) (𝓝 (H w))) ∧
      (∀w∉Kmodel,Tendsto (fun q:ι × ℂ=>(J q.1).symm q.2)
        (l×ˢ𝓝 w) (𝓝 (H.symm w))):=by
  obtain ⟨hMap,hOutInv⟩:=corrected_exterior_image_and_inverse hHMap hOutside
  refine ⟨hMap,?_,?_⟩
  · intro w hw
    rw[hOutside hw]
    exact hJ w
  · intro w hw
    rw[hOutInv hw]
    exact hInv w

end GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
