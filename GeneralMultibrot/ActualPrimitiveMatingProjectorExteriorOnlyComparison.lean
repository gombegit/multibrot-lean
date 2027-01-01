/- Cancellation of the true shared external coordinates between a
variable-target physical projector and an actual mating of the
fixed-target projector. The comparison on the ENTIRE high
exterior is literally the global marked chart composition.
Unlike the earlier comparison, Lj is only an injective exterior
map; it is NOT assumed to extend globally through different model fills.
No artificial extension or twist choice. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
public import GeneralMultibrot.ActualPrimitiveSameModelExteriorPullbackAffine
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveMatingProjectorExteriorOnlyComparison
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_mating_projector_exterior_only_comparison
    {d:ℕ}(hd:2≤d){y y':ℂ}{H Hq R J Φ Ly:ℂ≃ₜℂ}{Lj:ℂ→ℂ}
    {Cinv Iinv:ℂ→ℂ}{s:ℝ}
    (hHeight:∀z,s<greenPotential d y' z→s<greenPotential d y (Cinv z))
    (hIInv:∀z,s<greenPotential d y' z→Iinv (R z)=Hq (Cinv z))
    (hIhol:DifferentiableOn ℂ Iinv (R '' {z|s<greenPotential d y' z}))
    (hLy:∀z,Ly (Hq z)=Φ (H z))
    (hLj:∀z,s<greenPotential d y' z→Lj (J z)=Φ (H (Cinv z)))
    (hLyhol:DifferentiableOn ℂ Ly (Hq '' {z|s<greenPotential d y z}))
    (hLjhol:DifferentiableOn ℂ Lj (J '' {z|s<greenPotential d y' z}))
    (hLjInj:InjOn Lj (J '' {z|s<greenPotential d y' z})):
    DifferentiableOn ℂ (R.symm.trans J) (R '' {z|s<greenPotential d y' z}):=by
  let W:={z:ℂ|s<greenPotential d y' z}
  let V:={z:ℂ|s<greenPotential d y z}
  have hW:IsOpen W:=isOpen_lt continuous_const
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
  let LInv:=invFunOn Lj (J '' W)
  have hJi:DifferentiableOn ℂ LInv (Lj '' (J ''W)):=by
    have hO:IsOpen (J ''W):=J.isOpenMap _ hW
    exact DifferentiableOn.invFunOn hLjhol hO hLjInj
  have hMap₁:MapsTo Iinv (R ''W) (Hq ''V):=by
    rintro _ ⟨z,hz,rfl⟩
    rw[hIInv z hz]
    exact mem_image_of_mem Hq (hHeight z hz)
  have hMap₂:MapsTo (Ly∘Iinv) (R ''W) (Lj '' (J ''W)):=by
    rintro _ ⟨z,hz,rfl⟩
    change Ly (Iinv (R z))∈_
    rw[hIInv z hz,hLy,←hLj z hz]
    exact mem_image_of_mem Lj (mem_image_of_mem J hz)
  have hHol:DifferentiableOn ℂ (LInv ∘ (⇑Ly) ∘ Iinv) (R ''W):=
    hJi.comp (hLyhol.comp hIhol hMap₁) hMap₂
  apply hHol.congr
  rintro _ ⟨z,hz,rfl⟩
  change J (R.symm (R z))=LInv (Ly (Iinv (R z)))
  rw[R.symm_apply_apply,hIInv z hz,hLy,←hLj z hz]
  exact (hLjInj.leftInvOn_invFunOn (mem_image_of_mem J hz)).symm
end GeneralMultibrot.ActualPrimitiveMatingProjectorExteriorOnlyComparison
