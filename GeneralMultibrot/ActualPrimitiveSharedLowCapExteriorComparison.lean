/- Compare two independent physical first-exit interpolations of
the same input return. A shared lower cutoff/inverse branch makes
them equal on one literal low cap, so their entire high exterior
images match. This establishes holomorphy of the comparison on the
whole high exterior without any approximate cutoff-at-infinity
extension. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
public import GeneralMultibrot.RigidityGlobalTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualPrimitiveSharedLowCapExteriorComparison
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_shared_low_cap_exterior_comparison
    {H₁ H₂ Φ₁ Φ₂ L₁ L₂:ℂ≃ₜℂ}
    {K:Set ℂ}(hK:IsClosed K)
    (h₁:∀z,L₁ (H₁ z)=Φ₁ z)
    (h₂:∀z,L₂ (H₂ z)=Φ₂ z)
    (hLow:EqOn Φ₁ Φ₂ K)
    (hHol₁:DifferentiableOn ℂ L₁ (H₁ '' Kᶜ))
    (hHol₂:DifferentiableOn ℂ L₂ (H₂ '' Kᶜ)):
    let J:=L₁.trans L₂.symm
    DifferentiableOn ℂ J (H₁ '' Kᶜ)∧
      MapsTo J (H₁ '' Kᶜ) (H₂ '' Kᶜ)∧
      (∀z∈K,J (H₁ z)=H₂ z)∧
      ∀z,Φ₁ z=Φ₂ z→J (H₁ z)=H₂ z:=by
  dsimp only
  have hCap:Φ₁ '' K=Φ₂ '' K:=by
    apply Set.image_congr
    exact hLow
  have hExt:Φ₁ '' Kᶜ=Φ₂ '' Kᶜ:=by
    rw[Φ₁.image_compl,Φ₂.image_compl,hCap]
  have hImage₁:L₁ '' (H₁ '' Kᶜ)=Φ₁ '' Kᶜ:=by
    rw[image_image]
    apply Set.image_congr
    intro z hz;exact h₁ z
  have hImage₂:L₂ '' (H₂ '' Kᶜ)=Φ₂ '' Kᶜ:=by
    rw[image_image]
    apply Set.image_congr
    intro z hz;exact h₂ z
  have hO₂:IsOpen (H₂ '' Kᶜ):=H₂.isOpenMap _ hK.isOpen_compl
  have hInv:DifferentiableOn ℂ L₂.symm (L₂ '' (H₂ '' Kᶜ)):=by
    have hD:=DifferentiableOn.invFunOn hHol₂ hO₂ L₂.injective.injOn
    exact hD.congr (by
      rintro _ ⟨z,hz,rfl⟩
      rw[L₂.symm_apply_apply,L₂.injective.injOn.leftInvOn_invFunOn hz])
  have hMap:MapsTo L₁ (H₁ '' Kᶜ) (L₂ '' (H₂ '' Kᶜ)):=by
    intro z hz
    rw[hImage₂,←hExt,←hImage₁]
    exact mem_image_of_mem L₁ hz
  have hD:DifferentiableOn ℂ (L₁.trans L₂.symm) (H₁ '' Kᶜ):=
    hInv.comp hHol₁ hMap
  have hMapJ:MapsTo (L₁.trans L₂.symm) (H₁ '' Kᶜ) (H₂ '' Kᶜ):=by
    intro z hz
    obtain ⟨v,hv,he⟩:=hMap hz
    change L₂.symm (L₁ z)∈_
    rw[←he,L₂.symm_apply_apply]
    exact hv
  have hEqual:∀z,Φ₁ z=Φ₂ z→(L₁.trans L₂.symm) (H₁ z)=H₂ z:=by
    intro z hz
    change L₂.symm (L₁ (H₁ z))=H₂ z
    rw[h₁,hz,←h₂,L₂.symm_apply_apply]
  exact ⟨hD,hMapJ,fun z hz=>hEqual z (hLow hz),hEqual⟩

end GeneralMultibrot.ActualPrimitiveSharedLowCapExteriorComparison
