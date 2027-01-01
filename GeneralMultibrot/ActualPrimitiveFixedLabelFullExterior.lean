/- At a canonical fixed-label mated base, the external identification
is literally identity. The physical interpolation is an actual global
QC homeomorphism, and its derivative transfer agrees with the
first-exit principal coefficient on the entire high exterior, not
only on the matching annulus. This yields a global QC comparison
and truly full exterior holomorphy; no arbitrary extension of an
annular germ is used. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
public import GeneralMultibrot.ActualFilledCollarStraightening
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualFilledCollarStraightening
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveFixedLabelFullExterior
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_fixed_label_full_exterior {d:ℕ}(hd:2≤d)
    {a:ℂ}{R D Φ:ℂ≃ₜℂ}{β βΦ:BeltramiCoeff}
    {ℓ:ℝ}
    (hD:IsQCAnalytic D β)(hΦ:IsQCAnalytic Φ βΦ)
    (hSame:∀ᵐ z:ℂ,ℓ<matedGreen d a R z→βΦ.μ z=β.μ z)
    {g f:ℂ→ℂ}{W:Set ℂ}
    (hComp:∀z∈W,f (Φ z)=Φ (g z)):
    let L:=Φ∘D.symm
    ∃γ:BeltramiCoeff,IsQCAnalytic L γ ∧
      DifferentiableOn ℂ L (D '' {z:ℂ|ℓ<matedGreen d a R z}) ∧
      ∀x∈D '' W,f (L x)=L ((D∘g∘D.symm) x):=by
  dsimp only
  have hDhome:hD.1.1.homeomorph (⇑D)=D:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨δ,hDi⟩:=hD.inverse_isQCAnalytic
  rw[hDhome] at hDi
  obtain ⟨γ,hQC⟩:=qc_comp hΦ hDi
  have hO:IsOpen {z:ℂ|ℓ<matedGreen d a R z}:=
    isOpen_lt continuous_const (matedGreen_continuous hd a R)
  refine ⟨γ,hQC,actual_local_QC_quotient_holomorphic hΦ hD hO hSame,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  simpa only[Function.comp_apply,D.symm_apply_apply] using hComp z hz

end GeneralMultibrot.ActualPrimitiveFixedLabelFullExterior
