/- True normalized marked-core centralizer with no assumed equality
of independently recovered physical return cores. The equality is
established by the connectedness principle using the first genuine
hybrid chart. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
public import GeneralMultibrot.ActualPrimitiveCorrectedCoreCentralizer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
open GeneralMultibrot.ActualPrimitiveCorrectedCoreCentralizer
namespace GeneralMultibrot.ActualPrimitiveMarkedCoreCentralizer
set_option maxHeartbeats 3000000

theorem actual_marked_core_centralizer {d p:ℕ}(hd:2≤d)(hp:0<p){c y:ℂ}
    (hc:c∈multibrotSet d)(hy:y∈multibrotSet d)
    (R₁ R₂:MarkedReturnData d p c){A:ℂ→ℂ}(hA:A c≠0)
    {K₁ K₂ N₁ N₂:Set ℂ}
    (hScaled₁:(fun z:ℂ=>A c*z) ''littleFill R₁.L=K₁)
    (hScaled₂:(fun z:ℂ=>A c*z) ''littleFill R₂.L=K₂)
    (hN₁:IsOpen N₁)(hN₂:IsOpen N₂)(hKN₁:K₁⊆N₁)(hKN₂:K₂⊆N₂)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (h10:H₁ 0=0)(h20:H₂ 0=0)
    (hMap₁:H₁ ''K₁=filledJuliaSet d y)(hMap₂:H₂ ''filledJuliaSet d y=K₂)
    (hConj₁:∀z∈N₁,H₁ (normalizedReturn d p A c z)=criticalIter d y (H₁ z))
    (hConj₂:∀z,H₂ z∈N₂→normalizedReturn d p A c (H₂ z)=H₂ (criticalIter d y z))
    (hAE₁:∀ᵐ z:ℂ,z∈K₁→DifferentiableAt ℂ H₁ z)
    (hAE₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z):
    K₁=K₂∧
    ∃C:ℂ≃ₜℂ,∃γ:BeltramiCoeff,∃η>0,
      IsQCAnalytic C γ∧C 0=0∧C ''filledJuliaSet d y=filledJuliaSet d y∧
      (∀z,H₁.symm (C z)=H₂ z)∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z)∧
      (∀z,greenPotential d y z<η→criticalIter d y (C z)=C (criticalIter d y z)):=by
  have hSame:=actual_normalized_marked_same_core hd hp hc hy R₁ R₂ hA hScaled₁ hScaled₂
    H₁ hMap₁ hN₁ hKN₁ hConj₁
  refine ⟨hSame,?_⟩
  have hKN₂':K₁⊆N₂:=hSame.symm ▸ hKN₂
  have hMap₂':H₂ ''filledJuliaSet d y=K₁:=hMap₂.trans hSame.symm
  exact actual_corrected_same_core_centralizer hd hy hN₁ hN₂ hKN₁ hKN₂'
    hH₁ hH₂ h10 h20 hMap₁ hMap₂' hConj₁ hConj₂ hAE₁ hAE₂
end GeneralMultibrot.ActualPrimitiveMarkedCoreCentralizer
