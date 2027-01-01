/- Any genuine lifted point of a compact target middle region,
avoiding every full child image collar, lies in the actual physical
thick source core. In particular this interface does not presume
that an arbitrary geodesic has a designated lift branch. -/
module
public import GeneralMultibrot.ActualUniformRoundReturnCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_power_disk_core_preimage {d:ℕ}(hd:0<d)
    {U V Q:Set ℂ}{F:ℂ→ ℂ}{b:ℂ}(C₁:DiskCoordinates U b)(C₂:DiskCoordinates V (F b))
    {ω:ℂ}(hω:‖ω‖=1)(hPow:∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d)
    {t σ:ℝ}(ht:0<t)(hσ:σ<t^d)(hSmall:∀y∈Q,‖C₂.ψ y‖≤σ)
    {ι:Type}{C D:ι→ Set ℂ}{next:ι→ ι}
    (hMap:∀i,MapsTo F (C i) (D (next i)))(hOff:∀i,Disjoint Q (D i)):
    U∩F⁻¹'Q⊆(C₁.φ '' ball (0:ℂ) t)\⋃i,C i:=by
  intro z hz
  have H:=hPow (C₁.ψ z) (C₁.ψb.mapsTo hz.1)
  rw [C₁.left z hz.1] at H
  have hN:‖C₁.ψ z‖^d≤σ:=by
    have h:=hSmall (F z) hz.2
    rwa [H,norm_mul,hω,one_mul,norm_pow] at h
  have hNt:‖C₁.ψ z‖<t:=by
    by_contra! h
    exact (not_le.2 hσ) ((pow_le_pow_left₀ ht.le h d).trans hN)
  refine ⟨⟨C₁.ψ z,mem_ball_zero_iff.2 hNt,C₁.left z hz.1⟩,?_⟩
  intro H
  obtain ⟨i,hi⟩:=mem_iUnion.1 H
  exact disjoint_left.1 (hOff (next i)) hz.2 (hMap i hi)

end GeneralMultibrot.ActualCircleEnergySeparation
