/- The cross-child based inverse map uses the genuine proper
filled return into the successor child and the genuine inclusion
into the preceding child's own filled chart. Its physical identity
holds on the WHOLE universal disk, not merely on an access germ. -/
module
public import GeneralMultibrot.ActualPhysicalNestedAccessLink
public import GeneralMultibrot.ActualFilledInverseComposition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_cross_child_inverse_map {Y Y₀ Y₁ K K₀ K₁ U X₀ X₁:Set ℂ}
    (A:FilledEnd Y K)(B₀:FilledEnd Y₀ K₀)(B₁:FilledEnd Y₁ K₁)
    {F:ℂ→ℂ}{e:ℕ}(R:MarkedReturn A B₁ F e)(J:NestedInclusion A B₀)
    {a a₀ a₁:ℂ}(D:DiskCoordinates A.D a)(D₀:DiskCoordinates B₀.D a₀)
    (D₁:DiskCoordinates B₁.D a₁)
    {p₀ p₁:ℂ→ℂ}(hp₀:Univ X₀ p₀)(hp₁:Univ X₁ p₁)
    (hU:IsOpen U)(hUD:U⊆ball (0:ℂ) 1)
    (hX₁:X₁⊆ball (0:ℂ) 1)
    {b:ℂ}(hb:b∈U)
    (hG0:D₁.ψ (R.G (D.φ b))=p₁ 0)(hf0:D₀.ψ (J.G (D.φ b))=p₀ 0)
    (hCov:UnboundedCuspTheory.Cov (D₁.ψ ∘ R.G ∘ D.φ) U X₁)
    (hMap:MapsTo (D₀.ψ ∘ J.G ∘ D.φ) U X₀):
    ∃L G:ℂ→ℂ,DifferentiableOn ℂ L (ball 0 1)∧MapsTo L (ball 0 1) U∧L 0=b∧
      DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧G 0=0∧
      (∀z∈ball (0:ℂ) 1,D₁.ψ (R.G (D.φ (L z)))=p₁ z)∧
      (∀z∈ball (0:ℂ) 1,D₀.ψ (J.G (D.φ (L z)))=p₀ (G z))∧
      ∀z∈ball (0:ℂ) 1,F (B₀.Q (D₀.φ (p₀ (G z))))=B₁.Q (D₁.φ (p₁ z)):=by
  let g:=D₁.ψ ∘ R.G ∘ D.φ
  let f:=D₀.ψ ∘ J.G ∘ D.φ
  obtain ⟨L,Ld,Lm,Lg,L0⟩:=hCov.lift isOpen_ball (convex_ball (0:ℂ) 1)
    hp₁.diff hp₁.maps h00 hb hG0
  have hDφ:MapsTo D.φ U A.D:=D.φb.mapsTo.mono_left hUD
  have hfD:DifferentiableOn ℂ f U:=D₀.ψd.comp (J.diff.comp (D.φd.mono hUD) hDφ)
    (J.maps.comp hDφ)
  have hfL:DifferentiableOn ℂ (f ∘ L) (ball 0 1):=hfD.comp Ld Lm
  obtain ⟨G,Gd,Gm,Ge,G0⟩:=hp₀.lift (f ∘ L) hfL (hMap.comp Lm) 0 h00 0 h00
    (by change p₀ 0=f (L 0);rw[L0];exact hf0.symm)
  refine ⟨L,G,Ld,Lm,L0,Gd,Gm,G0,Lg,fun z hz=>(Ge z hz).symm,?_⟩
  intro z hz
  have hAz:=hDφ (Lm hz)
  have hLeft:=Ge z hz
  have hRight:=Lg z hz
  change p₀ (G z)=D₀.ψ (J.G (D.φ (L z))) at hLeft
  change D₁.ψ (R.G (D.φ (L z)))=p₁ z at hRight
  rw[hLeft,←hRight,D₀.left _ (J.maps hAz),D₁.left _ (R.maps hAz),J.rel _ hAz,R.rel _ hAz]

end GeneralMultibrot.ActualNormalizedFilledEnd
