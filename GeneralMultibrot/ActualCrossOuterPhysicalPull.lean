/- Genuine outer accesses remain outside the relevant actual child
cap under the marked inverse. Projection of the entire filled
physical disk is locally regular even when it is not one-to-one. -/
module
public import GeneralMultibrot.ActualCrossPhaseBasedInverseFineCycle
public import GeneralMultibrot.ActualCrossAccessLiftIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_filled_projection_regular {Y K X:Set ℂ}(B:FilledEnd Y K)
    {b:ℂ}(D:DiskCoordinates B.D b){p:ℂ→ℂ}(hp:Univ X p)(hX:X⊆ball (0:ℂ) 1):
    DifferentiableOn ℂ (B.Q ∘ D.φ ∘ p) (ball 0 1)∧
      ∀u∈ball (0:ℂ) 1,deriv (B.Q ∘ D.φ ∘ p) u≠0:=by
  have hpM:=hp.maps.mono_right hX
  have hD:MapsTo (D.φ ∘ p) (ball 0 1) B.D:=D.φb.mapsTo.comp hpM
  refine ⟨B.Qdiff.comp (D.φd.comp hp.diff hpM) hD,?_⟩
  intro u hu
  have hφ:deriv D.φ (p u)≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn (hpM hu)
  have hQ:=B.Qregular _ (hD hu)
  have H:=((B.Qdiff.differentiableAt (B.Dopen.mem_nhds (hD hu))).hasDerivAt.comp u
    ((D.φd.differentiableAt (isOpen_ball.mem_nhds (hpM hu))).hasDerivAt.comp u
      ((hp.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt))).deriv
  change deriv (B.Q ∘ D.φ ∘ p) u≠0
  rw[H]
  exact mul_ne_zero hQ (mul_ne_zero hφ (hp.deriv_ne _ hu))

theorem actual_cross_outer_physical_pull {Y₀ Y₁ K₀ K₁ X₀ X₁:Set ℂ}
    (B₀:FilledEnd Y₀ K₀)(B₁:FilledEnd Y₁ K₁){b₀ b₁:ℂ}
    (D₀:DiskCoordinates B₀.D b₀)(D₁:DiskCoordinates B₁.D b₁)
    {p₀ p₁ G F:ℂ→ℂ}(hp₀:Univ X₀ p₀)(hp₁:Univ X₁ p₁)
    (hX₀:X₀⊆ball (0:ℂ) 1)(hX₁:X₁⊆ball (0:ℂ) 1)
    (hG:MapsTo G (ball 0 1) (ball 0 1))(hF:MapsTo F K₀ K₁)
    (hY:Y₁⊆K₁ᶜ)
    (hRel:∀u∈ball (0:ℂ) 1,F (B₀.Q (D₀.φ (p₀ (G u))))=B₁.Q (D₁.φ (p₁ u))):
    ∀u∈ball (0:ℂ) 1,p₁ u∈ball (0:ℂ) 1\D₁.ψ '' B₁.C→
      p₀ (G u)∈ball (0:ℂ) 1\D₀.ψ '' B₀.C:=by
  intro u hu hOut
  have hSrc:=hX₀ (hp₀.maps (hG hu))
  have hTgt:=hX₁ (hp₁.maps hu)
  have hTgtD:=D₁.φb.mapsTo hTgt
  refine ⟨hSrc,?_⟩
  intro H
  obtain ⟨v,hv,hve⟩:=H
  have hSrcD:=D₀.φb.mapsTo hSrc
  have hSrcC:D₀.φ (p₀ (G u))∈B₀.C:=by
    rw[←hve,D₀.left _ (B₀.CD hv)]
    exact hv
  have hK:B₀.Q (D₀.φ (p₀ (G u)))∈K₀:=B₀.Qcap.mapsTo hSrcC
  have hDest:F (B₀.Q (D₀.φ (p₀ (G u))))∈K₁:=hF hK
  have hNot:D₁.φ (p₁ u)∉B₁.C:=by
    intro h
    exact hOut.2 ⟨D₁.φ (p₁ u),h,D₁.right _ hTgt⟩
  have hYmem:B₁.Q (D₁.φ (p₁ u))∈Y₁:=B₁.exterior ⟨hTgtD,hNot⟩
  rw[hRel _ hu] at hDest
  exact hY hYmem hDest

end GeneralMultibrot.ActualNormalizedFilledEnd
