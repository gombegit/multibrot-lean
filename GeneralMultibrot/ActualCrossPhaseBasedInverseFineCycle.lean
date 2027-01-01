/- The fine physical cycle alone supplies both the required
grandchild successor and the actual critical-value exclusion.
No independently postulated analytic branch or critical cut. -/
module
public import GeneralMultibrot.ActualCrossPhaseBasedInverse
public import GeneralMultibrot.ActualCrossPhaseChildren
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPeriodicPhysicalEndTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_cross_phase_based_inverse_fine_cycle {d p r:ℕ}(hd:2≤d)(c:ℂ)
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(a:Fin p→ℂ)(ha:∀i,a i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!s:Fin p,((σ:Fin p→Fin p)^[s.val]) i=j)
    {V:Set ℂ}(hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V)
    (hBV:∀i,B i⊆V)(hBack:(criticalIter d c)⁻¹'V⊆V)
    (τ:Fin (p*r)≃Fin (p*r))(T:Fin (p*r)→Set ℂ)
    (hT:∀i:Fin p,∀j:Fin r,T (childPhase i j)⊆B i)
    (hTc:∀k,IsCompact (T k))(hTn:∀k,(T k).Nonempty)
    (hTF:∀k,MapsTo (criticalIter d c) (T k) (T (τ k)))
    {k₀:Fin (p*r)}(hcT:c∈T k₀)
    (t:ℕ)(i:Fin p):
    let i':= ((σ:Fin p→Fin p)^[t]) i
    let F:=((criticalIter d c)^[t])
    let Y:=V\⋃j,B j
    ∀(B₀:FilledEnd Y (B i))(B₁:FilledEnd Y (B i'))
      {b₀ b₁:ℂ}(D₀:DiskCoordinates B₀.D b₀)(D₁:DiskCoordinates B₁.D b₁)
      (haF:F (a i)=a i'),
      let X₀:=ball (0:ℂ) 1\⋃j,D₀.ψ '' (B₀.H '' T (childPhase i j))
      let X₁:=ball (0:ℂ) 1\⋃j,D₁.ψ '' (B₁.H '' T (childPhase i' j))
      ∀{p₀ p₁:ℂ→ℂ}(hp₀:Univ X₀ p₀)(hp₁:Univ X₁ p₁)
      (hp₀a:p₀ 0=D₀.ψ (B₀.H (a i)))(hp₁a:p₁ 0=D₁.ψ (B₁.H (a i'))),
      ∃G:ℂ→ℂ,DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧G 0=0∧
        ∀z∈ball (0:ℂ) 1,F (B₀.Q (D₀.φ (p₀ (G z))))=B₁.Q (D₁.φ (p₁ z)):=by
  intro i' F Y B₀ B₁ b₀ b₁ D₀ D₁ haF X₀ X₁ p₀ p₁ hp₀ hp₁ hp₀a hp₁a
  obtain ⟨next,_,hNext⟩:=actual_cross_phase_child_successors σ τ B T hBd hT hTn hF hTF t i
  have hCV:=actual_periodic_union_contains_critical_values hd c τ T hTF hcT
  have hReg:∀w,F w∈V\⋃k,T k→deriv F w≠0:=by
    intro w hw
    exact iterate_deriv_ne_zero hd c t (fun he=>hw.2 (hCV t he))
  exact actual_cross_phase_based_inverse hd c σ B a ha hBc hBconn hBf hBn hBd hF hc hCycle
    hV hVb hVc hBV hBack t i B₀ B₁ D₀ D₁ T hT hTc next hNext hReg haF hp₀ hp₁ hp₀a hp₁a

end GeneralMultibrot.ActualNormalizedFilledEnd
