/- A nontrivial actual proper source segment cannot become trivial
under a genuine covering of the thin target. Lift each arbitrary
compact-core avoiding homotopy from the target; the final lifted path
misses the original source compact, not just its projection. Thus only
actual canonical classes have to be counted, before truncating to the
finite selected wide support. -/
module
public import GeneralMultibrot.ActualPrimitiveProperLiftClasses
public import GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
public import Mathlib.Topology.LocalAtTarget
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveProjectedNontrivial
set_option maxHeartbeats 2500000

/-- No nontrivial proper class is annihilated by a true covering map.
The proof works for arbitrary compact source obstacles and does not
assume simply connected marked phases. -/
theorem covering_reflects_ptriv {X Y:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X][TopologicalSpace Y]
    {π:X→Y}(cov:IsCoveringMap π){β:J→X}(hβ:Continuous β)(hT:PTriv (π∘β)):PTriv β:=by
  intro K hK
  obtain ⟨δ,⟨F,hF,hF0,hF1⟩,hAvoid⟩:=hT (π '' K) (hK.image cov.continuous)
  obtain ⟨G,hG,hG0,hGE⟩:=proper_cover_homotopy_lift cov hβ hF hF0
  refine ⟨fun t=>G (1,t),⟨G,hG,hG0,fun _=>rfl⟩,?_⟩
  intro t ht
  exact hAvoid t ⟨G (1,t),ht,(hGE 1 t).trans (hF1 t)⟩

/-- A proper projection transports the genuine homotopy equivalence
of source classes into the actual target proper homotopy class. -/
theorem proper_map_phom {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
    {π:X→Y}(hp:IsProperMap π){α β:J→X}(hh:PHom α β):PHom (π∘α) (π∘β):=by
  obtain ⟨F,hF,hF0,hF1⟩:=hh
  exact ⟨π∘F,hp.comp hF,fun t=>congrArg π (hF0 t),fun t=>congrArg π (hF1 t)⟩

variable {d n:ℕ}{c:ℂ}

theorem actual_polynomial_projection_proper (hd:2≤d)(V:Set ℂ):
    IsProperMap (physicalProjection (d:=d) (c:=c) (n:=n) V):=
  (Marked.iterate_proper (c:=c) hd n).restrictPreimage V

/-- Genuine projected thin path remains nontrivial through the true
polynomial regular cover and the physical trim-homeomorphism. -/
theorem actual_projected_marked_nontrivial (hd:2≤d)(V:Set ℂ)(hV:V⊆(criticalValueSet d c n)ᶜ)
    {Y:Type}[TopologicalSpace Y](E:V≃ₜY)
    (β:J→physicalSource (d:=d) (c:=c) (n:=n) V)(hβ:Continuous β)(hNon:¬PTriv β):
    ¬PTriv (E ∘ physicalProjection (d:=d) (c:=c) (n:=n) V ∘ β):=by
  intro ht
  have hT:= (GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses.ptriv_homeomorph_iff E
    (physicalProjection (d:=d) (c:=c) (n:=n) V∘β)).1 ht
  exact hNon (covering_reflects_ptriv ((iterate_isCoveringMapOn hd c n).mono hV).isCoveringMap_restrictPreimage hβ hT)

end GeneralMultibrot.ActualPrimitiveProjectedNontrivial
