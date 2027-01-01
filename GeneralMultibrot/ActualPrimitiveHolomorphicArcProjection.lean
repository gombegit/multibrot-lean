/- Actual holomorphic physical covering sends a genuine marked
canonical Arc to a genuine marked canonical Arc of no smaller
whole width. Its two actual target end labels need not differ.
The proof is distinct from the real QR rectangle comparison. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectedStripArc
public import GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds
public import GeneralMultibrot.ActualLowEndLiftDeck
public import GeneralMultibrot.CanonicalQuadIntegralD
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProjectedStripArc GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds
open GeneralMultibrot.ActualLowEndLiftDeck
namespace GeneralMultibrot.ActualPrimitiveHolomorphicArcProjection
set_option maxHeartbeats 3500000
variable {ι κ:Type}{Y Z:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
variable {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
variable (H:Sys Y N P h)(K:Sys Z M Q k)(a:Arc P h)(A:MarkedPath (Y:=Y) a)(R:Rec a)
variable (F:ℂ→ℂ)(Fm:MapsTo F Y Z)(hCov:IsCoveringMap Fm.restrict)(hD:DifferentiableOn ℂ F Y)
variable (e f:κ){θ₀ θ₁ ξ₀ ξ₁:ℂ→ℂ}
variable (He:UniversalEnd Y (N a.e) θ₀ (P a.e) (h a.e))
variable (Hf:UniversalEnd Y (N a.f) θ₁ (P a.f) (h a.f))
variable (Ke:UniversalEnd Z (M e) ξ₀ (Q e) (k e))
variable (Kf:UniversalEnd Z (M f) ξ₁ (Q f) (k f))
variable (hE:∀O∈M e,∃δ>0,∀z∈S (h a.e),z.im<δ→F (P a.e z)∈O)
variable (hF:∀O∈M f,∃δ>0,∀z∈S (h a.f),z.im<δ→F (P a.f z)∈O)
variable (hNon:¬PTriv A.path)(hComp:∀C:Set Z,IsCompact C→∀i,(Subtype.val ''C)ᶜ∈M i)
include H K R hCov hD He Hf Ke Kf hE hF hNon hComp in
theorem actual_holomorphic_arc_projection:
    ∃b:Arc Q k,∃B:MarkedPath (Y:=Z) b,b.e=e∧b.f=f∧
      B.path=Fm.restrict∘A.path∧a.wid≤b.wid:=by
  obtain ⟨_,T,Td,Tm,Tp,_,Tlow⟩:=actual_low_end_lift_with_deck He Ke hD Fm hE
  obtain ⟨_,U,Ud,Um,Up,_,Ulow⟩:=actual_low_end_lift_with_deck Hf Kf hD Fm hF
  obtain ⟨b,B,he,hf,hB,hSquare,hL⟩:=actual_project_strip_arc H K a A F Fm hCov e f T U
    Tm Um Td.continuousOn Ud.continuousOn Tp Up Tlow Ulow hNon hComp
  obtain ⟨R'⟩:=exists_rec K GeneralMultibrot.CanonicalQuadIntegral.quadMap b
  refine ⟨b,B,he,hf,hB,?_⟩
  exact actual_projected_holomorphic_arc_width H K a b R R' T U
    (he.symm ▸ Tm) (hf.symm ▸ Um) hSquare Tlow Ulow Td
end GeneralMultibrot.ActualPrimitiveHolomorphicArcProjection
#print axioms GeneralMultibrot.ActualPrimitiveHolomorphicArcProjection.actual_holomorphic_arc_projection
