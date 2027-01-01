/- Actual smooth real QR covering sends a genuine marked canonical
Arc to a genuine target marked canonical Arc with width distortion
≤κ. The physical F is the same corrected finite iterate, not a
global holomorphic or invariant-field replacement. Actual universal
cover equivalence supplies injectivity and both low heights, and the
real rectangle area-length proof uses just one factor κ. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectedStripArc
public import GeneralMultibrot.ActualPrimitiveProjectedQRArcWidth
public import GeneralMultibrot.ActualPrimitiveSmoothCoverQR
public import GeneralMultibrot.CanonicalQuadIntegralD
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProjectedStripArc GeneralMultibrot.ActualPrimitiveProjectedQRArcWidth
open GeneralMultibrot.ActualPrimitiveSmoothCoverQR GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveRealArcProjection
set_option maxHeartbeats 3500000
variable {ι η:Type}{Y Z:Set ℂ}{N:ι→Filter ℂ}{M:η→Filter ℂ}
variable {P:ι→ℂ→ℂ}{Q:η→ℂ→ℂ}{h:ι→ℝ}{k:η→ℝ}
variable (H:Sys Y N P h)(K:Sys Z M Q k)(a:Arc P h)(A:MarkedPath (Y:=Y) a)(R:Rec a)
variable (F:ℂ→ℂ)(Fm:MapsTo F Y Z)(hCov:IsCoveringMap Fm.restrict)
variable (hY:IsOpen Y)(hZ:IsOpen Z)(hD:ContDiffOn ℝ 1 F Y)
variable {κ:ℝ}(hκ:0<κ)
variable (hQR:∀z∈Y,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt F (E:ℂ→L[ℝ]ℂ) z∧QR κ (E:ℂ→L[ℝ]ℂ))
variable (e f:η){θ₀ θ₁ ξ₀ ξ₁:ℂ→ℂ}
variable (He:UniversalEnd Y (N a.e) θ₀ (P a.e) (h a.e))
variable (Hf:UniversalEnd Y (N a.f) θ₁ (P a.f) (h a.f))
variable (Ke:UniversalEnd Z (M e) ξ₀ (Q e) (k e))
variable (Kf:UniversalEnd Z (M f) ξ₁ (Q f) (k f))
variable (hE:∀O∈M e,∃δ>0,∀z∈S (h a.e),z.im<δ→F (P a.e z)∈O)
variable (hF:∀O∈M f,∃δ>0,∀z∈S (h a.f),z.im<δ→F (P a.f z)∈O)
variable (hNon:¬PTriv A.path)(hComp:∀C:Set Z,IsCompact C→∀i,(Subtype.val ''C)ᶜ∈M i)
include H K R hCov hY hZ hD hκ hQR He Hf Ke Kf hE hF hNon hComp in
theorem actual_real_QR_arc_projection:
    ∃b:Arc Q k,∃B:MarkedPath (Y:=Z) b,b.e=e∧b.f=f∧
      B.path=Fm.restrict∘A.path∧a.wid≤κ*b.wid:=by
  obtain ⟨_,T,T',_,Td,_,TQR,_,Tm,_,Tp,_,hTT',_,_,Tlow,_⟩:=
    actual_physical_smooth_cover_strips_QR hκ He Ke hY hZ hD Fm hQR hCov hE
  obtain ⟨_,U,U',_,Ud,_,_,_,Um,_,Up,_,_,_,_,Ulow,_⟩:=
    actual_physical_smooth_cover_strips_QR hκ Hf Kf hY hZ hD Fm hQR hCov hF
  obtain ⟨b,B,he,hf,hB,hSquare,hL⟩:=actual_project_strip_arc H K a A F Fm hCov e f T U
    Tm Um Td.continuousOn Ud.continuousOn Tp Up Tlow Ulow hNon hComp
  obtain ⟨R'⟩:=exists_rec K GeneralMultibrot.CanonicalQuadIntegral.quadMap b
  have hTi:InjOn T (S (h a.e)):=by
    intro z hz w hw h
    simpa [hTT' z hz,hTT' w hw] using congrArg T' h
  have hAbs:∀z∈S (h a.e),AbsQR κ (fderiv ℝ T z):=fun z hz=>
    (TQR z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le)
  exact ⟨b,B,he,hf,hB,actual_projected_QR_arc_width H K a b R R' T U
    (he.symm ▸ Tm) (hf.symm ▸ Um) hSquare Tlow Ulow hκ.le Td hTi hAbs⟩
end GeneralMultibrot.ActualPrimitiveRealArcProjection
#print axioms GeneralMultibrot.ActualPrimitiveRealArcProjection.actual_real_QR_arc_projection
