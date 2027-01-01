/- Exact native selected AL inverse-center identity after the measured
positive-return class rebase, with one and the SAME C1. Native star
section may be rebased, but neither selected metric lift nor inclusion
Jg nor physical original measured Γ is translated. Source only. -/
module
public import GeneralMultibrot.ActualDLH4MetricSheetReturnIdentity
public import GeneralMultibrot.ActualDLH4PositiveReturnClassBridge
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualUntrimmedRectangleLift
open GeneralMultibrot.ActualDLH4MetricSheetReturnIdentity
namespace GeneralMultibrot.ActualDLRealAttachment

/-- A chart used in measuring the AL gap is rebased by the exact
measured integer n from the positive-return proper class bridge.
The full native projected inverse agrees with the chosen physical
metric sheet B.L everywhere in that actual rectangle. -/
theorem actual_H4_rebased_metric_full_sheet
    {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    {A:Set ℂ}(hA:IsPreconnected A){Φ L:ℂ→ℂ}(Φc:ContinuousOn Φ A)(Φm:MapsTo Φ A (S (k b.e)))
    (Lc:ContinuousOn L A)(Lm:MapsTo L A X)
    (hRel:∀w∈A,F (L w)=Q b.e (Φ w))
    (n:ℤ){w₀ x₀:ℂ}(hw₀:w₀∈A)(hx₀:x₀∈S (h a.e))
    (hBase:L w₀=P a.e x₀)(hDeck:C.T x₀=Φ w₀+n):
    ∀w∈A,P a.e (C.R (Φ w+n))=L w:=by
  let T:ℂ→ℂ:=fun w=>P a.e (C.R (Φ w+n))
  have hΦm:MapsTo (fun w=>Φ w+n) A (S (k b.e)):=fun w hw=>CanonicalIdeal.add_mem (Φm hw) n
  have hTm:MapsTo T A X:=(HS.af a.e).maps.comp (C.Rm.comp hΦm)
  have hTc:ContinuousOn T A:=(HS.af a.e).diff.continuousOn.comp
    (C.Rd.continuousOn.comp (Φc.add continuousOn_const) hΦm) (C.Rm.comp hΦm)
  have hTrel(w:ℂ)(hw:w∈A):F (T w)=Q b.e (Φ w):=by
    change F (P a.e (C.R (Φ w+n)))=_
    rw [←C.phys _ (C.Rm (hΦm hw)),C.TR _ (hΦm hw),(HT.af b.e).per (Φm hw) n]
  have hTbase:T w₀=L w₀:=by
    change P a.e (C.R (Φ w₀+n))=_
    rw [←hDeck,C.RT _ hx₀,←hBase]
  exact actual_cover_lifts_eq_on_preconnected hA Fm Fc hTc Lc hTm Lm hTrel hRel hw₀ hTbase

/-- A true target star section, using the same native rebase n,
places its image under the marked positive return inverse into the
actual selected AL component. The center follows from the true
physical inverse component census, not finite end labels. -/
theorem actual_H4_rebased_selected_star_center
    {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {Δ W:Set ℂ}{L:ℂ→ℂ}(hΔ:IsPreconnected Δ)(Lc:ContinuousOn L Δ)
    (Lm:MapsTo L Δ (S (k b.e)))(hL:∀x∈Δ,Q b.e (L x)=x)
    (n:ℤ){ξ β z:ℂ}(hξ:ξ∈Δ)(hβ:β∈Δ)
    (hW:W=connectedComponentIn (X∩F⁻¹'Δ) z)
    (hLift:P a.e (C.R (L ξ+n))∈W)
    (hz:∀w∈W,F w=β→w=z):
    P a.e (C.R (L β+n))=z:=by
  let T:ℂ→ℂ:=fun w=>P a.e (C.R (L w+n))
  have hLm:MapsTo (fun w=>L w+n) Δ (S (k b.e)):=fun w hw=>CanonicalIdeal.add_mem (Lm hw) n
  have hTm:MapsTo T Δ X:=(HS.af a.e).maps.comp (C.Rm.comp hLm)
  have hTc:ContinuousOn T Δ:=(HS.af a.e).diff.continuousOn.comp
    (C.Rd.continuousOn.comp (Lc.add continuousOn_const) hLm) (C.Rm.comp hLm)
  have hRel(w:ℂ)(hw:w∈Δ):F (T w)=id w:=by
    change F (P a.e (C.R (L w+n)))=w
    rw [←C.phys _ (C.Rm (hLm hw)),C.TR _ (hLm hw),(HT.af b.e).per (Lm hw) n,hL w hw]
  have hI:id '' Δ=Δ:=image_id _
  have hh:W=connectedComponentIn (X∩F⁻¹'(id '' Δ)) z:=by rwa [hI]
  exact (actual_H4_same_star_center (Y:=Y) hΔ hTm hTc hRel hξ hβ hh hLift hz).2

end GeneralMultibrot.ActualDLRealAttachment
