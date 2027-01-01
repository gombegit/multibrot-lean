/-  Exact final metric σ access relative to the branched
reference, with the literal radial and terminal joins retained.
The terminal descent compares in the actual one-prefix collar. -/
module
public import GeneralMultibrot.ActualB13BranchedMetricOmegaReference
public import GeneralMultibrot.ActualB13NativeMetricLastTail
public import GeneralMultibrot.ActualB13AuxiliaryReferenceAttachSameFixedTerminal
@[expose] public section
noncomputable section
open Set Metric Topology Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 2500000

theorem actual_metric_last_attach_branched_reference
    {O P:Set ℂ}(hOP:O⊆Pᶜ){Φ:ℂ→ℂ}
    (hΦc:ContinuousOn Φ 𝔻)(hΦm:MapsTo Φ 𝔻 O)
    {p a₀ a w:ℂ}{ω radial r η h Ref:ℝ→ℂ}
    (W:FullPath O p (Φ a₀) ω)
    (Rad:FullPath 𝔻 a₀ a radial)(R:FullPath 𝔻 a 0 r)
    (E:LandedPath Pᶜ (Φ a) w η)(H:LandedPath Pᶜ (Φ 0) w h)
    (hRef:Lnd O (join ω (join (Φ∘radial) (Φ∘r))) Ref)
    (hLast:Lnd Pᶜ η (join (Φ∘r) h)):
    Lnd Pᶜ (join ω (join (Φ∘radial) η)) (join Ref h):=by
  have hω:=W.mono hOP
  have hRad:= (Rad.compOn hΦc hΦm).mono hOP
  have hR:= (R.compOn hΦc hΦm).mono hOP
  have h1:=hRad.refl_class.cat hLast (hRad.2.2.2.trans E.2.2.1.symm)
  have h2:=hω.refl_class.cat h1 (hω.2.2.2.trans ((join_zero _ _).trans hRad.2.2.1).symm)
  have h3:=actual_landed_concat_assoc hRad hR H
  have h4:=hω.refl_class.cat h3.symm (hω.2.2.2.trans
    ((join_zero _ _).trans hRad.2.2.1).symm)
  have h5:=actual_landed_concat_assoc hω (hRad.cat hR) H
  have h6:=(hRef.mono hOP).cat (Lnd.refl H.1 H.2.1)
    ((join_one _ _).trans ((join_one _ _).trans (hR.2.2.2.trans H.2.2.1.symm)))
  exact h2.trans (h4.trans (h5.symm.trans h6))

end GeneralMultibrot.ActualNormalizedFilledEnd
