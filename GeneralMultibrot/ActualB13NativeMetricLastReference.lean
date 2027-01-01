/- Source-only. The true final σ class is exactly the recursively
retained H+β followed by the fixed actual child mark connector,
when the native G and shifted seam are the SAME as the metric g.
No equality with a separately chosen forward E is claimed here. -/
module
public import GeneralMultibrot.ActualB13NativeMetricLastTail
public import GeneralMultibrot.ActualB13NativeOmegaRankStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4000000

theorem actual_native_metric_last_reference
    {O P:Set ℂ}(hOP:O⊆Pᶜ)
    {Φ Ψ G:ℂ→ℂ}
    (hΦc:ContinuousOn Φ 𝔻)(hΦm:MapsTo Φ 𝔻 O)
    (hΨc:ContinuousOn Ψ 𝔻)(hΨm:MapsTo Ψ 𝔻 O)
    (hGc:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hPhys:∀z∈𝔻,Ψ (G z)=Φ z)
    {p a b w:ℂ}{ω g q₀ q₁ rβ β H η h:ℝ→ℂ}
    (W:FullPath O p (Φ a) ω)
    (T:FullPath 𝔻 a b g)
    (Q₀:FullPath 𝔻 a 0 q₀)(Q₁:FullPath 𝔻 (G b) 0 q₁)
    (Rβ:FullPath 𝔻 (G 0) 0 rβ)(hβ:EqOn (Ψ∘rβ) β I₁)
    (hH:Lnd O (join ω (Φ∘q₀)) H)
    (hTail:LandedPath Pᶜ (Ψ 0) w h)
    (hEnd:LandedPath Pᶜ (Φ b) w η)
    (hLast:Lnd Pᶜ η (join (Ψ∘q₁) h)):
    Lnd Pᶜ (join ω (join (Φ∘g) η)) (join (join H β) h):=by
  let ω':=join ω (Φ∘g)
  have hT:=T.compOn hΦc hΦm
  have hΩ':FullPath O p (Φ b) ω':=W.cat hT
  have hNative:=actual_native_omega_rank_step hΦc hΦm hΨc hΨm hGc hGm hPhys
    W T Q₀ Q₁ Rβ hβ hH hΩ'.refl_class
  have hQ:=Q₁.compOn hΨc hΨm
  have hb:b∈𝔻:=T.2.2.2 ▸ T.2.1 oI
  have hQ':FullPath Pᶜ (Φ b) (Ψ 0) (Ψ∘q₁):=by
    rw[←hPhys _ hb]
    exact hQ.mono hOP
  have hW:=W.mono hOP
  have hT':=hT.mono hOP
  have hΩP:=hΩ'.mono hOP
  have hA:=actual_landed_concat_assoc hW hT' hEnd
  have hB:=hΩP.refl_class.cat hLast (hΩP.2.2.2.trans hEnd.2.2.1.symm)
  have hC:=actual_landed_concat_assoc hΩP hQ' hTail
  have hN:=hNative.mono hOP
  have hD:=hN.cat (Lnd.refl hTail.1 hTail.2.1)
    ((join_one _ _).trans (hQ'.2.2.2.trans hTail.2.2.1.symm))
  exact hA.symm.trans (hB.trans (hC.symm.trans hD))

end GeneralMultibrot.ActualNormalizedFilledEnd
