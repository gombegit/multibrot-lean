/-  Side.last at parent level s: first the actual parent radial,
then the actual bounded step to the selected physical child,
then the actual child's one-prefix radial completion. Its
proper class is Ref_s · literal β_sκ · fixed terminal_sκ. -/
module
public import GeneralMultibrot.ActualB13NativeMetricLastReference
public import GeneralMultibrot.ActualB13AllAccessFinalAuxiliaryTerminal
public import GeneralMultibrot.ActualB13MetricLastAttachBranchedReference
@[expose] public section
noncomputable section
open Set Metric Topology Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3000000

theorem actual_final_metric_child_reference_with_radial
    {O P:Set ℂ}(hOP:O⊆Pᶜ){Φ Ψ G:ℂ→ℂ}
    (hΦc:ContinuousOn Φ 𝔻)(hΦm:MapsTo Φ 𝔻 O)
    (hΨc:ContinuousOn Ψ 𝔻)(hΨm:MapsTo Ψ 𝔻 O)
    (hGc:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hPhys:∀z∈𝔻,Ψ (G z)=Φ z)
    {p a₀ a b w:ℂ}{ω rad g q₀ q₁ rβ β H η h:ℝ→ℂ}
    (W:FullPath O p (Φ a₀) ω)(Rad:FullPath 𝔻 a₀ a rad)
    (T:FullPath 𝔻 a b g)(Q₀:FullPath 𝔻 a 0 q₀)(Q₁:FullPath 𝔻 (G b) 0 q₁)
    (Rβ:FullPath 𝔻 (G 0) 0 rβ)(hβ:EqOn (Ψ∘rβ) β I₁)
    (hRef:Lnd O (join ω (join (Φ∘rad) (Φ∘q₀))) H)
    (hTail:LandedPath Pᶜ (Ψ 0) w h)
    (hEnd:LandedPath Pᶜ (Φ b) w η)
    (hLast:Lnd Pᶜ η (join (Ψ∘q₁) h)):
    Lnd Pᶜ (join ω (join (Φ∘rad) (join (Φ∘g) η))) (join (join H β) h):=by
  have hRad:=Rad.compOn hΦc hΦm
  have hQ₀:=Q₀.compOn hΦc hΦm
  have hG:=T.compOn hΦc hΦm
  have hW:=W.cat hRad
  have hRef':Lnd O (join (join ω (Φ∘rad)) (Φ∘q₀)) H:=
    (actual_landed_concat_assoc W hRad hQ₀.asLanded).trans hRef
  have hMain:=actual_native_metric_last_reference hOP hΦc hΦm hΨc hΨm hGc hGm hPhys
    hW T Q₀ Q₁ Rβ hβ hRef' hTail hEnd hLast
  have hw:=W.mono hOP
  have hrad:=hRad.mono hOP
  have hg:=hG.mono hOP
  have hh:=(hg.refl_class.cat (Lnd.refl hEnd.1 hEnd.2.1)
    (hg.2.2.2.trans hEnd.2.2.1.symm)).left_path
  have hGη:LandedPath Pᶜ (Φ a) w (join (Φ∘g) η):=
    ⟨hh.1,hh.2.1,(join_zero _ _).trans hg.2.2.1,(join_one _ _).trans hEnd.2.2.2⟩
  exact (actual_landed_concat_assoc hw hrad hGη).symm.trans hMain

end GeneralMultibrot.ActualNormalizedFilledEnd
