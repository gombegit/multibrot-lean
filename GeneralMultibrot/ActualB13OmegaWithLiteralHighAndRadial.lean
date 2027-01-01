/- The recursive Side omega has a literal high join and physical
chart radial connector before the metric tau. Retain both joins
by exact relative class associativity. Next reference uses the
same ordered rank β, not a new high ray chosen from its endpoint.
Source-only. -/
module
public import GeneralMultibrot.ActualB13NativeOmegaRankStep
public import GeneralMultibrot.ActualB13PhysicalOmegaStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
local notation "I₁" => Icc (0:ℝ) 1
set_option maxHeartbeats 3000000

theorem actual_native_omega_high_radial_rank_step
    {O:Set ℂ}{Φ Ψ G:ℂ→ℂ}
    (hΦc:ContinuousOn Φ 𝔻)(hΦm:MapsTo Φ 𝔻 O)
    (hΨc:ContinuousOn Ψ 𝔻)(hΨm:MapsTo Ψ 𝔻 O)
    (hGc:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hP:∀z∈𝔻,Ψ (G z)=Φ z)
    {x y a₀ a b b₁:ℂ}{high ω ω' H β radial τ r₀ radial' r₁ rβ:ℝ→ℂ}
    (High:FullPath O x y high)
    (W:FullPath O y (Φ a₀) ω)
    (Rad:FullPath 𝔻 a₀ a radial)
    (T:FullPath 𝔻 a b τ)
    (R₀:FullPath 𝔻 a 0 r₀)
    (Rad':FullPath 𝔻 (G b) b₁ radial')
    (R₁:FullPath 𝔻 b₁ 0 r₁)
    (Rβ:FullPath 𝔻 (G 0) 0 rβ)
    (hβ:EqOn (Ψ∘rβ) β I₁)
    (hOld:Lnd O (join ω (join (Φ∘radial) (Φ∘r₀))) H)
    (hStep:Lnd O ω' (join high (join ω (join (Φ∘radial) (Φ∘τ))))):
    Lnd O (join ω' (join (Ψ∘radial') (Ψ∘r₁))) (join (join high H) β):=by
  have hRad:=Rad.compOn hΦc hΦm
  have hT:=T.compOn hΦc hΦm
  have hR:=R₀.compOn hΦc hΦm
  have hHighω:=High.cat W
  have hW0:Lnd O (join (join high ω) (Φ∘join radial r₀)) (join high H):=by
    rw[comp_join_eq]
    have hA:=actual_landed_concat_assoc High W (hRad.cat hR).asLanded
    exact hA.trans (High.refl_class.cat hOld (by rw[High.2.2.2,join_zero,W.2.2.1]))
  have hS:Lnd O ω' (join (join high ω) (Φ∘join radial τ)):=by
    rw[comp_join_eq]
    exact hStep.trans (actual_landed_concat_assoc High W (hRad.cat hT).asLanded).symm
  have hMain:=actual_native_omega_rank_step hΦc hΦm hΨc hΨm hGc hGm hP
    hHighω (Rad.cat T) (Rad.cat R₀) (Rad'.cat R₁) Rβ hβ hW0 hS
  simpa only[comp_join_eq] using hMain

end GeneralMultibrot.ActualNormalizedFilledEnd
