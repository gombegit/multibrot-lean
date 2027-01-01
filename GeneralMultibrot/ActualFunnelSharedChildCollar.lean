/- Quantitative common ordinary child collars inside BOTH genuine
truncated marked physical funnels, with fixed cutoff height y.
No geometric relation of the two exterior parametrizations is assumed. -/
module
public import GeneralMultibrot.ActualBoundedFunnelCollar
public import GeneralMultibrot.ActualChildOrdinaryCollarIntersection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPrimitiveFunnelRingHeight
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_sys_truncated_ring_height {ι:Type}{Y K D:Set ℂ}
    {F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(i:ι)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hYK:Y⊆Kᶜ){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (U:UniversalEnd Y (𝓝ˢ K) θ (P i) (h i))
    {y:ℝ}(hy:0<y)(hyh:y<h i/2)(hD:TauCeti.IsJordanDomain D)
    (hDE:D=K∪P i '' S y):∃A:RingCoordinates D K,y≤A.h:=by
  have hKD:K⊆D:=hDE ▸ subset_union_left
  have hEx:P i '' S y=D\K:=by
    rw[hDE]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨Or.inr ⟨w,hw,rfl⟩,hYK (U.af.maps ⟨hw.1,hw.2.trans (hyh.trans (half_lt_self (H.pos i)))⟩)⟩
    · rintro ⟨hz,hzK⟩
      exact hz.resolve_left hzK
  exact actual_funnel_ring_height hK hKc hKf hKn hYK E U hy
    (le_of_lt (hyh.trans (half_lt_self (H.pos i)))) hD hKD hEx
    (fun z hz w hw he=>actual_sys_half_fibers H i ⟨hz.1,hz.2.trans hyh⟩ ⟨hw.1,hw.2.trans hyh⟩ he)

theorem actual_funnel_shared_child_collar {ι κ:Type}{Y X K T V W:Set ℂ}
    {F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {F':κ→Filter ℂ}{P':κ→ℂ→ℂ}{h':κ→ℝ}
    (H:Sys Y F P h)(i:ι)(H':Sys X F' P' h')(j:κ)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTK:T⊆K)(hYK:Y⊆Kᶜ)(hXT:X⊆Tᶜ)
    {φ θ φ' θ':ℂ→ℂ}(E:ExteriorPair K φ θ)(E':ExteriorPair T φ' θ')
    (U:UniversalEnd Y (𝓝ˢ K) θ (P i) (h i))(U':UniversalEnd X (𝓝ˢ T) θ' (P' j) (h' j))
    {y L:ℝ}(hy:0<y)(hyh:y<h i/2)(hyh':y<h' j/2)
    (hV:TauCeti.IsJordanDomain V)(hW:TauCeti.IsJordanDomain W)
    (hVE:V=K∪P i '' S y)(hWE:W=T∪P' j '' S y)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let R:=1+Real.exp (-(2*π*(16*L^2*y⁻¹)+1))
    roundInside T θ' R⊆V∩W:=by
  intro R
  obtain ⟨A,hA⟩:=actual_sys_truncated_ring_height H i hK hKc hKf hKn hYK E U hy hyh hV hVE
  obtain ⟨C,hC⟩:=actual_sys_truncated_ring_height H' j hT hTc hTf hTn hXT E' U' hy hyh' hW hWE
  have hb:0<y⁻¹:=inv_pos.2 hy
  have hAi:A.h⁻¹≤y⁻¹:=inv_le_inv₀ (hy.trans_le hA) hy |>.2 hA
  have hCi:C.h⁻¹≤y⁻¹:=inv_le_inv₀ (hy.trans_le hC) hy |>.2 hC
  rw[actual_round_inside_eq E']
  exact actual_child_shared_ordinary_collar hV hW hK hT (hVE ▸ subset_union_left) (hWE ▸ subset_union_left)
    hTK A C E' hb hAi hCi hL0 hL

end GeneralMultibrot.ActualNormalizedFilledEnd
