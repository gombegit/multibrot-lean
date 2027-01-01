/- The actual complete canonical peripheral height is uniformly
bounded from above when one genuine sibling point lies at a bounded
relative Euclidean distance. The embedded quarter funnel is enough,
and the excluded sibling need not have any boundary regularity. -/
module
public import GeneralMultibrot.ActualFunnelHeightSiblingBound
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

theorem actual_sys_height_near_sibling {ι:Type}{Y K:Set ℂ}
    {F:ι→ Filter ℂ}{P:ι→ ℂ→ ℂ}{h:ι→ ℝ}(H:Sys Y F P h)(i:ι)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)(hY:Y⊆Kᶜ)
    {φ θ:ℂ→ ℂ}(E:ExteriorPair K φ θ)(A:UniversalEnd Y (𝓝ˢ K) θ (P i) (h i))
    {p:ℂ}(hpK:p∉K)(hpY:p∉Y){R:ℝ}(hR:0≤R)
    (hNear:∀a∈K,dist a p≤R*Metric.diam K):
    h i≤64*π*(R+1/2)^2:=by
  have hh:=H.pos i
  have hh4:0<h i/4:=by positivity
  have hh42:h i/4<h i/2:=by linarith
  obtain ⟨D,hD,hDE,hFr,hKD⟩:=actual_sys_funnel_at H i hK hKc hKn.nonempty hY E A hh4 hh42
  have hPD:MapsTo (P i) (S (h i/4)) D:=by
    intro z hz
    rw [hDE]
    exact Or.inr (mem_image_of_mem _ hz)
  have hpD:p∉D:=by
    rw [hDE]
    rintro (hp|⟨z,hz,rfl⟩)
    · exact hpK hp
    · exact hpY (A.af.maps (S_mono (hh42.trans (half_lt_self hh)).le hz))
  have hFib:∀z∈S (h i/4),∀w∈S (h i/4),P i z=P i w→ ∃n:ℤ,w=z+n:=
    fun z hz w hw Hs=>actual_sys_half_fibers H i
      (S_mono hh42.le hz) (S_mono hh42.le hw) Hs
  let s:=Metric.diam K
  have hs:0<s:=Metric.diam_pos hKn hK.isBounded
  have hSpan:∃a∈K,∃b∈K,s/2≤dist a b:=by
    by_contra! H
    have hSmall:Metric.diam K≤s/2:=Metric.diam_le_of_forall_dist_le (by positivity)
      (fun a ha b hb=>(H a ha b hb).le)
    change s≤s/2 at hSmall
    linarith
  obtain ⟨a,ha,b,hb,hab⟩:=hSpan
  have H:=actual_funnel_height_sibling_bound hh4 hh42.le hY E A hD hPD hFib ha hb hpD
    hs hR hab (hNear a ha)
  linarith

end GeneralMultibrot.ActualCircleEnergySeparation
