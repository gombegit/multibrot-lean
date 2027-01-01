/- True polynomial mapping of the whole selected ordinary child disks,
using common parent scale and the lower relative child diameter. -/
module
public import GeneralMultibrot.ActualPowerDiskChildContainment
public import GeneralMultibrot.ActualFixedAnchorExteriorGap
public import GeneralMultibrot.ActualExtraPreimageOutsideChildren
public import GeneralMultibrot.ActualUnramifiedChildCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_physical_child_disk_map {ι:Type}
    {K U:Set ℂ}{Y D:ι→ Set ℂ}(hK:IsCompact K)(hKn:K.Nontrivial)
    (hY:∀i,IsCompact (Y i))(hYn:∀i,(Y i).Nonempty)(hYK:∀i,Y i⊆K)
    {φK θK:ℂ→ ℂ}(EK:ExteriorPair K φK θK)
    {φ θ:ι→ ℂ→ ℂ}(E:∀i,ExteriorPair (Y i) (φ i) (θ i))
    {F:ℂ→ ℂ}(hF:Differentiable ℂ F){next:ι→ ι}
    (hNext:∀i,MapsTo F (Y i) (Y (next i)))
    {Rparent Rchild R δ:ℝ}(hRp:1<Rparent)(hRc:1<Rchild)
    (hR:0<R)(hδ:0<δ)
    (hD:∀i,δ*Metric.diam K≤Metric.diam (Y i))
    (hU:roundInside K θK Rparent⊆U)
    (hIn:∀i,roundInside (Y i) (θ i) Rchild⊆D i)
    (hBound:∀z:ℂ,∀s:ℝ,0<s → K⊆closedBall z s → ∀w∈U,dist (F w) z≤s*R)
    {R₀ ρ:ℝ}(hR₀:1<R₀)(hR₀p:R₀<Rparent)(hρ:1<ρ)(hρ₀:ρ<R₀)
    {m:ℕ}(hM:max 2 (32*R/δ)≤R₀^m)(hρP:ρ^m<Rchild):
    ∀i,MapsTo F (closedOrdinaryDisk (Y i) (θ i) ρ) (D (next i)):=by
  intro i z hz
  have hB:=actual_child_exterior_bound_from_parent hK hKn (hY i) (hY (next i))
    (hYn (next i)) (hYK i) (hYK (next i)) EK (E i) (E (next i))
    hR₀ hR₀p hR hδ (hD (next i)) hU hBound
  have hComp:=actual_exterior_power_comparison (hY i) (hY (next i)) (E i) (E (next i))
    hF (hNext i) hR₀ (hYn i) (fun w hw=>(hB w hw).trans hM)
  apply hIn
  rw [ordinaryNorm_roundInside_eq hRc]
  exact (hComp z ((show ordinaryNorm (Y i) (θ i) z≤ρ from hz).trans hρ₀.le)).trans_lt
    ((pow_le_pow_left₀ (zero_le_one.trans (ordinaryNorm_ge_one (E i) z)) hz m).trans_lt hρP)

end GeneralMultibrot.ActualCircleEnergySeparation
