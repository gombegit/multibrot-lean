/- The common fixed-anchor exclusion works simultaneously for every
actual child, using only the true return map and disjoint collars. -/
module
public import GeneralMultibrot.ActualFixedAnchorExteriorGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_uniform_fixed_all_children_exterior_gap {ι:Type}
    {K U:Set ℂ}{Y D:ι→Set ℂ}(hK:IsCompact K)(hKn:K.Nontrivial)
    (hY:∀i,IsCompact (Y i))(hYn:∀i,(Y i).Nonempty)
    (hYK:∀i,Y i⊆K)
    {φK θK:ℂ→ℂ}(EK:ExteriorPair K φK θK)
    {φ θ:ι→ℂ→ℂ}(E:∀i,ExteriorPair (Y i) (φ i) (θ i))
    {F:ℂ→ℂ}(hF:Differentiable ℂ F)(hNext:∀i,∃j≠i,MapsTo F (Y i) (Y j))
    {Rparent Rchild R δ:ℝ}(hRp:1<Rparent)(hRc:1<Rchild)
    (hR:0<R)(hδ:0<δ)
    (hD:∀i,δ*Metric.diam K≤Metric.diam (Y i))
    (hU:roundInside K θK Rparent⊆U)
    (hIn:∀i,roundInside (Y i) (θ i) Rchild⊆D i)
    (hDis:Pairwise (Disjoint on D))
    (hBound:∀z:ℂ,∀s:ℝ,0<s → K⊆closedBall z s → ∀w∈U,dist (F w) z≤s*R)
    {R₀ ρ:ℝ}(hR₀:1<R₀)(hR₀p:R₀<Rparent)(hρ:1<ρ)(hρ₀:ρ<R₀)(hρC:ρ<Rchild)
    {m:ℕ}(hm:0<m)(hM:max 2 (32*R/δ)≤R₀^m)(hρP:ρ^m<Rchild):
    ∀i,∀z:ℂ,F z=z → z∉Y i∧ρ≤‖θ i z‖:=by
  intro i z hz
  obtain ⟨j,hji,hMap⟩:=hNext i
  have hB:=actual_child_exterior_bound_from_parent hK hKn (hY i) (hY j) (hYn j)
    (hYK i) (hYK j) EK (E i) (E j) hR₀ hR₀p hR hδ (hD j) hU hBound
  exact actual_fixed_anchor_exterior_gap (hY i) (hY j) (hYn i) (E i) (E j)
    hF hMap hR₀ hRc hρ hρ₀ hρC hm hρP (fun w hw=>(hB w hw).trans hM)
    (hIn i) (hIn j) (hDis hji.symm) hz

end GeneralMultibrot.ActualCircleEnergySeparation
