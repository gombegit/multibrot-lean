/- Calibrate the child-side outer mark along each literal selected
backward parent path. The child package and physical link are indexed
only by the actual finite child index. The repeated index at closure
therefore uses exactly the same ring, chart and link (while its
actual access may differ). -/
module
public import GeneralMultibrot.ActualSelectedChildAxisData
public import GeneralMultibrot.ActualReversePathPhysicalLink
public import GeneralMultibrot.ActualReverseSelectedPhysicalRays
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_selected_child_round_family {d q r:ℕ}(hd:2≤d)(hq:2≤q)
    {c:ℂ}{a:Fin q→ℂ}{Y:Set ℂ}{K:Fin q→Set ℂ}{T:Fin q→Fin r→Set ℂ}
    {δ C mOuter HOuter:ℝ}
    (M:∀j:Fin q,ActualNextOuterAxisData hd c (a j) Y (K j) (T j) δ C mOuter HOuter)
    (ha:∀j,a j∈K j){h:Fin q→ℝ}{H C':ℝ}{R:Fin q→ℂ→ℂ}
    (J:∀j:Fin q,ActualNextAxisLink (M j) (h j) H C' (R j))
    (θ:ℕ→ℝ)(γ:ℕ→ℝ→ℂ)(σ:ℕ→ℝ→ℝ)
    (hθ:∀i≤q,θ i∈landingAngles d hd c (a (reverseChildIndex hq i)))
    {ε:ℝ}(hε:0<ε)(hγc:∀i≤q,ContinuousOn (γ i) (Ioo 0 ε))
    (hγm:∀i≤q,MapsTo (γ i) (Ioo 0 ε) (S (h (reverseChildIndex hq i))))
    (hLow:∀i≤q,∀η>0,∀ᶠ t in 𝓝[>] (0:ℝ),(γ i t).im<η)
    (hσ:∀i,Continuous (σ i)∧Tendsto (σ i) (𝓝[>] (0:ℝ)) (𝓝[>] 0))
    (hPhys:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),R (reverseChildIndex hq i) (γ i t)=physicalStrip hd c (σ i t,θ i)):
    ∀i≤q,Nonempty (ActualSelectedChildAxisData (M (reverseChildIndex hq i))
      (J (reverseChildIndex hq i)) (θ i) (γ i)):=by
  intro i hi
  exact actual_selected_child_axis_data (M _) (J _) (ha _) (hθ i hi) hε (hγc i hi)
    (hγm i hi) (hLow i hi) (hσ i).1 (hσ i).2 (hPhys i hi)

end GeneralMultibrot.ActualNormalizedFilledEnd
