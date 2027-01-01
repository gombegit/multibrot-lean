/- The literal parent universal-kernel inverse chart and the actual
nested ring projection identify the same selected physical path.
This is the bridge from reverse-cycle rays to child calibration. -/
module
public import GeneralMultibrot.ActualPhysicalNestedAccessLinkLow
public import GeneralMultibrot.ActualReverseMarkedCycleIndex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_reverse_path_physical_link {d q:ℕ}(hd:2≤d)(hq:2≤q){c:ℂ}
    {p R:ℂ→ℂ}{P:Fin q→ℂ→ℂ}{h:Fin q→ℝ}
    (L:∀j,ActualLiftedEnd p (P j) (h j))
    (γ:ℕ→ℝ→ℂ)(u:ℕ→ℝ→ℂ)(σ:ℕ→ℝ→ℝ)(θ:ℕ→ℝ)
    (hγ:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),γ i t∈S (h (reverseChildIndex hq i)))
    (hPath:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),(L (reverseChildIndex hq i)).T' (γ i t)=u i t)
    (hRay:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),R (u i t)=physicalStrip hd c (σ i t,θ i))
    (A:Fin q→ℂ→ℂ)
    (hRel:∀j,∀z∈S (h j),A j z=R ((L j).T' z)):
    ∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),A (reverseChildIndex hq i) (γ i t)=physicalStrip hd c (σ i t,θ i):=by
  intro i hi
  filter_upwards[hγ i hi,hPath i hi,hRay i hi] with t hS hP hR
  rw[hRel _ _ hS,hP,hR]

end GeneralMultibrot.ActualNormalizedFilledEnd
