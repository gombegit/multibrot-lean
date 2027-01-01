/- The shifted first disk in an actual raw cycle has exactly the same
normalized projection as its literal returned ray. Its marked child
limit is consequently obtained from the true physical landing, not
from a falsely global inverse of the filled physical projection. -/
module
public import GeneralMultibrot.ActualPhaseAValueRawCycle
public import GeneralMultibrot.ActualBasedChannelTransition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_raw_cycle_initial_projection {d:ℕ}(hd:2≤d){c a:ℂ}
    {A B β:ℝ}(hβI:β∈Icc A B)(hβ:β∈landingAngles d hd c a)
    {X:Set ℂ}{N:Filter ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (E:AF X N P h)(L:ActualLiftedEnd p P h)(m:ℤ)
    {zret zraw:ℝ×ℝ→ℂ}{g:ℂ→ℂ}(hg:ContinuousAt g a)
    (hRetM:MapsTo zret (Icc A B×ˢIoo (0:ℝ) 1) (ball 0 1))
    (hRawM:MapsTo zraw (Icc A B×ˢIoo (0:ℝ) 1) (ball 0 1))
    (hDeck:∀z∈Icc A B×ˢIoo (0:ℝ) 1,zraw z=L.T' (L.T (zret z)+m))
    (hRetNorm:∀z∈Icc A B×ˢIoo (0:ℝ) 1,p (zret z)=g (physicalStrip hd c (z.2,z.1))):
    Tendsto (fun t:ℝ=>p (zraw (β,t))) (𝓝[>]0) (𝓝 (g a)):=by
  have hLand:Tendsto (fun t:ℝ=>physicalStrip hd c (t,β)) (𝓝[>]0) (𝓝 a):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hβ
  have hG:=hg.tendsto.comp hLand
  apply hG.congr'
  filter_upwards[show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos] with t ht
  have hz:(β,t)∈Icc A B×ˢIoo (0:ℝ) 1:=⟨hβI,ht⟩
  change g (physicalStrip hd c (t,β))=p (zraw (β,t))
  rw[←hRetNorm _ hz,hDeck _ hz]
  have hT:L.T (zret (β,t))+m∈S h:=add_mem (L.maps (hRetM hz)) m
  rw[←L.proj _ (L.maps' hT),L.right _ hT,E.per (L.maps (hRetM hz)) m,L.proj _ (hRetM hz)]

end GeneralMultibrot.ActualNormalizedFilledEnd
