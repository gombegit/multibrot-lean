/- Full physical raw cap classes are independent of positive
height. Angular variation occurs only in the middle third, so
a sufficiently high cap is transported by a common exterior
chart together with the TWO genuine endpoint rays. This can
replace arbitrary finite-cell connector choices in B13 Cmp.
Reconstructed unverified. -/
module
public import GeneralMultibrot.ActualPhysicalRayLoop
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

def physicalRankCap {d:ℕ}(hd:2≤d)(c x y:ℂ)(A B h:ℝ)(t:ℝ):ℂ:=
  if t=0 then x else if t=1 then y else
    physicalStrip hd c (h*actualRayLoopPotential t,actualRayLoopAngle A B t)

theorem actual_physicalStrip_eq_direct {d:ℕ}(hd:2≤d)(c:ℂ)(t θ:ℝ):
    physicalStrip hd c (t,θ)=directPhysicalStrip hd c (t,θ):=
  physicalStrip_eq_angle_ray hd c θ t

theorem actual_landedPhysicalRay_eq_direct {d:ℕ}(hd:2≤d)(c a:ℂ)(θ t:ℝ):
    landedPhysicalRay hd c a θ t=directLandedPhysicalRay hd c a θ t:=by
  by_cases e:t=0
  · simp[e,landedPhysicalRay,directLandedPhysicalRay]
  · simp[landedPhysicalRay,directLandedPhysicalRay,e,actual_physicalStrip_eq_direct]

theorem actual_physicalRankCap_eq_direct {d:ℕ}(hd:2≤d)(c x y:ℂ)(A B h t:ℝ):
    physicalRankCap hd c x y A B h t=directPhysicalRankCap hd c x y A B h t:=by
  by_cases e:t=0
  · simp[e,physicalRankCap,directPhysicalRankCap]
  by_cases e':t=1
  · simp[e',physicalRankCap,directPhysicalRankCap]
  · simp[physicalRankCap,directPhysicalRankCap,e,e',actual_physicalStrip_eq_direct,
      actualRayLoopAngle,directCapAngle,actualRayLoopPotential,directCapPotential]

theorem actual_physical_rank_cap_height_homotopy {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d){A B h₀ h₁:ℝ}(hA:A∈landingAngles d hd c x)
    (hB:B∈landingAngles d hd c y)(hh₀:0<h₀)(hh₁:0<h₁)
    {Z:Set ℂ}(hZ:Z⊆filledJuliaSet d c)(hx:x∉Z)(hy:y∉Z):
    let I:=Icc (0:ℝ) 1
    ∃H:ℝ×ℝ→ℂ,ContinuousOn H (I×ˢI)∧
      (∀t∈I,H (0,t)=physicalRankCap hd c x y A B h₀ t)∧
      (∀t∈I,H (1,t)=physicalRankCap hd c x y A B h₁ t)∧
      (∀s∈I,H (s,0)=x∧H (s,1)=y)∧
      ∀z∈I×ˢI,H z∈Zᶜ:=by
  simpa only[actual_physicalRankCap_eq_direct] using
    actual_direct_physical_rank_cap_height_homotopy hd hc hA hB hh₀ hh₁ hZ hx hy

/-- Only the two genuine endpoint ray maps, and the true common
outer exterior chart above H, are needed to match a literal
height-raised raw cap. -/
theorem actual_physical_rank_cap_high_alignment {d:ℕ}(hd:2≤d)
    {a b x y x' y':ℂ}{A B h H:ℝ}(hh:0<h)(hH:H≤h/3)
    {Q:ℂ→ℂ}
    (hA:∀t≥0,Q (landedPhysicalRay hd a x A t)=landedPhysicalRay hd b x' A t)
    (hB:∀t≥0,Q (landedPhysicalRay hd a y B t)=landedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (physicalStrip hd a (t,θ))=physicalStrip hd b (t,θ)):
    ∀t∈Icc (0:ℝ) 1,Q (physicalRankCap hd a x y A B h t)=physicalRankCap hd b x' y' A B h t:=by
  have hA':∀t≥0,Q (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b x' A t:=by
    simpa only[actual_landedPhysicalRay_eq_direct] using hA
  have hB':∀t≥0,Q (directLandedPhysicalRay hd a y B t)=directLandedPhysicalRay hd b y' B t:=by
    simpa only[actual_landedPhysicalRay_eq_direct] using hB
  have hOut:∀t≥H,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
    simpa only[actual_physicalStrip_eq_direct] using hOuter
  simpa only[actual_physicalRankCap_eq_direct] using
    actual_direct_physical_rank_cap_high_alignment hd hh hH hA' hB' hOut

/-- The actual forward iterate of every completed physical cap
is the exact cap at the multiplied height and multiplied real
angles. This is a literal equality, not a homotopy class. -/
theorem actual_physical_rank_cap_forward {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d){A B h:ℝ}(hh:0<h)(i:ℕ):
    ∀t∈Icc (0:ℝ) 1,(criticalIter d c)^[i] (physicalRankCap hd c x y A B h t)=
      physicalRankCap hd c ((criticalIter d c)^[i] x) ((criticalIter d c)^[i] y)
        ((d:ℝ)^i*A) ((d:ℝ)^i*B) ((d:ℝ)^i*h) t:=by
  simpa only[actual_physicalRankCap_eq_direct] using
    actual_direct_physical_rank_cap_forward hd hc hh i

end GeneralMultibrot.ActualNormalizedFilledEnd
