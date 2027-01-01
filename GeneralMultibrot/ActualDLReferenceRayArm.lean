/- Actual literal reference arms for the selected star class:
true landed exterior ray at each endpoint and one true equipment-
potential angular path. The exact polynomial iterate sends this
whole arm onto its literal target arm, with same parameter, when
both endpoints use the SAME integer phase branch. Every nonend
point of an arm is exterior and has arbitrarily small Green
height. No assumed path connectivity of filled Julia material. -/
module
public import GeneralMultibrot.ActualDynamicalSectorSeparation
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.ActualCharacteristicPath

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 2000000

/-- Literal completed physical ray segment from its accessible
landing point to a positive Green height. -/
def heightRayPath {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {A H:ℝ}{p:ℂ}(hH:0<H)(hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p)):
    Path p (physicalStrip hd c (H,A)):=
  {toFun:=fun t=>completedRay hd c A p (H*(t:ℝ))
   continuous_toFun:=(completedRay_continuous hd hc hA).comp (continuous_const.mul continuous_subtype_val)
   source':=by simp [completedRay,extendLanding]
   target':=by simp [completedRay,extendLanding,hH]}

/-- Literal physical equipotential angular interval at positive
height, with any orientation and any real angular lifts. -/
def equipotentialPath {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H)(A B:ℝ):Path (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B)):=
  {toFun:=fun t=>physicalStrip hd c (H,A+(t:ℝ)*(B-A))
   continuous_toFun:=(continuousOn_physicalStrip hd hc).comp_continuous
      (by fun_prop) (fun _=>hH)
   source':=by simp
   target':=by simp}

/-- Literal complete exterior reference arm; its endpoint vertices
are actual landed rays, and no intermediate point is filled. -/
def referenceArm {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}{p q:ℂ}(hH:0<H)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q)):Path p q:=
  ((heightRayPath hc hH hA).trans (equipotentialPath (hd:=hd) hc hH A B)).trans (heightRayPath hc hH hB).symm

/-- Exact completed ray iterate including its actual endpoint,
with a given physical landing-image identification. -/
theorem actual_completed_ray_reference_return {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (m:ℕ){A A':ℝ}{j:ℤ}(hAng:A'=(d:ℝ)^m*A+j){p p':ℂ}
    (hp:(criticalIter d c)^[m] p=p'):
    ∀t≥0,(criticalIter d c)^[m] (completedRay hd c A p t)=
      completedRay hd c A' p' ((d:ℝ)^m*t):=by
  intro t ht
  by_cases h:0<t
  · have hD:0<(d:ℝ)^m*t:=by positivity
    rw [completedRay,extendLanding,if_pos h,physicalStrip_iterate hd hc h m,completedRay,extendLanding,if_pos hD]
    exact (physicalStrip_fibers hd hc hD hD).mpr ⟨rfl,j,hAng⟩
  · have he:t=0:=le_antisymm (not_lt.mp h) ht
    subst t
    simpa [completedRay,extendLanding] using hp

/-- Genuine one-branch ray-and-equipotential reference arm return.
The SAME angular integer j at its two phases ensures the exact
angular connector, not merely its endpoints, maps correctly. -/
theorem actual_reference_arm_return {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (m:ℕ){A B A' B' H:ℝ}(hH:0<H){j:ℤ}
    (hA':A'=(d:ℝ)^m*A+j)(hB':B'=(d:ℝ)^m*B+j)
    {p q p' q':ℂ}(hp:(criticalIter d c)^[m] p=p')(hq:(criticalIter d c)^[m] q=q')
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hAp:Tendsto (fun t=>physicalStrip hd c (t,A')) (𝓝[>] 0) (𝓝 p'))
    (hBp:Tendsto (fun t=>physicalStrip hd c (t,B')) (𝓝[>] 0) (𝓝 q')):
    ∀t:I,(criticalIter d c)^[m] (referenceArm hc hH hA hB t)=
      referenceArm hc (show 0<(d:ℝ)^m*H by positivity) hAp hBp t:=by
  have hD:0<(d:ℝ)^m*H:=by positivity
  have hRay(C C':ℝ)(x y:ℂ)(hC:C'=(d:ℝ)^m*C+j)(hx:(criticalIter d c)^[m] x=y)
      (hl:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 x))
      (hl':Tendsto (fun t=>physicalStrip hd c (t,C')) (𝓝[>] 0) (𝓝 y))(t:I):
      (criticalIter d c)^[m] (heightRayPath hc hH hl t)=heightRayPath hc hD hl' t:=by
    change (criticalIter d c)^[m] (completedRay hd c C x (H*(t:ℝ)))=completedRay hd c C' y (((d:ℝ)^m*H)*(t:ℝ))
    rw [actual_completed_ray_reference_return hc m hC hx _ (mul_nonneg hH.le t.2.1)]
    congr 1
    ring
  have hEquip(t:I):(criticalIter d c)^[m] (equipotentialPath (hd:=hd) hc hH A B t)=equipotentialPath (hd:=hd) hc hD A' B' t:=by
    change (criticalIter d c)^[m] (physicalStrip hd c (H,A+(t:ℝ)*(B-A)))=
      physicalStrip hd c ((d:ℝ)^m*H,A'+(t:ℝ)*(B'-A'))
    rw [physicalStrip_iterate hd hc hH]
    apply (physicalStrip_fibers hd hc hD hD).mpr
    refine ⟨rfl,j,?_⟩
    rw [hA',hB'];ring
  intro t
  unfold referenceArm
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs with ht
  · rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact hRay A A' p p' hA' hp hA hAp _
    · exact hEquip _
  · exact hRay B B' q q' hB' hq hB hBp _

/-- Every point has Green height at most the chosen positive
height, and all proper arm interior points have positive height. -/
theorem actual_reference_arm_green {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}{p q:ℂ}(hH:0<H)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q)):
    (∀t:I,greenPotential d c (referenceArm hc hH hA hB t)≤H)∧
    (∀t∈Ioo (0:I) 1,0<greenPotential d c (referenceArm hc hH hA hB t)):=by
  have hRay(C:ℝ)(x:ℂ)(hl:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 x))(t:I):
      greenPotential d c (heightRayPath hc hH hl t)=H*(t:ℝ):=
    completedRay_green hd hc hl _ (mul_nonneg hH.le t.2.1)
  have hEquip(t:I):greenPotential d c (equipotentialPath (hd:=hd) hc hH A B t)=H:=physicalStrip_green hd hc hH
  constructor
  · intro t;unfold referenceArm;rw [Path.trans_apply];split_ifs
    · rw [Path.trans_apply];split_ifs
      · rw [hRay];exact mul_le_of_le_one_right hH.le (unitInterval.le_one _)
      · rw [hEquip]
    · change greenPotential d c (heightRayPath hc hH hB _)≤H
      rw [hRay];exact mul_le_of_le_one_right hH.le (unitInterval.le_one _)
  · intro t ht
    have ht0:0<(t:ℝ):=ht.1
    have ht1:(t:ℝ)<1:=ht.2
    unfold referenceArm;rw [Path.trans_apply];split_ifs with he
    · rw [Path.trans_apply];split_ifs
      · rw [hRay];exact mul_pos hH (by change 0<2*(2*(t:ℝ));linarith)
      · rw [hEquip];exact hH
    · change 0<greenPotential d c (heightRayPath hc hH hB _)
      rw [hRay]
      exact mul_pos hH (by change 0<1-(2*(t:ℝ)-1);linarith [ht1])

end GeneralMultibrot.ActualDLReferenceRayArm
