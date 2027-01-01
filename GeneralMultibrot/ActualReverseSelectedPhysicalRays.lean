/- The selected reverse-cycle access is a true physical ray at
each intermediate point, not merely a limiting normalized direction.
The zeroth access uses the returned ray; subsequent accesses have
their literal d-adic angle and their positive height rescaling. -/
module
public import GeneralMultibrot.ActualPhysicalInverseIterates
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
public import GeneralMultibrot.ActualReverseMarkedCycleIndex
public import GeneralMultibrot.ActualRawBandReturnLifts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_landed_physical_ray_same_phase {d:ℕ}(hd:2≤d){c a:ℂ}{α β:ℝ}
    (h:phaseAngle α=phaseAngle β):
    landedPhysicalRay hd c a α=landedPhysicalRay hd c a β:=by
  funext t
  simp only[landedPhysicalRay,physicalStrip_eq_angle_ray,h]

theorem actual_reverse_selected_physical_rays {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c a:ℂ}(hc:c∈multibrotSet d)
    {α β A B:ℝ}{k:ℤ}
    (hβ:β=(d:ℝ)^(p*q)*α-k)(hβI:β∈Icc A B)
    (hα:α∈landingAngles d hd c a)(hβL:β∈landingAngles d hd c a)
    {R I:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))
    (hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,((criticalIter d c)^[p]) (R (I z))=R z)
    {zret zraw:ℝ×ℝ→ℂ}
    (hRet:∀z∈Icc A B×ˢIoo (0:ℝ) 1,R (zret z)=physicalStrip hd c (z.2,z.1))
    (hRawM:MapsTo zraw (Icc A B×ˢIoo (0:ℝ) 1) (ball 0 1))
    (hRaw:∀z∈Icc A B×ˢIoo (0:ℝ) 1,R ((I^[q]) (zraw z))=
      physicalStrip hd c (z.2/(d:ℝ)^(p*q),(z.1+k)/(d:ℝ)^(p*q))):
    let θ:=fun i:ℕ=>if i=0 then β else (d:ℝ)^(p*(q-i))*α
    let σ:=fun i:ℕ=>fun t:ℝ=>if i=0 then t else (d:ℝ)^(p*(q-i))*(t/(d:ℝ)^(p*q))
    let z:=fun i:ℕ=>fun t:ℝ=>if i=0 then zret (β,t) else (I^[i]) (zraw (β,t))
    (∀i≤q,θ i∈landingAngles d hd c (((criticalIter d c)^[p*(reverseChildIndex hq i).val]) a))∧
    (∀i,Continuous (σ i)∧Tendsto (σ i) (𝓝[>]0) (𝓝[>]0))∧
    ∀i≤q,∀t∈Ioo 0 1,R (z i t)=physicalStrip hd c (σ i t,θ i):=by
  intro θ σ z
  have hD:0<(d:ℝ)^(p*q):=by positivity
  have hAngle:(β+k)/(d:ℝ)^(p*q)=α:=by
    apply (div_eq_iff hD.ne').2
    rw[hβ]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases h:i=0
    · subst i
      simpa[θ,reverseChildIndex_zero hq] using hβL
    · have hIdx:(reverseChildIndex hq i).val=q-i:=by
        change (q-i)%q=q-i
        exact Nat.mod_eq_of_lt (by omega)
      have hLand:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle α) (p*(q-i)) hα
      change Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) c (phaseAngle (θ i))) (𝓝[>]0)
        (𝓝 (((criticalIter d c)^[p*(reverseChildIndex hq i).val]) a))
      rw[hIdx]
      simp only[θ,h,if_false]
      rw[show (d:ℝ)^(p*(q-i))=((d^(p*(q-i)):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      exact hLand
  · intro i
    by_cases h:i=0
    · simp only[σ,h,if_true]
      refine ⟨by fun_prop,?_⟩
      simpa only[div_one] using (actual_tendsto_positive_rescale (show (0:ℝ)<1 by norm_num))
    · have he:0<(d:ℝ)^(p*(q-i)):=by positivity
      have hPos:0<(d:ℝ)^(p*(q-i))/(d:ℝ)^(p*q):=div_pos he hD
      have hEq:σ i=fun t:ℝ=>t / ((d:ℝ)^(p*(q-i))/(d:ℝ)^(p*q))⁻¹:=by
        funext t
        simp only[σ,h,if_false,div_inv_eq_mul]
        ring
      rw[hEq]
      exact ⟨by fun_prop,actual_tendsto_positive_rescale (inv_pos.mpr hPos)⟩
  · intro i hi t ht
    have htC:(β,t)∈Icc A B×ˢIoo (0:ℝ) 1:=⟨hβI,ht⟩
    by_cases h:i=0
    · simp only[z,σ,θ,h,if_true]
      exact hRet _ htC
    · have H:=actual_physical_inverse_intermediate hId hIm hI0 hBack (q:=q) (j:=q-i)
        (by omega) (hRawM htC)
      have hiEq:q-(q-i)=i:=by omega
      rw[hiEq,hRaw _ htC,hAngle] at H
      rw[show (((criticalIter d c)^[p])^[q-i])=(criticalIter d c)^[p*(q-i)] from (iterate_mul _ _ _).symm,
        physicalStrip_iterate hd hc (div_pos ht.1 hD)] at H
      simpa only[z,σ,θ,h,if_false] using H

end GeneralMultibrot.ActualNormalizedFilledEnd
