/- Exact angular-strip transport between ANY two physical parameters
with the same old characteristic orbit portrait. This is a reverse
induction on actual connected raw components and not a presumed
tuning correspondence. -/
module
public import GeneralMultibrot.ActualNarrowGateCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowGateDigit
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualSectorSample
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualNarrowCoreTransport
set_option maxHeartbeats 2400000

variable {d n:ℕ}{hd:2≤d}{A B H:ℝ}{c q:ℂ}{P V:Set ℂ}

/-- Physically accurate outside-sector coordinates at an earlier
component. The true high point lies in the exterior of the unique
old pair, so the angle has its representative strictly in (B,A+1).
-/
theorem Gate.earlier_core_coordinates (G:Gate (n:=n) hd c q A B H P V)
    {k:ℕ}(hk:0<k)(hkn:k<n){z:ℂ}
    (hz:z∈backwardSource d c n k V q∩(((criticalIter d c)^[n-k])⁻¹' sectorBelow hd c A B H q))
    (hGz:0<greenPotential d c z):
    ∃s∈Ioo 0 H,∃θ∈Ioo B (A+1),physicalStrip hd c (s,θ)=z:=by
  have hSide:=G.earlier_core_outside hk hkn hz
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hzCut:z∉actualClosedRay hd c A q∪actualClosedRay hd c B q:=connectedComponentIn_subset _ _ hSide
  have hzRight:z∈exteriorSector hd c B (A+1):=by
    rcases exterior_point_on_one_side hd G.hc G.hAB G.hB1 G.landingA G.landingB hGz hzCut with h|h
    · exact (disjoint_left.1 hDis (hLeft h) hSide).elim
    · exact h
  obtain ⟨u,hu,hu'⟩:=hzRight
  have hh:=G.phase_high_lt hz.1
  rw [←hu',physicalStrip_green hd G.hc hu.1] at hh
  exact ⟨u.1,⟨hu.1,hh⟩,u.2,hu.2,hu'⟩

/-- Physical target-sector membership is the same angular
condition throughout the portrait, regardless of the parameter. -/
theorem target_sector_strip_transport {c' q':ℂ}{P' V':Set ℂ}
    (G:Gate (n:=n) hd c q A B H P V)(G':Gate (n:=n) hd c' q' A B H P' V')
    {s θ:ℝ}(hs:0<s)(h:physicalStrip hd c (s,θ)∈sectorBelow hd c A B H q):
    physicalStrip hd c' (s,θ)∈sectorBelow hd c' A B H q':=by
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hzG:0<greenPotential d c (physicalStrip hd c (s,θ)):=by rw [physicalStrip_green hd G.hc hs];exact hs
  have hzCut:physicalStrip hd c (s,θ)∉actualClosedRay hd c A q∪actualClosedRay hd c B q:=connectedComponentIn_subset _ _ h.1
  have hzExt:physicalStrip hd c (s,θ)∈exteriorSector hd c A B:=by
    rcases exterior_point_on_one_side hd G.hc G.hAB G.hB1 G.landingA G.landingB hzG hzCut with hz|hz
    · exact hz
    · exact (disjoint_left.1 hDis h.1 (hRight hz)).elim
  obtain ⟨u,hu,hu'⟩:=hzExt
  have heq:=physicalStrip_fibers hd G.hc hu.1 hs |>.1 hu'
  have heq':physicalStrip hd c' u=physicalStrip hd c' (s,θ):=(physicalStrip_fibers hd G'.hc hu.1 hs).2 heq
  obtain ⟨_,_,_,_,hLeft',_⟩:=dynamical_ray_pair_two_components hd G'.hc G'.hAB G'.hB1 G'.landingA G'.landingB
  have hGreen:(greenPotential d c (physicalStrip hd c (s,θ)))<H:=h.2
  rw [physicalStrip_green hd G.hc hs] at hGreen
  refine ⟨hLeft' ⟨u,hu,heq'⟩,?_⟩
  change greenPotential d c' (physicalStrip hd c' (s,θ))<H
  rwa [physicalStrip_green hd G'.hc hs]

lemma Gate.last_phase (G:Gate (n:=n) hd c q A B H P V) {k:ℕ}(hk:k+1=n):
    backwardSource d c n k V q=(criticalIter d c)⁻¹' V:=by
  let f:=criticalIter d c
  have hBase:f (f^[k] q)∈V:=by rw [←iterate_succ_apply' f k,show k.succ=n by omega];change orbitPoint d c q n∈V;rw [G.hFix];exact G.hqV
  have hD:IsPreconnected (f⁻¹' V):=critical_preimage_connected hd c G.hVo G.hVc G.hcV
  unfold backwardSource
  rw [show n-k=1 by omega,iterate_one]
  exact subset_antisymm (connectedComponentIn_subset _ _) (hD.subset_connectedComponentIn hBase subset_rfl)

/-- Every positive raw-core angular strip is transported exactly to a
second parameter's physical marked component. This reverse induction
uses the actual inverse digit at each noncritical step, with no
hypothesis of combinatorial renormalization correspondence. -/
theorem core_strip_transport {c' q':ℂ}{P' V':Set ℂ}
    (G:Gate (n:=n) hd c q A B H P V)(G':Gate (n:=n) hd c' q' A B H P' V'):
    ∀{k:ℕ},k<n→∀{s θ:ℝ},0<s→
      physicalStrip hd c (s,θ)∈backwardSource d c n k V q∩(((criticalIter d c)^[n-k])⁻¹' sectorBelow hd c A B H q)→
      physicalStrip hd c' (s,θ)∈backwardSource d c' n k V' q'∩(((criticalIter d c')^[n-k])⁻¹' sectorBelow hd c' A B H q'):=by
  have aux:∀m:ℕ,∀k:ℕ,k<n→n-k=m→∀s θ:ℝ,0<s→
      physicalStrip hd c (s,θ)∈backwardSource d c n k V q∩(((criticalIter d c)^[n-k])⁻¹' sectorBelow hd c A B H q)→
      physicalStrip hd c' (s,θ)∈backwardSource d c' n k V' q'∩(((criticalIter d c')^[n-k])⁻¹' sectorBelow hd c' A B H q'):=by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k hk hm s θ hs hz
      let f:=criticalIter d c
      let f':=criticalIter d c'
      let z:=physicalStrip hd c (s,θ)
      let z':=physicalStrip hd c' (s,θ)
      have hTarget:f'^[n-k] z'∈sectorBelow hd c' A B H q':=by
        have h0:f^[n-k] z∈sectorBelow hd c A B H q:=hz.2
        change (criticalIter d c)^[n-k] (physicalStrip hd c (s,θ))∈sectorBelow hd c A B H q at h0
        rw [physicalStrip_iterate hd G.hc hs] at h0
        change (criticalIter d c')^[n-k] (physicalStrip hd c' (s,θ))∈sectorBelow hd c' A B H q'
        rw [physicalStrip_iterate hd G'.hc hs]
        exact target_sector_strip_transport G G' (mul_pos (by positivity:(0:ℝ)<(d:ℝ)^(n-k)) hs) h0
      by_cases hlast:k+1=n
      · refine ⟨?_,hTarget⟩
        rw [Gate.last_phase G' hlast]
        rw [show n-k=1 by omega,iterate_one] at hTarget
        exact G'.hRV hTarget
      have hk1:k+1<n:=by omega
      have hMap:criticalIter d c '' backwardSource d c n k V q=backwardSource d c n (k+1) V q:=by
        simpa only [iterate_one] using (backwardSource_image (k:=k) hd c q G.hVo G.hVb G.hFix G.hqV 1 (by omega))
      have hW:f z∈backwardSource d c n (k+1) V q:=hMap ▸ mem_image_of_mem f hz.1
      have hR:f^[n-(k+1)] (f z)∈sectorBelow hd c A B H q:=by
        rw [←iterate_succ_apply,show (n-(k+1)).succ=n-k by omega]
        exact hz.2
      have hd0:0<(d:ℝ):=by positivity
      have hFMap:f z=physicalStrip hd c ((d:ℝ)*s,(d:ℝ)*θ):=physicalStrip_map hd G.hc hs
      have hFMap':f' z'=physicalStrip hd c' ((d:ℝ)*s,(d:ℝ)*θ):=physicalStrip_map hd G'.hc hs
      have hFG:0<greenPotential d c (f z):=by rw [hFMap,physicalStrip_green hd G.hc (mul_pos hd0 hs)];positivity
      obtain ⟨t,ht,β,hβ,he⟩:=Gate.earlier_core_coordinates G (k:=k+1) (by omega) hk1 ⟨hW,hR⟩ hFG
      have heData:((t,β):ℝ×ℝ).1=(((d:ℝ)*s,(d:ℝ)*θ):ℝ×ℝ).1∧
          ∃j:ℤ,(((d:ℝ)*s,(d:ℝ)*θ):ℝ×ℝ).2=((t,β):ℝ×ℝ).2+j:=
        (physicalStrip_fibers hd G.hc ht.1 (mul_pos hd0 hs)).1 (he.trans hFMap)
      have he':physicalStrip hd c' (t,β)=f' z':=((physicalStrip_fibers hd G'.hc ht.1 (mul_pos hd0 hs)).2 heData).trans hFMap'.symm
      have hW':physicalStrip hd c' (t,β)∈backwardSource d c' n (k+1) V' q':=
        (ih (n-(k+1)) (by omega) (k+1) hk1 rfl t β ht.1 (he.symm ▸ ⟨hW,hR⟩)).1
      obtain ⟨l,hbA,hb1⟩:=normalize_angle_interval A ((d:ℝ)^(k+1)*A)
      let b:ℝ:=(d:ℝ)^(k+1)*A+l
      have hb:phaseAngle b=phaseAngle ((d:ℝ)^(k+1)*A):=(phaseAngle_eq_iff).2 ⟨l,rfl⟩
      have hj:(d:ℝ)*((d:ℝ)^k*A)=b+(-l:ℤ):=by dsimp [b];push_cast;rw [pow_succ];ring
      obtain ⟨hInj,hDig⟩:=G.phase_digit hk1 hb hbA hb1 hj
      obtain ⟨hInj',hDig'⟩:=G'.phase_digit hk1 hb hbA hb1 hj
      have hLift:physicalStrip hd c (t/d,(β+(-l:ℤ))/d)∈backwardSource d c n k V q:=(hDig ht hβ).2 (he.symm ▸ hW)
      have hLift':physicalStrip hd c' (t/d,(β+(-l:ℤ))/d)∈backwardSource d c' n k V' q':=(hDig' ht hβ).2 hW'
      have hReturn:f (physicalStrip hd c (t/d,(β+(-l:ℤ))/d))=physicalStrip hd c (t,β):=by
        change criticalIter d c (physicalStrip hd c (t/d,(β+(-l:ℤ))/d))=_
        rw [physicalStrip_map hd G.hc (q:=(t/d,(β+(-l:ℤ))/d)) (div_pos ht.1 hd0)]
        apply (physicalStrip_fibers hd G.hc (q:=((d:ℝ)*(t/d),(d:ℝ)*((β+(-l:ℤ))/d))) (q':=(t,β))
          (mul_pos hd0 (div_pos ht.1 hd0)) ht.1).2
        refine ⟨by dsimp;field_simp,⟨l,?_⟩⟩
        dsimp;push_cast;field_simp;ring
      have hzLift:physicalStrip hd c (t/d,(β+(-l:ℤ))/d)=z:=hInj hLift hz.1 (hReturn.trans he)
      have hzLift':physicalStrip hd c' (t/d,(β+(-l:ℤ))/d)=z':=
        (physicalStrip_fibers hd G'.hc (q:=(t/d,(β+(-l:ℤ))/d)) (q':=(s,θ)) (div_pos ht.1 hd0) hs).2
          ((physicalStrip_fibers hd G.hc (q:=(t/d,(β+(-l:ℤ))/d)) (q':=(s,θ)) (div_pos ht.1 hd0) hs).1 hzLift)
      refine ⟨?_,hTarget⟩
      change z'∈backwardSource d c' n k V' q'
      rw [←hzLift'];exact hLift'
  intro k hk s θ hs hz
  exact aux (n-k) k hk rfl s θ hs hz

end GeneralMultibrot.ActualNarrowCoreTransport
