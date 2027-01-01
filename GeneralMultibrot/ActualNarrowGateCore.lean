/- Actual characteristic raw cores, with physically chosen noncritical
inverse branches. The old periodic ray angles alone label all backward
phases before the critical first preimage. -/
module
public import GeneralMultibrot.ActualNarrowGateDigit
public import GeneralMultibrot.ActualNarrowPuzzleRegion
public import GeneralMultibrot.ActualSectorSample
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGate GeneralMultibrot.ActualNarrowGateDigit
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualCharacteristicSamples
open GeneralMultibrot.ActualSectorSample GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNarrowGateCore
set_option maxHeartbeats 2900000

structure Gate {d n:ℕ}(hd:2≤d)(c q:ℂ)(A B H:ℝ)(P V:Set ℂ):Prop where
  hn:0<n
  hc:c∈multibrotSet d
  hAB:A<B
  hB1:B<A+1
  hH:0<H
  hA:A∈landingAngles d hd c q
  hB:B∈landingAngles d hd c q
  hAP:(phaseAngle A)^(d^n)=phaseAngle A
  hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k
  hFix:orbitPoint d c q n=q
  hcU:c∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2))
  hEx:∀k:ℕ,∀θ∈landingAngles d hd c (orbitPoint d c q k),θ∉Ioo A B
  hAvoid:∀k:ℕ,∀θ∈landingAngles d hd c (orbitPoint d c q k),
    Disjoint (actualClosedRay hd c θ (orbitPoint d c q k))
      (connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2)))
  hPc:IsCompact P
  hPcon:IsPreconnected P
  hcP:c∈P
  hPH:physicalStrip hd c (H,(A+B)/2)∈P
  hPS:P⊆connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2))
  hVo:IsOpen V
  hVc:IsPreconnected V
  hVb:Bornology.IsBounded V
  hVf:IsPreconnected Vᶜ
  hqV:q∈V
  hcV:c∈V
  hRV:sectorBelow hd c A B H q⊆V
  hVH:V⊆{z:ℂ|greenPotential d c z<H}
  hEarlier:∀k,0<k→k<n→c∉backwardSource d c n k V q
  hNest:closure (backwardSource d c n 0 V q)⊆V
  hTail:InjOn ((criticalIter d c)^[n-1]) (backwardSource d c n 0 V q)
  hGate:∀k,0<k→k<n→Disjoint P (backwardSource d c n k V q)

theorem actual_gate_exists {d n:ℕ}(hd:2≤d)(hn:0<n){c q:ℂ}(hc:c∈multibrotSet d){A B H:ℝ}
    (hAB:A<B)(hB1:B<A+1)(hH:0<H)(hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix:orbitPoint d c q n=q)(hRep:1<‖cycleMultiplier d c q n‖)
    (hcU:c∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2)))
    (hEx:∀k:ℕ,∀θ∈landingAngles d hd c (orbitPoint d c q k),θ∉Ioo A B)
    (hAvoid:∀k:ℕ,∀θ∈landingAngles d hd c (orbitPoint d c q k),
      Disjoint (actualClosedRay hd c θ (orbitPoint d c q k))
        (connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2)))) :
    ∃P V:Set ℂ,Gate (n:=n) hd c q A B H P V:=by
  obtain ⟨P,V,hPc,hPcon,hcP,hPH,hPS,hVo,hVc,hVb,hVf,hqV,hcV,hRV,hVH,hEarlier,hNest,hTail,hGate⟩:=
    actual_characteristic_raw_return_gate hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU hEx hAvoid
  exact ⟨P,V,⟨hn,hc,hAB,hB1,hH,hA,hB,hAP,hAM,hFix,hcU,hEx,hAvoid,hPc,hPcon,hcP,hPH,hPS,
    hVo,hVc,hVb,hVf,hqV,hcV,hRV,hVH,hEarlier,hNest,hTail,hGate⟩⟩

variable {d n:ℕ}{hd:2≤d}{c q:ℂ}{A B H:ℝ}{P V:Set ℂ}

variable (G:Gate (n:=n) hd c q A B H P V)
include G
lemma Gate.landingA : Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>]0) (𝓝 q) := by
  simp only [physicalStrip_eq_angle_ray];exact G.hA
lemma Gate.landingB : Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>]0) (𝓝 q) := by
  simp only [physicalStrip_eq_angle_ray];exact G.hB

lemma Gate.criticalR : c∈sectorBelow hd c A B H q:=by
  refine ⟨G.hcU,?_⟩
  change greenPotential d c c<H
  have h:=greenPotential_step d hd c 0
  rw [PolynomialCovering.criticalIter_zero (by omega:0<d) c,greenPotential_zero_of_mem hd G.hc,mul_zero] at h
  rw [h]
  exact G.hH

lemma Gate.core_preconnected {k:ℕ}(hk:k<n):
    IsPreconnected (backwardSource d c n k V q ∩ (((criticalIter d c)^[n-k])⁻¹' sectorBelow hd c A B H q)):=by
  obtain ⟨hUo,_,_,_,_,_⟩:=dynamical_ray_pair_two_components hd G.hc G.hAB G.hB1 G.landingA G.landingB
  have hGo:Continuous (fun z:ℂ=>greenPotential d c z):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hRo:IsOpen (sectorBelow hd c A B H q):=hUo.inter (isOpen_lt hGo continuous_const)
  exact backward_raw_core_connected hd c q G.hVo G.hVc G.hVb G.hVf G.hFix G.hqV hk
    (fun i hi hin=>G.hEarlier i (by omega) hin) hRo
    (actual_truncated_left_sector_preconnected hd G.hc G.hAB G.hB1 G.hH G.landingA G.landingB) G.criticalR G.hRV

/-- All earlier raw-core exterior points are actually on the outside
side of the old characteristic pair. -/
lemma Gate.earlier_core_outside {k:ℕ}(hk:0<k)(hkn:k<n):
    backwardSource d c n k V q ∩ (((criticalIter d c)^[n-k])⁻¹' sectorBelow hd c A B H q)⊆
      connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(B+A+1)/2)):=by
  obtain ⟨_,hS⟩:=actual_characteristic_backward_samples hd G.hn G.hc G.hAB G.hB1 G.hH G.hA G.hB G.hAP G.hAM G.hFix G.hEx G.hVo G.hqV
  obtain ⟨z,hz,hzS⟩:=hS k hk hkn
  exact raw_core_in_sampled_side (G.core_preconnected hkn)
    (actual_characteristic_cut_avoid (H:=H) hd G.hc G.hA G.hB G.hAvoid (n-k)) hz hzS

lemma Gate.phase_high_lt {k:ℕ}{z:ℂ}(hz:z∈backwardSource d c n k V q):greenPotential d c z<H:=by
  have hF:((criticalIter d c)^[n-k]) z∈V := connectedComponentIn_subset (((criticalIter d c)^[n-k])⁻¹' V) ((criticalIter d c)^[k] q) hz
  have hh:=G.hVH hF
  change greenPotential d c ((criticalIter d c)^[n-k] z)<H at hh
  rw [greenPotential_iterate d hd] at hh
  exact (le_mul_of_one_le_left (greenPotential_nonneg d hd c z) (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega)))).trans_lt hh

lemma Gate.phase_mark {k:ℕ}(hk:k≤n):
    orbitPoint d c q k∈backwardSource d c n k V q:=by
  apply mem_connectedComponentIn
  change (criticalIter d c)^[n-k] ((criticalIter d c)^[k] q)∈V
  rw [←iterate_add_apply,Nat.sub_add_cancel hk]
  change orbitPoint d c q n∈V
  rw [G.hFix]
  exact G.hqV

lemma Gate.phase_open (k:ℕ):IsOpen (backwardSource d c n k V q):=
  (G.hVo.preimage (return_continuous d c _)).connectedComponentIn

/-- Normalized old ray at a strict intermediate phase is in the
outside interval (possibly its left endpoint B). The normalization
uses only d,k,A and does not look at the parameter. -/
lemma Gate.normalized_old_outside {k:ℕ}(hk:0<k)(hkn:k<n){b:ℝ}
    (hb:phaseAngle b=phaseAngle ((d:ℝ)^k*A))(hba:A≤b)(hb1:b<A+1):
    B≤b∧Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 (orbitPoint d c q k)):=by
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hb
  have hland:=phase_lands_iterate hd G.hc G.hA k
  have hland':Tendsto (fun t=>physicalStrip hd c (t,(d:ℝ)^k*A)) (𝓝[>]0) (𝓝 (orbitPoint d c q k)):=by
    simp only [physicalStrip_eq_angle_ray];exact hland
  have hbL:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 (orbitPoint d c q k)):=by
    rw [hj];simpa only [physical_turn] using hland'
  have hbL':b∈landingAngles d hd c (orbitPoint d c q k):=by
    change Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle b)) (𝓝[>]0) (𝓝 (orbitPoint d c q k))
    simpa only [physicalStrip_eq_angle_ray] using hbL
  have hbA:A<b:=by
    refine lt_of_le_of_ne hba ?_
    intro he
    have hph:phaseAngle ((d:ℝ)^k*A)=phaseAngle A:=by rw [←hb,he]
    have hpow:(phaseAngle A)^(d^k)=phaseAngle A:=by
      rw [←phaseAngle_pow,show ((d^k:ℕ):ℝ)=(d:ℝ)^k by norm_cast]
      exact hph
    exact (not_le_of_gt hkn) (G.hAM k hk hpow)
  exact ⟨le_of_not_gt (fun h=>G.hEx k b hbL' ⟨hbA,h⟩),hbL⟩

/-- One genuine noncritical inverse branch from phase k+1 to phase k.
The same integer is forced in every parameter of this old portrait;
no continuity of a selected inverse through a critical parameter is
needed. -/
theorem Gate.phase_digit {k:ℕ}(hk:k+1<n){b:ℝ}(hb:phaseAngle b=phaseAngle ((d:ℝ)^(k+1)*A))
    (hbA:A≤b)(hb1:b<A+1){j:ℤ}(hj:(d:ℝ)*((d:ℝ)^k*A)=b+j):
    InjOn (criticalIter d c) (backwardSource d c n k V q) ∧
    ∀{s θ:ℝ},s∈Ioo 0 H→θ∈Ioo B (A+1)→
      (physicalStrip hd c (s/d,(θ+j)/d)∈backwardSource d c n k V q ↔
        physicalStrip hd c (s,θ)∈backwardSource d c n (k+1) V q):=by
  let U:=backwardSource d c n k V q
  let W:=backwardSource d c n (k+1) V q
  obtain ⟨hBb,hlandB⟩:=G.normalized_old_outside (k:=k+1) (by omega) hk hb hbA hb1
  obtain ⟨s₀,hs₀,e,he,hw⟩:=actual_right_ray_sample hd G.hc G.hH (sub_pos.mpr hb1) hlandB
    (G.phase_open (k+1)) (G.phase_mark hk.le)
  have hMeet:(W∩outsideBand hd c A B H).Nonempty:=⟨_,hw,⟨(s₀,b+e),⟨hs₀,⟨by linarith [he.1],by linarith [he.2]⟩⟩,rfl⟩⟩
  obtain ⟨T,hTo,hTc,hTb,hTf,hcT,hWT,hBand⟩:=actual_outside_band_target hd G.hc G.hAB G.hB1 G.hH
      G.landingA G.landingB G.hPc G.hPcon G.hcP G.hPH G.hPS isPreconnected_connectedComponentIn
      (G.hGate (k+1) (by omega) hk) (fun _ h=>G.phase_high_lt h) hMeet
  have hd0:0<(d:ℝ):=by positivity
  have hland:Tendsto (fun t=>physicalStrip hd c (t,(d:ℝ)^k*A)) (𝓝[>]0) (𝓝 (orbitPoint d c q k)):=by
    simp only [physicalStrip_eq_angle_ray];exact phase_lands_iterate hd G.hc G.hA k
  obtain ⟨t,ht,δ,hδ,hu⟩:=actual_right_ray_sample hd G.hc (div_pos G.hH hd0) (div_pos (sub_pos.mpr hb1) hd0)
    hland (G.phase_open k) (G.phase_mark (by omega))
  have hs:(d:ℝ)*t∈Ioo 0 H:=⟨mul_pos hd0 ht.1,by simpa [mul_comm] using (lt_div_iff₀ hd0).1 ht.2⟩
  have hθ:b+(d:ℝ)*δ∈Ioo B (A+1):=⟨by linarith [mul_pos hd0 hδ.1],by linarith [((lt_div_iff₀ hd0).1 hδ.2)]⟩
  have he₁:(d:ℝ)*t/d=t:=by field_simp
  have he₂:(b+(d:ℝ)*δ+(j:ℝ))/d=(d:ℝ)^k*A+δ:=by
    apply (div_eq_iff hd0.ne').2
    nlinarith [hj]
  have hSeed:physicalStrip hd c ((d:ℝ)*t/d,(b+(d:ℝ)*δ+(j:ℝ))/d)∈U:=by rw [he₁,he₂];exact hu
  have hMap:criticalIter d c '' U=W:=by
    simpa only [iterate_one] using (backwardSource_image (k:=k) hd c q G.hVo G.hVb G.hFix G.hqV 1 (by omega))
  exact actual_gate_inverse_digit hd G.hc hTo hTc hTb hTf hcT hWT isPreconnected_connectedComponentIn hMap hBand hs hθ hSeed

end GeneralMultibrot.ActualNarrowGateCore
