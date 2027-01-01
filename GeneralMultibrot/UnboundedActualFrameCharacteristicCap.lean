/- Genuine shortest satellite center cap for an already chosen marked
phase family. All cyclic marks and the rays are extracted from the
actual polynomial. -/
module
public import GeneralMultibrot.UnboundedActualCenterCharacteristicDigits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualFrameCharacteristicCap
open CenterPhaseDynamics CenterContactDynamics CenterContactClassification
open UnboundedActualMarkedContactFamily UnboundedSatelliteCapIncidence
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualRayReturnOrder ActualOrbitPortraitUnlink
open ActualCharacteristicSector ActualShortestPortraitSector SatelliteCenterBoundaryRays
open UnbrokenPeriodicProfile ActualDynamicalSectorSeparation ActualRayStripPullback ActualCoLandingPeriod ActualLandingPhasePeriod
open UnboundedActualCenterWind UnboundedActualCenterNetLift
open ActualRawSectorTarget ActualRawStripExactSides ActualCompletedBoundaryLifts
set_option maxHeartbeats 3300000

/-- Every actual marked contact family admits the true narrow
characteristic cap at its unique critical-value contact. -/
theorem actual_frame_characteristic_cap {d n:ℕ} {c:ℂ} (hd:2≤d) (hn:2≤n)
    (hc:IsCenter d c n) (hContact:(phaseContacts d c n 0).Nonempty)
    (G:MarkedPhaseFamily d n c) (hMark:G.H 1 1∈phaseContacts d c n 1):
    ∃ A B:ℝ,A<B∧B<A+1 ∧
      Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1)) ∧
      Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 (G.H 1 1)) ∧
      (phaseAngle A)^(d^n)=phaseAngle A ∧ (phaseAngle B)^(d^n)=phaseAngle B ∧
      (∀θ∈Ioo A B,θ∉landingAngles d hd c (G.H 1 1)) ∧
      orbitPoint d c 0 1∈connectedComponentIn
        (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ
        (physicalStrip hd c (1,(A+B)/2))∧
      let V:=sectorBelow hd c A B 1 (G.H 1 1)
      IsOpen V∧Bornology.IsBounded V∧G.H 1 '' ball 0 1⊆V∧
      (∀ z∈centerMarks d c,z∈V→z=orbitPoint d c 0 1)∧
      Disjoint (frontier V) (centerMarks d c):=by
  obtain ⟨q₀,p,hq₀,hpn,hpd,hRep,hQ,_⟩:=actual_center_contact_classification hd hc hContact
  have hq₀n:PeriodicPointOfPeriod d c q₀ n:=⟨hc.1,by
    obtain ⟨m,hm⟩:=hpd
    rw [hm]
    exact (show IsPeriodicPt (criticalIter d c) p q₀ from hq₀.periodic.2).mul_const m⟩
  let q₁:=orbitPoint d c q₀ 1
  have hq₁:q₁∈phaseContacts d c n 1:=by rw [hQ 1];exact mem_singleton _
  obtain ⟨_,hq₁Fix,hq₁Rep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩:=
    actual_shared_center_boundary_rays hd hc hn hq₁
  let g:=minimalPeriod (criticalIter d c) q₁
  have hq₁g:ExactPeriodicPoint d c q₁ g:=periodicPoint_minimalPeriod ⟨hc.1,hq₁Fix⟩
  have hgn:g∣n:=(show IsPeriodicPt (criticalIter d c) n q₁ from hq₁Fix).minimalPeriod_dvd
  have hRepG:1<‖cycleMultiplier d c q₁ g‖:=by
    by_contra! he
    obtain ⟨m,hm⟩:=hgn
    rw [hm,cycleMultiplier_multiple hq₁g.periodic,norm_pow] at hq₁Rep
    exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) he)) hq₁Rep
  let f:ℂ→ℂ:=fun z=>z^d
  have hαPer:IsPeriodicPt f n (phaseAngle α):=by
    change (fun z:ℂ=>z^d)^[n] (phaseAngle α)=phaseAngle α
    rwa [iterate_phase_power]
  let m:=minimalPeriod f (phaseAngle α)
  have hm:0<m:=hαPer.minimalPeriod_pos hc.1
  have hmd:m∣n:=hαPer.minimalPeriod_dvd
  have hαPm:(phaseAngle α)^(d^m)=phaseAngle α:=by
    have h:=Function.iterate_minimalPeriod (f:=f) (x:=phaseAngle α)
    simpa only [f,iterate_phase_power] using h
  have hαMin:∀ k,0<k→(phaseAngle α)^(d^k)=phaseAngle α→m≤k:=by
    intro k hk hp
    have hkp:IsPeriodicPt f k (phaseAngle α):=by
      change (fun z:ℂ=>z^d)^[k] (phaseAngle α)=phaseAngle α
      rwa [iterate_phase_power]
    exact Nat.le_of_dvd hk hkp.minimalPeriod_dvd
  obtain ⟨i,hi,A,B,_,_,hAB',hB1',hAL,hBL,hAP',hBP',_,_,_,hcU,hMin,hEx,hOut⟩:=
    actual_repelling_characteristic_sector hd hc.mem_multibrotSet hq₁g hRepG hm hA hB hne hαPm hαMin
  let q:=orbitPoint d c q₁ i
  let r:ℕ:=(1+i)%n
  have hr:r<n:=Nat.mod_lt _ hc.1
  have hqEq:q=orbitPoint d c q₀ r:=by dsimp [q,q₁,r];rw [←orbitPoint_add,orbitPoint_mod_period hq₀n,add_comm i 1]
  have hNo:∀ θ∈Ioo A B,θ∉landingAngles d hd c q:=by
    intro θ hθ hL
    exact (hEx 0 θ (by simpa [q] using hL)).1 hθ
  have hAL' : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq,q] using hAL
  have hBL' : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq,q] using hBL
  let U:=connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2))
  have hOut' : ∀ j,orbitPoint d c q₀ j∉U := by
    intro j
    let k:=n-r+j
    have hEq:orbitPoint d c q k=orbitPoint d c q₀ j:=by
      rw [hqEq,←orbitPoint_add,show k+r=j+n by dsimp [k];omega,orbitPoint_add,hq₀n.2]
    rw [←hEq]
    exact hOut k
  obtain ⟨hq1,hSector,hOnly,_⟩:=actual_satellite_sector_incidence hd hc (by omega) hr hqEq hQ
    hAB' hB1' hAL' hBL' hNo hcU hOut'
  have hGq:G.H 1 1=q:=by
    rw [hQ 1] at hMark
    exact (mem_singleton_iff.1 hMark).trans hq1.symm
  have hPA:(phaseAngle A)^(d^n)=phaseAngle A:=by
    rw [periodic_phase_mod hd hAP' n,Nat.mod_eq_zero_of_dvd hmd,pow_zero,pow_one]
  have hPB:(phaseAngle B)^(d^n)=phaseAngle B:=by
    rw [periodic_phase_mod hd hBP' n,Nat.mod_eq_zero_of_dvd hmd,pow_zero,pow_one]
  have hFix:orbitPoint d c q n=q:=by
    rw [hqEq,←orbitPoint_add,add_comm n r,orbitPoint_add,hq₀n.2]
  obtain ⟨G',hG',hVo,hVb,hVc,hVt,hBasin,hOnly',hAvoid,hqFr⟩:=
    actual_satellite_cap_data hd hc (by omega) hr hqEq hQ hAB' hB1' hAL' hBL' hNo hcU hOut' hFix
  obtain ⟨X,hX⟩:=G.chart 1 (by omega)
  obtain ⟨Y,hY⟩:=G'.chart 1 (by omega)
  have hE:G.H 1 '' ball 0 1=G'.H 1 '' ball 0 1:=by rw [hX,hY,X.bijInner.image_eq,Y.bijInner.image_eq]
  have hIn:G.H 1 '' ball 0 1⊆sectorBelow hd c A B 1 q:=hE.symm ▸ hBasin
  have hZ:orbitPoint d c 0 1=c:=by change criticalIter d c 0=c;rw [criticalIter,zero_pow (by omega),zero_add]
  rw [hGq]
  exact ⟨A,B,hAB',hB1',hAL',hBL',hPA,hPB,hNo,hZ.symm ▸ hcU,hVo,hVb,hIn,hOnly',hAvoid⟩
end GeneralMultibrot.UnboundedActualFrameCharacteristicCap
