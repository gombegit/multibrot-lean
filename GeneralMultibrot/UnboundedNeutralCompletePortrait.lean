/- Actual complete angular orbit, including at nonzero parabolic
returns. No local-connectivity or extra petal-count hypothesis. -/
module
public import GeneralMultibrot.UnboundedNeutralCharacteristic
public import GeneralMultibrot.ActualPeriodicRayBranchLocus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedNeutralCompletePortrait
open ActualDynamicalBoettcher DynamicalRays ActualDynamicalRayOrder ActualCoLandingPeriod
open ActualCharacteristicSectorCore ActualSatelliteAllPhaseCard ActualSatellitePortraitCard
open ActualShortestPortraitSector ActualRayReturnOrder ActualPeriodicRayBranchLocus
open UnboundedNeutralCharacteristic UnbrokenPeriodicProfile
set_option maxHeartbeats 2600000

theorem actual_nonzero_satellite_complete_angles {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ}(hc:c∈multibrotSet d) (hb:ExactPeriodicPoint d c b p)
    (hμ:cycleMultiplier d c b p≠0) {A:ℝ}(hA:A∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):
    ∀ j:ℕ,∀B∈landingAngles d hd c (orbitPoint d c b j),
      ∃ i<p*q,phaseAngle B=(phaseAngle A)^(d^i):=by
  have hq0:0<q:=by omega
  have hn:0<p*q:=Nat.mul_pos hb.1 hq0
  have hpn:p≤p*q:=by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
  let u:=phaseAngle A
  let R:=fun z:ℂ=>z^(d^p)
  let Θ:=actualLandedPhases d hd c b
  let A':ℝ:=(d:ℝ)^p*A
  have hA':A'∈landingAngles d hd c b:=landingAngles_mul hd hc hb.periodic.2 hA
  have hA'p:phaseAngle A'=u^(d^p):=by unfold A' u;rw [show (d:ℝ)^p=((d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hDiff:phaseAngle A≠phaseAngle A':=by
    rw [hA'p]
    intro he
    have hBad:=hAM p hb.1 he.symm
    exact (not_lt_of_ge hBad) (by nlinarith [hb.1])
  have hCard:=actual_nonzero_satellite_orbit_phase_count hd hq hc hb hμ hA hA' hDiff hAP hAM 0
  rw [orbitPoint_zero] at hCard
  have hMin:Function.minimalPeriod R u=q:=relative_phase_min_of_absolute hb.1 hq0 hAP hAM
  have hL(j:ℕ):R^[j] u∈Θ:=by
    have he:=phase_lands_iterate hd hc hA (p*j)
    have hf:orbitPoint d c b (p*j)=b:=(show IsPeriodicPt (criticalIter d c) p b from hb.periodic.2).mul_const j
    rw [hf] at he
    have hE:phaseAngle ((d:ℝ)^(p*j)*A)=R^[j] u:=by
      rw [show (d:ℝ)^(p*j)=((d^(p*j):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      simp only [R,u,iterate_phase_power,←pow_mul]
    refine ⟨by rw [←hE];exact norm_phaseAngle _,?_⟩
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (R^[j] u)) (𝓝[>]0) (𝓝 b)
    rw [←hE];exact he
  let E:Fin q→Θ:=fun i=>⟨R^[i.val] u,hL i.val⟩
  have hInj:Injective E:=by
    intro i j he
    have hR:R^[i.val] u=R^[j.val] u:=congrArg Subtype.val he
    have hI:Set.InjOn (fun k:ℕ=>R^[k] u) (Iio (Function.minimalPeriod R u)):=Function.iterate_injOn_Iio_minimalPeriod
    rw [hMin] at hI
    exact Fin.ext (hI i.isLt j.isLt hR)
  letI:Finite Θ:=Nat.finite_of_card_ne_zero (by change Nat.card (actualLandedPhases d hd c b)≠0;rw [hCard];omega)
  have hSurj:Surjective E:=((Nat.bijective_iff_injective_and_card E).2 ⟨hInj,by
    change Nat.card (Fin q)=Nat.card (actualLandedPhases d hd c b)
    rw [hCard];simp⟩).2
  intro j B hB
  let r:=j%p
  have hr:r<p:=Nat.mod_lt _ hb.1
  obtain ⟨e,he⟩:=actual_landed_phases_equiv_for_orbit hd hn hc hb hμ hA hAP hAM (hr.le.trans hpn)
  have hBr:B∈landingAngles d hd c (orbitPoint d c b r):=by
    rw [←orbitPoint_mod_period hb.periodic j];exact hB
  let v:actualLandedPhases d hd c (orbitPoint d c b r):=⟨phaseAngle B,norm_phaseAngle B,hBr⟩
  obtain ⟨i,hi⟩:=hSurj (e.symm v)
  have hEq:e (E i)=v:=by rw [hi,Equiv.apply_symm_apply]
  have hVal:phaseAngle B=(R^[i.val] u)^(d^r):=by
    have h:=he (E i)
    rw [hEq] at h
    exact h
  refine ⟨p*i.val+r,?_ ,?_⟩
  · nlinarith [i.isLt,hr,hb.1]
  · rw [hVal]
    simp only [R,u,iterate_phase_power,←pow_mul,←pow_add,←pow_mul]

end GeneralMultibrot.UnboundedNeutralCompletePortrait
