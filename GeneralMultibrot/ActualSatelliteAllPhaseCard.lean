/-
The exact actual full satellite portrait ray count transfers to every
point of the actual periodic orbit. This removes the requirement to
supply a characteristic point as an input to the cardinal theorem.
-/
module
public import GeneralMultibrot.ActualSatellitePortraitCard

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
namespace GeneralMultibrot.ActualSatelliteAllPhaseCard
set_option maxHeartbeats 2000000

/-- Exact noncritical full landed-phase correspondence from one actual
periodic orbit point to any other prescribed orbit phase. The shared
actual ray period makes the backward iterate a genuine inverse phase
map, not a guessed tuning correspondence. -/
theorem actual_landed_phases_equiv_for_orbit {d p n:ℕ} (hd:2≤d) (hn:0<n)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c x p)
    (hμ:cycleMultiplier d c x p≠0) {A:ℝ}
    (hA:A∈landingAngles d hd c x) (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hAM:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → n≤k)
    {i:ℕ} (hi:i≤n) :
    ∃ e:actualLandedPhases d hd c x ≃ actualLandedPhases d hd c (orbitPoint d c x i),
      ∀u:actualLandedPhases d hd c x,(e u:ℂ)=(u:ℂ)^(d^i) := by
  let X:=actualLandedPhases d hd c x
  let y:=orbitPoint d c x i
  let Y:=actualLandedPhases d hd c y
  have hfx:orbitPoint d c x n=x := by
    have he:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) n hA
    rw [hAP] at he
    exact tendsto_nhds_unique he hA
  let e:X→Y:=fun u=>⟨(u:ℂ)^(d^i),by
    refine ⟨by simp [norm_pow,u.2.1],?_⟩
    exact image_ray_lands hd (globalChart d hd) hc u.2.1 i u.2.2⟩
  have hInj:Injective e := by
    intro u v he
    exact Subtype.ext (landing_power_injective hd (globalChart d hd) hc
      (periodic_orbit_nonzero_multiplier hd hp.periodic hμ i) u.2.1 v.2.1 u.2.2 v.2.2 (congrArg Subtype.val he))
  have hSurj:Surjective e := by
    intro v
    obtain ⟨B,hB⟩:=exists_real_angle v.2.1
    have hBL:B∈landingAngles d hd c y := by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B)) (𝓝[>] 0) (𝓝 y)
      rw [hB];exact v.2.2
    have hVper:((v:ℂ)^(d^n))=v := by
      have hh:=(actual_orbit_angle_exact_period hd hc hp hμ hn hA hAP hAM i hBL).1
      rwa [hB] at hh
    let u:ℂ:=(v:ℂ)^(d^(n-i))
    have hU:u∈X := by
      refine ⟨by simp [u,norm_pow,v.2.1],?_⟩
      have he:=image_ray_lands hd (globalChart d hd) hc v.2.1 (n-i) v.2.2
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (orbitPoint d c (orbitPoint d c x i) (n-i))) at he
      rw [←orbitPoint_add,Nat.sub_add_cancel hi,hfx] at he
      exact he
    refine ⟨⟨u,hU⟩,Subtype.ext ?_⟩
    change u^(d^i)=v
    dsimp [u]
    rw [←pow_mul,←pow_add,Nat.sub_add_cancel hi,hVper]
  exact ⟨Equiv.ofBijective e ⟨hInj,hSurj⟩,fun u=>rfl⟩

/-- Actual ray cardinal q at every point of a repelling satellite
orbit, from any two genuine co-landing rays and the known exact
absolute ray period p*q. A true characteristic mark is constructed
internally; all its geometry and complete count are already verified. -/
theorem actual_satellite_orbit_phase_count {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c x p)
    (hμ:1<‖cycleMultiplier d c x p‖) {A B:ℝ}
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hAB:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k) :
    ∀j:ℕ,Nat.card (actualLandedPhases d hd c (orbitPoint d c x j))=q := by
  have hμ0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hn:0<p*q := Nat.mul_pos hp.1 (by omega)
  obtain ⟨i,hi,a,b,_,_,haB,hb1,hA',hB',hAper,hBper,hAmin,hfix,hRep,hcU,hMin,hEx,hAvoid⟩ :=
    actual_repelling_characteristic_sector hd hc hp hμ hn hA hB hAB hAP hAM
  let y:=orbitPoint d c x i
  have hy:=exact_periodic_shift hp i
  have hμy:cycleMultiplier d c y p≠0 := by dsimp [y];rwa [cycleMultiplier_periodic_shift hp.periodic]
  have hCardY:=actual_satellite_characteristic_phase_count hd hq hc hy hμy hA' hB' haB hb1 hAper hAmin hcU hMin
    (fun j t ht=>(hEx j t ht).1) (fun j t ht=>(hEx j t ht).2)
  have hpn:p≤p*q := by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
  obtain ⟨e,_⟩:=actual_landed_phases_equiv_for_orbit hd hn hc hp hμ0 hA hAP hAM (hi.le.trans hpn)
  have hCardX:= (Nat.card_congr e).trans hCardY
  intro j
  have hj:j%p<p := Nat.mod_lt _ hp.1
  obtain ⟨e',_⟩:=actual_landed_phases_equiv_for_orbit hd hn hc hp hμ0 hA hAP hAM (hj.le.trans hpn)
  rw [orbitPoint_mod_period hp.periodic j]
  exact (Nat.card_congr e').symm.trans hCardX

end GeneralMultibrot.ActualSatelliteAllPhaseCard
