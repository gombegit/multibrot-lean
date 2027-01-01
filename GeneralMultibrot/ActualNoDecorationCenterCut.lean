/-
Endpoint of a shared-contact or primitive marked radial branch:
characteristic parameter rays land at the actual limiting boundary
parameter. The neutral norm limit is sufficient; no complex multiplier
subsequence or extra parabolic-ray correspondence is assumed.
-/
module
public import GeneralMultibrot.UnboundedActualCharacteristicMinWakeFull
public import GeneralMultibrot.ActualWakeExcludesOrigin
public import GeneralMultibrot.ActualCharacteristicCenterRealization
public import GeneralMultibrot.ActualContactRadialAttachment
public import GeneralMultibrot.UnramifiedRaySwitch
public import GeneralMultibrot.ActualSatelliteClosedLimb

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualWakeRepellingGap GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.UnramifiedRaySwitch
namespace GeneralMultibrot.ActualNoDecorationCenterCut
set_option maxHeartbeats 1700000

theorem neutral_contact_radial_limit_exports_actual_wake {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {C z : ℝ→ℂ} (hC : ContinuousOn C (Ico 0 1)) (hz : ContinuousOn z (Ico 0 1))
    (hH : ∀ t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hZP : ∀ t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) p=z t)
    (hp : 0<p)
    (hRep : 1<‖cycleMultiplier d (C 0) (z 0) p‖)
    {α β : ℝ} (hα : α∈landingAngles d hd (C 0) (z 0))
    (hβ : β∈landingAngles d hd (C 0) (z 0)) (hne : phaseAngle α≠phaseAngle β)
    (hαP : (phaseAngle α)^(d^p)=phaseAngle α)
    {c₁ : ℂ} (hEnd : Tendsto C (𝓝[<] (1:ℝ)) (𝓝 c₁))
    (hCne : ∀ t∈Ico (0:ℝ) 1,C t≠c₁)
    (hμ : Tendsto (fun t=>‖cycleMultiplier d (C t) (z t) p‖) (𝓝[<] (1:ℝ)) (𝓝 1)) :
    c₁∈parabolicReturnParameters d p ∧
      ∃ n : ℕ,0<n∧n∣p∧∃ A B : ℝ,A<B∧B<A+1∧phaseAngle A≠phaseAngle B∧
        (phaseAngle A)^(d^n)=phaseAngle A ∧ (phaseAngle B)^(d^n)=phaseAngle B∧
        (∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 c₁)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 c₁) ∧
        C 0∈connectedComponentIn
          (actualClosedParameterRay E A c₁∪actualClosedParameterRay E B c₁)ᶜ
          (parameterStrip E (1,(A+B)/2)) ∧
        (let G:=actualClosedParameterRay E A c₁∪actualClosedParameterRay E B c₁
          let W:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
          W\parabolicReturnParameters d n⊆repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B))∧
        ∃ y:ℂ,ExactPeriodicPoint d (C 0) y (minimalPeriod (criticalIter d (C 0)) (z 0)) ∧
          A∈landingAngles d hd (C 0) y ∧ B∈landingAngles d hd (C 0) y ∧
          (∀j:ℕ,∀s t:ℝ,s∈landingAngles d hd (C 0) (orbitPoint d (C 0) y j)→
            t∈landingAngles d hd (C 0) (orbitPoint d (C 0) y j)→s<t→t<s+1→B-A≤t-s) ∧
          (∃ i:ℕ,y=orbitPoint d (C 0) (z 0) i) ∧
          C 0∈connectedComponentIn (ActualDynamicalSectorSeparation.actualClosedRay hd (C 0) A y∪ActualDynamicalSectorSeparation.actualClosedRay hd (C 0) B y)ᶜ
            (ActualRayStripPullback.physicalStrip hd (C 0) (1,(A+B)/2)) ∧
          (∀j:ℕ,orbitPoint d (C 0) y j∉connectedComponentIn
            (ActualDynamicalSectorSeparation.actualClosedRay hd (C 0) A y∪ActualDynamicalSectorSeparation.actualClosedRay hd (C 0) B y)ᶜ
            (ActualRayStripPullback.physicalStrip hd (C 0) (1,(A+B)/2))) := by
  have h0 : (0:ℝ)∈Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have hc : C 0∈multibrotSet d := attracting_mem_multibrotSet hd (hH 0 h0)
  have hpz : PeriodicPointOfPeriod d (C 0) (z 0) p := ⟨hp,hZP 0 h0⟩
  let g := minimalPeriod (criticalIter d (C 0)) (z 0)
  have hg : ExactPeriodicPoint d (C 0) (z 0) g := periodicPoint_minimalPeriod hpz
  have hgdiv : g∣p := (show IsPeriodicPt (criticalIter d (C 0)) p (z 0) from hpz.2).minimalPeriod_dvd
  have hRepG : 1<‖cycleMultiplier d (C 0) (z 0) g‖ := by
    by_contra! hle
    obtain ⟨k,hk⟩ := hgdiv
    rw [hk,cycleMultiplier_multiple hg.periodic,norm_pow] at hRep
    exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) hle)) hRep
  let F : ℂ→ℂ := fun w=>w^d
  have hαper : IsPeriodicPt F p (phaseAngle α) := by
    change (fun w : ℂ=>w^d)^[p] (phaseAngle α)=phaseAngle α
    rwa [iterate_phase_power]
  let n := minimalPeriod F (phaseAngle α)
  have hn : 0<n := hαper.minimalPeriod_pos hp
  have hndiv : n∣p := hαper.minimalPeriod_dvd
  have hαPn : (phaseAngle α)^(d^n)=phaseAngle α := by
    have h := Function.iterate_minimalPeriod (f:=F) (x:=phaseAngle α)
    simpa only [F,iterate_phase_power] using h
  have hαMin : ∀ k,0<k→(phaseAngle α)^(d^k)=phaseAngle α→n≤k := by
    intro k hk hP
    have hkP : IsPeriodicPt F k (phaseAngle α) := by
      change (fun w : ℂ=>w^d)^[k] (phaseAngle α)=phaseAngle α
      rwa [iterate_phase_power]
    exact Nat.le_of_dvd hk hkP.minimalPeriod_dvd
  have hndivCopy : n∣p := hndiv
  obtain ⟨k,hpk⟩ := hndivCopy
  have hk0 : k≠0 := by intro he;rw [hpk,he,mul_zero] at hp;exact Nat.lt_irrefl _ hp
  have hPhaseP (u : ℂ) (hU : u^(d^n)=u) : u^(d^p)=u := by
    rw [periodic_phase_mod hd hU p,Nat.mod_eq_zero_of_dvd hndiv,pow_zero,pow_one]
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep',hcSector,hMin,hEx,hOut⟩ :=
    actual_repelling_characteristic_sector hd hc hg hRepG hn hα hβ hne hαPn hαMin
  obtain ⟨r,hr,hrP,hrA,hrB,hcW,hW⟩ := actual_shortest_portrait_parameter_wake_general hd E hE hc
    hAB hB1 hn hA hB hAP hBP hFix hRep' hMin (fun j α hα=>(hEx j α hα).1)
  let y : ℝ→ℂ := fun t=>orbitPoint d (C t) (z t) i
  have hyC : ContinuousOn y (Ico 0 1) := (continuous_orbitPoint_joint d i).continuousOn.comp
    (hC.prodMk hz) (fun _ _=>mem_univ _)
  have hyP (t : ℝ) (ht : t∈Ico 0 1) : orbitPoint d (C t) (y t) p=y t := by
    dsimp [y]
    rw [← orbitPoint_add,add_comm p i,orbitPoint_add,hZP t ht]
  have hLR := actual_two_rays_continue_along_hyperbolic_radial_path hd E hE hC hyC hH hyP
    (norm_phaseAngle A) (norm_phaseAngle B) hp (hPhaseP _ hAP) (hPhaseP _ hBP) hA hB
  let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let W := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let H := connectedComponentIn (hyperbolicLocus d) (C 0)
  have hCImg : IsPreconnected (C '' Ico 0 1) := isPreconnected_Ico.image C hC
  have hCsub : C '' Ico 0 1⊆hyperbolicLocus d := by rintro _ ⟨t,ht,rfl⟩;exact hH t ht
  have hCH (t : ℝ) (ht : t∈Ico 0 1) : C t∈H :=
    hCImg.subset_connectedComponentIn (mem_image_of_mem C h0) hCsub (mem_image_of_mem C ht)
  have hHW := actual_hyperbolic_component_inside_wake hd E (hH 0 h0) hrP hrA hrB hcW
  have hCW (t : ℝ) (ht : t∈Ico 0 1) : C t∈W := (hHW (hCH t ht)).1
  have hEv : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t∈Ico 0 1 := Ico_mem_nhdsLT zero_lt_one
  have hCWend : ∀ᶠ t in 𝓝[<] (1:ℝ),C t∈W := hEv.mono fun t ht=>hCW t ht
  have hLine : CutTopology.Line (multibrotSet d) G r := by
    dsimp [G]
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact ParameterRaysCore.actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA hrB
  have hWo : IsOpen W := hLine.1.isOpen_compl.connectedComponentIn
  have hcCl : c₁∈closure W := mem_closure_of_tendsto hEnd hCWend
  have hcM : c₁∈multibrotSet d := (isClosed_multibrotSet d).mem_of_tendsto hEnd
    (hEv.mono fun t ht=>attracting_mem_multibrotSet hd (hH t ht))
  have hcNo : c₁∉W := by
    intro hc₁W
    obtain ⟨δ,hδ,K,hK,hGap⟩ := actual_wake_uniform_repelling_gap hd E hE (norm_phaseAngle A) hn hAP hWo hW hc₁W
    have hev : ∀ᶠ t in 𝓝[<] (1:ℝ),K≤‖cycleMultiplier d (C t) (z t) p‖ := by
      filter_upwards [hEv,hEnd.eventually (ball_mem_nhds c₁ hδ)] with t ht htnear
      have hL := (hLR t ht).1
      have htM : C t∈multibrotSet d := attracting_mem_multibrotSet hd (hH t ht)
      have hL' : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (C t) (phaseAngle A) n)
        (𝓝[>] 0) (𝓝 (y t)) := by
        apply hL.congr'
        exact Eventually.of_forall fun s=>by rw [actualPeriodicRay,dite_eq_left htM]
      have hG := hGap (C t) htnear (hCne t ht) (y t) hL'
      have hImage := image_ray_lands hd (globalChart d hd) htM (norm_phaseAngle A) n hL
      rw [hAP] at hImage
      have hyN : orbitPoint d (C t) (y t) n=y t := tendsto_nhds_unique hImage hL
      have hShift : cycleMultiplier d (C t) (y t) p=cycleMultiplier d (C t) (z t) p :=
        cycleMultiplier_periodic_shift ⟨hp,hZP t ht⟩ i
      have hPow : cycleMultiplier d (C t) (z t) p=(cycleMultiplier d (C t) (y t) n)^k := by
        rw [← hShift,hpk,cycleMultiplier_multiple ⟨hn,hyN⟩]
      calc K≤‖cycleMultiplier d (C t) (y t) n‖ := hG.le
        _≤‖cycleMultiplier d (C t) (y t) n‖^k := le_self_pow₀ (by linarith) hk0
        _=‖cycleMultiplier d (C t) (z t) p‖ := by rw [hPow,norm_pow]
    have hContr := ge_of_tendsto hμ hev
    linarith
  have hcG : c₁∈G := (CutTopology.closure_comp hLine.1 _ hcCl).resolve_left hcNo
  have hcEq : c₁=r := by
    have hh : c₁∈({r}:Set ℂ) := by rw [← hLine.2];exact ⟨hcM,hcG⟩
    exact hh
  have hABph : phaseAngle A≠phaseAngle B := by
    intro he
    obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 he
    have hk0 : (k:ℝ)<0 := by linarith
    have hk1 : (-1:ℝ)<k := by linarith
    have hk0' : k<0 := by exact_mod_cast hk0
    have hk1' : -1<k := by exact_mod_cast hk1
    omega
  have hrPP : r∈parabolicReturnParameters d p := by
    obtain ⟨b,hb,hM⟩ := hrP
    have hbP : PeriodicPointOfPeriod d r b p := ⟨hp,by
      rw [hpk]
      simpa only [orbitPoint,Function.iterate_mul] using
        Function.iterate_fixed (show (criticalIter d r)^[n] b=b from hb.2) k⟩
    refine ⟨b,hbP,?_⟩
    rw [hpk,cycleMultiplier_multiple hb,hM,one_pow]
  exact ⟨hcEq.symm ▸ hrPP,n,hn,hndiv,A,B,hAB,hB1,hABph,hAP,hBP,hAM,hcEq.symm ▸ hrA,hcEq.symm ▸ hrB,hcEq.symm ▸ hcW,hcEq.symm ▸ hW,orbitPoint d (C 0) (z 0) i,ActualShortestPortraitSector.exact_periodic_shift hg i,hA,hB,hMin,⟨i,rfl⟩,hcSector,hOut⟩

open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualCenterRayWitness GeneralMultibrot.ActualWakeExcludesOrigin
open GeneralMultibrot.ActualSatelliteClosedLimb

/-- Every actual period-p center, p≥2, furnishes a physical cut
whose two periodic ray periods divide p, whose wake contains
the same center, and excludes zero. In particular this cut is
part of the genuine low-period forbidden set, not an extra
chosen abstract separator. -/
theorem actual_center_low_cut {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:IsCenter d a p):
    ∃r A B, r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
      r∈parabolicReturnParameters d p∧A<B∧B<A+1∧
      (phaseAngle A)^(d^p)=phaseAngle A∧(phaseAngle B)^(d^p)=phaseAngle B∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r)∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r)∧
      a∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (0:ℂ)∉Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
  obtain ⟨w,hwF,hwP,hwR,α,β,hα,hβ,hne,hAP⟩:=actual_center_multiray_mark hd ha hp
  obtain ⟨r,hr,hrP,C,Z,hC0,hZ0,hC,hZ,hHyp,hFix,hEnd,hNe,hNorm⟩:=
    actual_center_boundary_mark_radial_path hd ha hp hwF hwP hwR
  have hRep:1<‖cycleMultiplier d (C 0) (Z 0) p‖:=by rw[hC0,hZ0];exact hwR
  have hAL:α∈landingAngles d hd (C 0) (Z 0):=by rw[hC0,hZ0];exact hα
  have hBL:β∈landingAngles d hd (C 0) (Z 0):=by rw[hC0,hZ0];exact hβ
  obtain ⟨hPar,m,hm,hmd,A,B,hAB,hB1,hDiff,hAP,hBP,hAM,hA,hB,hInside,hW,_⟩:=
    neutral_contact_radial_limit_exports_actual_wake hd E hE hC hZ hHyp hFix (by omega) hRep hAL hBL hne hAP hEnd hNe hNorm
  have hPow (u:ℂ)(hP:u^(d^m)=u):u^(d^p)=u:=by
    rw[periodic_phase_mod hd hP p,Nat.mod_eq_zero_of_dvd hmd,pow_zero,pow_one]
  refine ⟨r,A,B,hr,hPar,hAB,hB1,hPow _ hAP,hPow _ hBP,hA,hB,?_,?_⟩
  · exact hC0 ▸ hInside
  · exact actual_shortest_portrait_parameter_wake_excludes_zero hd E hAB hB1 hm hW

end GeneralMultibrot.ActualNoDecorationCenterCut
