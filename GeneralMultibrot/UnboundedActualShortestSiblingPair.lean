/-
Endpoint of a shared-contact or primitive marked radial branch:
characteristic parameter rays land at the actual limiting boundary
parameter. The neutral norm limit is sufficient; no complex multiplier
subsequence or extra parabolic-ray correspondence is assumed.
-/
module
public import GeneralMultibrot.ActualSatelliteCenterWakeRecord
public import GeneralMultibrot.ActualContactRadialAttachment
public import GeneralMultibrot.UnramifiedRaySwitch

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
namespace GeneralMultibrot.UnboundedActualShortestSiblingPair
set_option maxHeartbeats 1700000

theorem neutral_contact_radial_limit_shortest_wake {d p : ℕ} (hd : 2≤d)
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
        (∀ m : ℤ,(d:ℝ)^(p-1)*B-(d:ℝ)^(p-1)*A≠m→B-A≤|(d:ℝ)^(p-1)*B-(d:ℝ)^(p-1)*A-m|) := by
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
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep',_,hMin,hEx,_⟩ :=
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
  have hShort : ∀ m : ℤ,(d:ℝ)^(p-1)*B-(d:ℝ)^(p-1)*A≠m→B-A≤|(d:ℝ)^(p-1)*B-(d:ℝ)^(p-1)*A-m| := by
    intro m hm
    let a := (d:ℝ)^(p-1)*A
    let b := (d:ℝ)^(p-1)*B-m
    have ha := ActualShortestPortraitSector.phase_lands_iterate hd hc hA (p-1)
    have hb : b∈landingAngles d hd (C 0) (orbitPoint d (C 0) (orbitPoint d (C 0) (z 0) i) (p-1)) := by
      have h := landingAngles_add_int (ActualShortestPortraitSector.phase_lands_iterate hd hc hB (p-1)) (-m)
      simpa [b,sub_eq_add_neg] using h
    have ha' : a∈landingAngles d hd (C 0) (orbitPoint d (C 0) (orbitPoint d (C 0) (z 0) i) (p-1)) := ha
    have hab : a≠b := by
      intro he
      apply hm
      dsimp [a,b] at he;linarith
    have he : b-a=(d:ℝ)^(p-1)*B-(d:ℝ)^(p-1)*A-m := by dsimp [a,b];ring
    rw [←he]
    by_cases hl : |b-a|<1
    · rcases lt_or_gt_of_ne hab with h|h
      · rw [abs_of_pos (sub_pos.2 h)] at hl ⊢
        exact hMin (p-1) a b ha' hb h (by linarith)
      · rw [abs_of_neg (sub_neg.2 h)] at hl ⊢
        have h' := hMin (p-1) b a hb ha' h (by linarith)
        linarith
    · exact (show B-A≤1 by linarith).trans (le_of_not_gt hl)
  exact ⟨hcEq.symm ▸ hrPP,n,hn,hndiv,A,B,hAB,hB1,hABph,hAP,hBP,hAM,hcEq.symm ▸ hrA,hcEq.symm ▸ hrB,hcEq.symm ▸ hcW,hShort⟩


open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualSatelliteNoSecondChildLimit
theorem actual_satellite_center_shortest_wake {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ} (hc:IsCenter d c (p*k))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k) :
    ∃ A B:ℝ,A<B ∧ B<A+1 ∧
      (phaseAngle A)^(d^(p*k))=phaseAngle A ∧ (phaseAngle B)^(d^(p*k))=phaseAngle B ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r) ∧
      c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)) ∧
      (∀ m : ℤ,(d:ℝ)^(p*k-1)*B-(d:ℝ)^(p*k-1)*A≠m→B-A≤|(d:ℝ)^(p*k-1)*B-(d:ℝ)^(p*k-1)*A-m|) := by
  have hp := hb.1
  have hN : 2≤p*k := by nlinarith
  obtain ⟨x,hx⟩ := actual_satellite_center_has_contact hd hk E hE hc hr hb hPrim
  let y := criticalIter d c x
  have hy : y∈phaseContacts d c (p*k) 1 :=
    (phase_contacts_step_bijective hd hc 0).mapsTo hx
  obtain ⟨hyFr,hyFix,hyRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩ :=
    actual_shared_center_boundary_rays hd hc hN hy
  obtain ⟨r',hr'Closure,hr'P,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩ :=
    actual_center_boundary_mark_radial_path hd hc hN hyFr hyFix hyRep
  have hRep : 1<‖cycleMultiplier d (C 0) (z 0) (p*k)‖ := by rw [hC0,hz0];exact hyRep
  have hα : α∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hA
  have hβ : β∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hB
  obtain ⟨hPar,n,hn,hndiv,A,B,hAB',hB1',hABph,hAP',hBP',_,hLA,hLB,hWake,hShort⟩ :=
    neutral_contact_radial_limit_shortest_wake hd E hE hC hz hH hZP (by omega:0<p*k)
      hRep hα hβ hne hAP hEnd hCne hμ
  have hbN : PeriodicPointOfPeriod d r b (p*k) := ⟨by omega,
    (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const k⟩
  have hbμ : cycleMultiplier d r b (p*k)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hrR := satellite_parabolic_has_two_parameter_rays hd hk E hE hb hPrim
  have he : r'=r := actual_two_ray_boundary_unique hd (by omega:0<p*k) E hE hc (by omega:1<p*k)
    hr'Closure hr hPar ⟨b,hbN,hbμ⟩
      ⟨phaseAngle A,phaseAngle B,hABph,⟨norm_phaseAngle A,⟨n,hn,hAP'⟩,hLA⟩,
        ⟨norm_phaseAngle B,⟨n,hn,hBP'⟩,hLB⟩⟩ hrR
  have hPhaseP (u : ℂ) (hU : u^(d^n)=u) : u^(d^(p*k))=u := by
    rw [periodic_phase_mod hd hU (p*k),Nat.mod_eq_zero_of_dvd hndiv,pow_zero,pow_one]
  rw [hC0,he] at hWake
  exact ⟨A,B,hAB',hB1',hPhaseP _ hAP',hPhaseP _ hBP',he ▸ hLA,he ▸ hLB,hWake,hShort⟩

open GeneralMultibrot.ActualSatelliteCenterWakeRecord GeneralMultibrot.ActualSatelliteParRecord
open GeneralMultibrot.ActualParamRayExterior GeneralMultibrot.ParamRays
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option linter.concreteInstances false

theorem actual_named_satellite_shortest_par_wk {C Λ:ℝ} (X:Full C Λ)
    {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ) (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {p k:ℕ} (hk:2≤k) (hn:X.n=p*k) {c b:ℂ}
    (H:HyperbolicMultiplierChart Deg.d (p*k) c)
    (hr:X.Y.ψ 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hb:ExactPeriodicPoint Deg.d (X.Y.ψ 1) b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) b p) k)
    (hInj:InjOn X.Y.ψ (ball 1 (Real.exp Λ)))
    (hCont:ContinuousOn X.Y.ψ (ball 0 1))
    (hImage:X.Y.ψ '' ball 0 1⊆H.ψ '' ball 0 1)
    (hZero:X.Y.ψ 0=H.ψ 0) :
    ∃ A B:ℝ,Par X Φ A B ∧ Wk X Φ A B H.center ∧
      (∀ m : ℤ,(Deg.d:ℝ)^(X.n-1)*B-(Deg.d:ℝ)^(X.n-1)*A≠m→B-A≤|(Deg.d:ℝ)^(X.n-1)*B-(Deg.d:ℝ)^(X.n-1)*A-m|) := by
  have hCenterComp := connectedComponentIn_eq H.center_mem
  have hr' : X.Y.ψ 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) H.center) := by
    rwa [←hCenterComp]
  obtain ⟨A,B,hAB,hB1,hAP,hBP,hLA,hLB,hInside,hShort⟩ :=
    actual_satellite_center_shortest_wake Deg.hd hk E hE H.center_exact hr' hb hPrim
  have hP := actual_par_for_lift_pair X P E hE hk hn hb hPrim hInj hAB hB1 hAP hBP hLA hLB
  have hHyper : X.Y.ψ '' ball 0 1⊆hyperbolicLocus Deg.d := by
    intro x hx
    obtain ⟨ζ,hζ,rfl⟩ := hImage hx
    exact connectedComponentIn_subset _ _ (H.ψ_maps hζ)
  have hSub : X.Y.ψ '' ball 0 1⊆multibrotSet Deg.d :=
    fun x hx=>attracting_mem_multibrotSet Deg.hd (hHyper hx)
  have hMem : H.center∈X.Y.ψ '' ball 0 1 :=
    ⟨0,mem_ball_self one_pos,hZero.trans H.ψ_zero⟩
  have hbN : PeriodicPointOfPeriod Deg.d (X.Y.ψ 1) b (p*k) := ⟨Nat.mul_pos hb.1 (by omega),
    (show IsPeriodicPt (criticalIter Deg.d (X.Y.ψ 1)) p b from hb.periodic.2).mul_const k⟩
  have hbμ : cycleMultiplier Deg.d (X.Y.ψ 1) b (p*k)=1 := by
    rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hRoot : X.Y.ψ 1∉X.Y.ψ '' ball 0 1 := by
    intro hx
    exact hyperbolic_not_parabolicReturn Deg.hd (hHyper hx) ⟨b,hbN,hbμ⟩
  exact ⟨A,B,hP,actual_wake_record_from_physical_center hP E hE hCont hSub hMem hRoot hInside,by simpa [hn] using hShort⟩

end GeneralMultibrot.UnboundedActualShortestSiblingPair
