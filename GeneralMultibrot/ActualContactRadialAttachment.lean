/-
Endpoint of a shared-contact or primitive marked radial branch:
characteristic parameter rays land at the actual limiting boundary
parameter. The neutral norm limit is sufficient; no complex multiplier
subsequence or extra parabolic-ray correspondence is assumed.
-/
module
public import GeneralMultibrot.ActualPrimitiveRadialAttachment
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
namespace GeneralMultibrot.ActualContactRadialAttachment
set_option maxHeartbeats 1700000

/-- The actual shared or primitive divider can move continuously along its genuine
selected radial hyperbolic branch. If its return multiplier norm tends
to one, the common characteristic parameter-ray landing is exactly the
physical parameter endpoint. The input path construction is explicit. -/
theorem neutral_contact_radial_limit_has_characteristic_pair {d p : ℕ} (hd : 2≤d)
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
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 c₁) := by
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
  exact ⟨hcEq.symm ▸ hrPP,n,hn,hndiv,A,B,hAB,hB1,hABph,hAP,hBP,hAM,hcEq.symm ▸ hrA,hcEq.symm ▸ hrB⟩
/-- The exact witness shape required by the finite periodic-ray census,
valid for any genuine continuous hyperbolic boundary mark path. -/
theorem neutral_contact_radial_limit_has_two_periodic_rays {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {C z : ℝ→ℂ} (hC : ContinuousOn C (Ico 0 1)) (hz : ContinuousOn z (Ico 0 1))
    (hH : ∀ t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hZP : ∀ t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) p=z t)
    (hp : 0<p) (hRep : 1<‖cycleMultiplier d (C 0) (z 0) p‖)
    {α β : ℝ} (hα : α∈landingAngles d hd (C 0) (z 0))
    (hβ : β∈landingAngles d hd (C 0) (z 0)) (hne : phaseAngle α≠phaseAngle β)
    (hαP : (phaseAngle α)^(d^p)=phaseAngle α)
    {c₁ : ℂ} (hEnd : Tendsto C (𝓝[<] (1:ℝ)) (𝓝 c₁))
    (hCne : ∀ t∈Ico (0:ℝ) 1,C t≠c₁)
    (hμ : Tendsto (fun t=>‖cycleMultiplier d (C t) (z t) p‖) (𝓝[<] (1:ℝ)) (𝓝 1)) :
    (∃ b,PeriodicPointOfPeriod d c₁ b p ∧ cycleMultiplier d c₁ b p=1) ∧
      ∃ u v,u≠v ∧ PeriodicLanded E c₁ u ∧ PeriodicLanded E c₁ v := by
  obtain ⟨hPar,n,hn,hndiv,A,B,_,_,hABph,hAP,hBP,_,hA,hB⟩ :=
    neutral_contact_radial_limit_has_characteristic_pair hd E hE hC hz hH hZP hp hRep hα hβ hne hαP hEnd hCne hμ
  exact ⟨hPar,phaseAngle A,phaseAngle B,hABph,⟨norm_phaseAngle A,⟨n,hn,hAP⟩,hA⟩,
    ⟨norm_phaseAngle B,⟨n,hn,hBP⟩,hB⟩⟩
end GeneralMultibrot.ActualContactRadialAttachment
