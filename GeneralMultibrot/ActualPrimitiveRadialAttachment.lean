/-
Endpoint of the marked primitive radial branch: exact period-p
characteristic parameter rays land at the actual limiting boundary
parameter. The neutral norm limit is sufficient; no complex multiplier
subsequence or extra parabolic-ray correspondence is assumed.
-/
module
public import GeneralMultibrot.ActualWakeHyperbolicSupport
public import GeneralMultibrot.CenterPrimitiveRayDivider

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
open GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.ActualPrimitiveRadialAttachment
set_option maxHeartbeats 1700000

/-- The actual primitive divider can move continuously along its genuine
selected radial hyperbolic branch. If its return multiplier norm tends
to one, the common characteristic parameter-ray landing is exactly the
physical parameter endpoint. The input path construction is explicit. -/
theorem neutral_divider_radial_limit_has_characteristic_pair {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {C z : ℝ→ℂ} (hC : ContinuousOn C (Ico 0 1)) (hz : ContinuousOn z (Ico 0 1))
    (hH : ∀ t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hZP : ∀ t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) p=z t)
    (hp : ExactPeriodicPoint d (C 0) (z 0) p)
    (hRep : 1<‖cycleMultiplier d (C 0) (z 0) p‖)
    {α β : ℝ} (hα : α∈landingAngles d hd (C 0) (z 0))
    (hβ : β∈landingAngles d hd (C 0) (z 0)) (hne : phaseAngle α≠phaseAngle β)
    (hαP : (phaseAngle α)^(d^p)=phaseAngle α)
    (hαMin : ∀ k,0<k→(phaseAngle α)^(d^k)=phaseAngle α→p≤k)
    {c₁ : ℂ} (hEnd : Tendsto C (𝓝[<] (1:ℝ)) (𝓝 c₁))
    (hCne : ∀ t∈Ico (0:ℝ) 1,C t≠c₁)
    (hμ : Tendsto (fun t=>‖cycleMultiplier d (C t) (z t) p‖) (𝓝[<] (1:ℝ)) (𝓝 1)) :
    c₁∈parabolicReturnParameters d p ∧
      ∃ A B : ℝ,A<B∧B<A+1∧phaseAngle A≠phaseAngle B∧
        (phaseAngle A)^(d^p)=phaseAngle A ∧ (phaseAngle B)^(d^p)=phaseAngle B∧
        (∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 c₁)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 c₁) := by
  have h0 : (0:ℝ)∈Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have hc : C 0∈multibrotSet d := attracting_mem_multibrotSet hd (hH 0 h0)
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep',_,hMin,hEx,_⟩ :=
    actual_repelling_characteristic_sector hd hc hp hRep hp.1 hα hβ hne hαP hαMin
  obtain ⟨r,hr,hrP,hrA,hrB,hcW,hW⟩ := actual_shortest_portrait_parameter_wake_general hd E hE hc
    hAB hB1 hp.1 hA hB hAP hBP hFix hRep' hMin (fun j α hα=>(hEx j α hα).1)
  let y : ℝ→ℂ := fun t=>orbitPoint d (C t) (z t) i
  have hyC : ContinuousOn y (Ico 0 1) := (continuous_orbitPoint_joint d i).continuousOn.comp
    (hC.prodMk hz) (fun _ _=>mem_univ _)
  have hyP (t : ℝ) (ht : t∈Ico 0 1) : orbitPoint d (C t) (y t) p=y t := by
    dsimp [y]
    rw [← orbitPoint_add,add_comm p i,orbitPoint_add,hZP t ht]
  have hLR := actual_two_rays_continue_along_hyperbolic_radial_path hd E hE hC hyC hH hyP
    (norm_phaseAngle A) (norm_phaseAngle B) hp.1 hAP hBP hA hB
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
    obtain ⟨δ,hδ,K,hK,hGap⟩ := actual_wake_uniform_repelling_gap hd E hE (norm_phaseAngle A) hp.1 hAP hWo hW hc₁W
    have hev : ∀ᶠ t in 𝓝[<] (1:ℝ),K≤‖cycleMultiplier d (C t) (z t) p‖ := by
      filter_upwards [hEv,hEnd.eventually (ball_mem_nhds c₁ hδ)] with t ht htnear
      have hL := (hLR t ht).1
      have htM : C t∈multibrotSet d := attracting_mem_multibrotSet hd (hH t ht)
      have hL' : Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (C t) (phaseAngle A) p)
        (𝓝[>] 0) (𝓝 (y t)) := by
        apply hL.congr'
        exact Eventually.of_forall fun s=>by rw [actualPeriodicRay,dite_eq_left htM]
      have hG := hGap (C t) htnear (hCne t ht) (y t) hL'
      change K<‖cycleMultiplier d (C t) (orbitPoint d (C t) (z t) i) p‖ at hG
      rw [cycleMultiplier_periodic_shift ⟨hp.1,hZP t ht⟩ i] at hG
      exact hG.le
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
  exact ⟨hcEq.symm ▸ hrP,A,B,hAB,hB1,hABph,hAP,hBP,hAM,hcEq.symm ▸ hrA,hcEq.symm ▸ hrB⟩
end GeneralMultibrot.ActualPrimitiveRadialAttachment
