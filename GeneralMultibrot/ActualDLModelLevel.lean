/-
True normalized satellite level directly from its actual fixed
portrait and critical-value recurrence. This is the ordinary model
counterpart of ActualDLStageGeometry; no parameter Stage on the
normalized model is assumed.
-/
module
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.ActualDLFixedPhaseGapTransport
public import GeneralMultibrot.ActualMarkedReturnPhaseSeparation
public import GeneralMultibrot.ActualCharacteristicValueRecurrence
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualLittleConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLFixedPhaseGapTransport
open GeneralMultibrot.ActualMarkedReturnPhaseSeparation GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLModelLevel
set_option maxHeartbeats 2300000

theorem actual_DL_normalized_model_level {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈multibrotSet d)(hFix:criticalIter d c y=y)
    (hRep:1<‖cycleMultiplier d c y 1‖)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈inside hd c y A B)
    (hRegular:∀k:ℕ,(criticalIter d c)^[k] c≠y):
    ∃ L:LittleReturn d c q,
      L.U=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' L.V) 0 ∧
      IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀k:ℕ,0 < k→k<q→(criticalIter d c)^[k] z≠0)∧
      (0:ℂ)∈littleFill L∧
      Nonempty (Level (n:=q) hd c y A B (criticalIter d c ''littleFill L)):=by
  classical
  let f:=criticalIter d c
  let V:=sectorBelow hd c A B 1 y
  have hq0:0<q:=by omega
  have hcS:c∈inside hd c y A B:=by simpa using hOrb 0
  obtain ⟨hCon,hOW⟩:=actual_value_recurrence_in_marked_narrow_component hd hq hc hFix hRep one_pos hG hB1 hAP hAM hOrb
  have hAll(j:ℕ):orbitPoint d c y j=y:=Function.iterate_fixed hFix j
  have hFixQ:orbitPoint d c y q=y:=hAll q
  have hRepQ:1<‖cycleMultiplier d c y q‖:=by
    have hp:PeriodicPointOfPeriod d c y 1:=⟨one_pos,hAll 1⟩
    have hPow:=cycleMultiplier_multiple hp q
    rw[Nat.one_mul] at hPow
    rw[hPow,norm_pow]
    exact one_lt_pow₀ hRep hq0.ne'
  have hEx(j:ℕ)(θ:ℝ)(hθ:θ∈landingAngles d hd c (orbitPoint d c y j)):θ∉Ioo A B:=by
    rw[hAll j] at hθ
    exact hG.2.2.2.2 θ hθ
  have hAvoid(j:ℕ)(θ:ℝ)(hθ:θ∈landingAngles d hd c (orbitPoint d c y j)):
      Disjoint (actualClosedRay hd c θ (orbitPoint d c y j)) (inside hd c y A B):=by
    rw[hAll j] at hθ ⊢
    exact disjoint_left.2 (fun z hz hz' =>disjoint_left.1 (complete_star_avoids_adjacent_sector hd hc hG hB1)
      (ray_sub_star hd hθ hz) hz')
  obtain ⟨L,hLU,hVc,hVb,hVf,hSkip,h0,hyK,hcK,hKC,hNC,hCl,hFull,hSurv,hSep,hLower⟩:=
    actual_marked_return_separated_phases hd hq0 hc hG.2.2.1 hB1 one_pos hG.1 hG.2.1 hAP hAM
      hFixQ hRepQ hcS hEx hAvoid hCon (fun j=>subset_closure (hOW j))
  let K:=f ''littleFill L
  have hKK:K⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    change z∈f ⁻¹' filledJuliaSet d c
    rw[preimage_filledJuliaSet hd]
    exact littleCycle_subset_filled hq0 L (mem_littleCycle.2 ⟨0,hq0,z,hz,by simp⟩)
  have hInv:MapsTo (f^[q]) K K:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[show f^[q] (f z)=f (f^[q] z) by rw[←iterate_succ_apply,iterate_succ_apply']]
    exact mem_image_of_mem _ (littleFill_return_invariant L hz)
  have hFyc:f^[q] c∈V:=by
    refine ⟨?_,?_⟩
    · change f^[q] c∈inside hd c y A B;simpa only [iterate_one] using hOrb 1
    · change greenPotential d c (f^[q] c)<1
      rw[greenPotential_zero_of_mem_filled hd (hKK (hInv hcK))]
      norm_num
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hVo:IsOpen V:=(hLine.1.isOpen_compl.connectedComponentIn).inter
    (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hVbd:Bornology.IsBounded V:=(isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc).isBounded.subset
    (fun w hw=>⟨greenPotential_nonneg d hd c w,hw.2.le⟩)
  let W:Fin q→Set ℂ:=fun i=>connectedComponentIn ((f^[q-i.val])⁻¹' V) (f^[i.val] c)
  let i₀:Fin q:=⟨0,hq0⟩
  have hW0:W i₀=connectedComponentIn ((f^[q])⁻¹' V) c:=by simp[W,i₀]
  have hcV:c∈V:=⟨hcS,by change greenPotential d c c<1;rw[greenPotential_zero_of_mem_filled hd (hKK hcK)];norm_num⟩
  have hPick:∀i:Fin q,∃M:MarkedStrip hd c (q-i.val) y A B 1 (f^[i.val] '' K) (W i),
      ∃j:Fin d,M.x j=f^[i.val] y:=by
    intro i
    have hReg:y∉criticalValueSet d c (q-i.val):=by
      apply not_mem_criticalValueSet_iff.2
      intro k hk _ he
      apply hRegular (k-1)
      have e:criticalOrbit d c k=f^[k-1] c:=by
        change f^[k] 0=f^[k-1] c
        calc
          f^[k] 0=f^[(k-1)+1] 0:=by congr 1;omega
          _=f^[k-1] (f 0):=iterate_succ_apply _ _ _
          _=f^[k-1] c:=congrArg (f^[k-1]) (criticalIter_zero (by omega:0<d) c)
      rw[←e];exact he.symm
    have haC:f^[i.val] c∈f^[i.val+1] '' littleFill L:=by
      obtain ⟨w,hw,he⟩:=hcK
      exact ⟨w,hw,by rw[iterate_succ_apply];exact congrArg (f^[i.val]) he⟩
    have ha:f^[q-i.val] (f^[i.val] c)∈V:=by
      rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le]
      exact hFyc
    have he:(criticalIter d c)^[i.val+1] '' littleFill L=f^[i.val] '' K:=by
      change f^[i.val+1] ''littleFill L=f^[i.val] ''K
      rw[iterate_succ,image_comp]
    rw[←he]
    exact actual_complete_child_raw_strip hd hq0 i.isLt hc L hLU hVc hVb hVf hSkip h0 hyK hNC
      hG.2.2.1 hB1 one_pos hG.1 hG.2.1 hAP hAM hFixQ hRepQ hEx hAvoid hReg hcV haC ha
  choose M hM using hPick
  have hNoOther:=actual_fixed_model_nonvalue hd hq hc hFix hRep hG hB1 hcS hAM hKK hCl
  have hNe:(K\{y}).Nonempty:=⟨c,hcK,by simpa using hRegular 0⟩
  refine ⟨L,hLU,hVc,hVb,hVf,hSkip,h0,⟨⟨hq0,W,M,?_,fun _=>rfl,hG,hB1,hAvoid,hCl,hInv,hKK,hcK,?_,?_,hNoOther,hRegular,hyK,hNe⟩⟩⟩
  · intro i
    rw[hW0]
    exact phase_image_component hd c i.isLt.le hVo hVbd hFyc
  · change K={z:ℂ|∀j:ℕ,((f^[q])^[j]) z∈closure (W i₀)};rw[hW0];exact hSurv
  · simpa only [i₀,iterate_zero,id_eq] using hM i₀

end GeneralMultibrot.ActualDLModelLevel
