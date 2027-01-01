/-
Private general-degree Multibrot. AL6.5: every complete old gate
contains a complete gate of the actual marked partial-preimage cell.
The same-center branch uses actual one-gate sector geometry; the
distinct-center branch uses true no-bypass via d closed excluded
pieces. A genuine positive source point is obtained from proper
surjectivity, not assumed.
-/
module
public import GeneralMultibrot.ActualPartialGateInterval
public import GeneralMultibrot.ActualOldGateCount
public import GeneralMultibrot.ActualLittleConnected

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOldGateCount GeneralMultibrot.ActualGateDistinctCenters
open GeneralMultibrot.ActualGateRawIntersection GeneralMultibrot.ActualPartialGateInterval
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualGlobalGateExhaustion GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
noncomputable section
namespace GeneralMultibrot.ActualALGatePersistence
set_option maxHeartbeats 2500000

/-- Every actual nonempty raw partial source contains positive
exterior material, by proper surjectivity onto its true target
sector. -/
theorem actual_raw_source_positive_exterior {d m:ℕ} (hd:2≤d) {c y a:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hAB:A<B) (hB1:B<A+1) (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    {C W:Set ℂ} (M:MarkedStrip hd c m y A B H C W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H y) a)
    (hCne:C.Nonempty) :
    ∃ t>0, t<H/(d:ℝ)^m∧∃θ,physicalStrip hd c (t,θ)∈W := by
  let f:=criticalIter d c
  let V:=sectorBelow hd c A B H y
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hUo,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hVo:IsOpen V:=hUo.inter (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hVb:Bornology.IsBounded V:=(isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).isBounded.subset
    (fun z hz=>⟨greenPotential_nonneg d hd c z,hz.2.le⟩)
  have hVc:IsPreconnected V:=actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  have hWne:W.Nonempty:=Set.Nonempty.of_closure (hCne.mono M.filled_capture)
  have ha:f^[m] a∈V:=by
    rw [hW] at hWne
    change a∈((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H y
    exact connectedComponentIn_nonempty_iff.1 hWne
  have hImg:f^[m] '' W=V:=by
    rw [hW,phase_image_component hd c (le_refl m) hVo hVb ha,Nat.sub_self,iterate_zero,preimage_id]
    exact subset_antisymm (connectedComponentIn_subset _ _) (hVc.subset_connectedComponentIn ha subset_rfl)
  let w:=physicalStrip hd c (H/2,(A+B)/2)
  have hwV:w∈V:=by
    refine ⟨hEU ⟨(H/2,(A+B)/2),⟨half_pos hH,by constructor <;> linarith⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (H/2,(A+B)/2))<H
    rw [physicalStrip_green hd hc (half_pos hH)];exact half_lt_self hH
  obtain ⟨z,hz,he⟩:w∈f^[m] '' W:=hImg.symm ▸ hwV
  have hzNon:z∉filledJuliaSet d c:=by
    intro h
    have hi:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    have hF:=greenPotential_zero_of_mem_filled hd ((hi.iterate m) h)
    rw [he] at hF
    change greenPotential d c (physicalStrip hd c (H/2,(A+B)/2))=0 at hF
    rw [physicalStrip_green hd hc (half_pos hH)] at hF
    linarith
  obtain ⟨⟨t,θ⟩,ht,_,hEq⟩:=physicalStrip_onto hd hc (greenPotential_pos_of_not_mem_filled hd hzNon)
  have htH:t<H/(d:ℝ)^m:=by
    rw [M.exact_source] at hz
    have e:=hz.1
    rw [←hEq] at e
    change greenPotential d c (physicalStrip hd c (t,θ))<H/(d:ℝ)^m at e
    rw [physicalStrip_green hd hc ht] at e
    exact e
  exact ⟨t,ht,htH,θ,hEq.symm ▸ hz⟩

/-- Actual centers of the two old gate endpoints are adjacent to the
old host, hence the verified no-bypass theorem applies. -/
theorem actual_gate_landing_endpoint_adjacent {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hRep:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {H:ℝ} (hH:0<H) (ha:a∉truncatedCuts d hd c X H)
    (g:↥(gatePairs hd c X (cell d hd c X H a) H))
    {θ:ℝ} (hθ:θ∈oldAngles hd c X) (hθgate:θ∈Icc g.1.1 g.1.2) :
    ∃x∈X∩frontier (cell d hd c X H a),θ∈landingAngles d hd c x := by
  obtain ⟨x,hx,hPh⟩:=mem_iUnion₂.1 hθ
  have hL:θ∈landingAngles d hd c x:=hPh.2
  have hΩo: IsOpen (cell d hd c X H a):=(cell_properties hd hc hX hRep hH ha).1
  have hNo:Disjoint (actualClosedRay hd c θ x) (cell d hd c X H a):=by
    refine disjoint_left.2 ?_
    intro z hz hΩ
    exact connectedComponentIn_subset _ _ hΩ (Or.inl (mem_iUnion₂.2 ⟨x,hx,ray_sub_star hd hL hz⟩))
  have hArm:=actual_gate_endpoint_arm_in_frontier hd hc hΩo g.2.2.1.2.2.1 hH hθgate hL hNo g.2.2.2.2
  have hxFr:x∈frontier (cell d hd c X H a):=hArm ⟨0,⟨le_rfl,hH.le⟩,by simp [completedRay,extendLanding]⟩
  exact ⟨x,⟨hx,hxFr⟩,hL⟩

/-- The complete gate-subset result for any actual marked partial
source. Every old gate contains an actual complete lifted interval
of inverse old marks with its whole exterior rectangle in W. The only
no-bypass premise is exactly the verified actual bush theorem. -/
theorem actual_AL_every_old_gate_contains_partial_gate {d m:ℕ} (hd:2≤d) {c y a aold:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H) {X:Set ℂ}
    (hX:X.Finite) (hRep:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (ha:aold∉truncatedCuts d hd c X H)
    (hTarget:NextGap (oldAngles hd c X) A B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    {C W Bush:Set ℂ} (M:MarkedStrip hd c m y A B H C W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H y) a)
    (hWsub:W⊆cell d hd c X H aold)
    (hCne:C.Nonempty) (hBush:Bush⊆C) (hAvoid:∀r,M.x r∉Bush)
    (hNoBypass:∀x x':↥(X∩frontier (cell d hd c X H aold)),x≠x'→
      ∀D:Set ℂ,IsPreconnected D→D⊆filledJuliaSet d c\Bush→x.1∈D→x'.1∉D)
    (g:↥(gatePairs hd c X (cell d hd c X H aold) H)) :
    ∃P Q:ℝ,g.1.1≤P∧Q≤g.1.2∧Q<P+1∧
      NextGap {s:ℝ|(d:ℝ)^m*s∈oldAngles hd c X} P Q∧
      physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢIoo P Q)⊆W := by
  let Ω:=cell d hd c X H aold
  let A0:=g.1.1
  let B0:=g.1.2
  have hAB0:A0<B0:=g.2.2.1.2.2.1
  have hB01:B0<A0+1:=g.2.2.2.1
  have hOldA:A0∈oldAngles hd c X:=g.2.2.1.1
  have hOldB:B0∈oldAngles hd c X:=g.2.2.1.2.1
  obtain ⟨x,hx,hAx⟩:=actual_gate_landing_endpoint_adjacent hd hc hX hRep hH ha g hOldA ⟨le_rfl,hAB0.le⟩
  obtain ⟨x',hx',hBx⟩:=actual_gate_landing_endpoint_adjacent hd hc hX hRep hH ha g hOldB ⟨hAB0.le,le_rfl⟩
  have hAvoidΩ:Disjoint (oldCuts d hd c X) Ω:=by
    refine disjoint_left.2 ?_
    intro z hz hΩ
    exact connectedComponentIn_subset _ _ hΩ (Or.inl hz)
  have hPoint:∃t>0,t<H/(d:ℝ)^m∧∃θ∈Ioo A0 B0,physicalStrip hd c (t,θ)∈W:=by
    by_cases hEq:x=x'
    · subst x'
      have hOne:=actual_same_center_gate_single_neighbor hd hc hX hRep hH hx.1 g hAx hBx
      obtain ⟨t,ht,htH,θ,hθ⟩:=actual_raw_source_positive_exterior hd hc hH hTarget.2.2.1 hB1 hA hB M hW hCne
      have he:physicalStrip hd c (t,θ)∈inside hd c x A0 B0:=(hOne.1 ▸ hWsub hθ).1
      obtain ⟨k,hk⟩:=actual_inside_positive_angle_normalization hd hc hAB0 hB01 hAx hBx ht he
      let s:=θ-k
      have hIn:s∈Ioo A0 B0:=⟨by dsimp [s];linarith [hk.1],by dsimp [s];linarith [hk.2]⟩
      have hTurn:physicalStrip hd c (t,θ)=physicalStrip hd c (t,s):=by
        have e:=physical_turn hd c t s k
        rw [show s+(k:ℝ)=θ by dsimp [s];ring] at e
        exact e
      exact ⟨t,ht,htH,s,hIn,hTurn ▸ hθ⟩
    · let t:=H/(2*(d:ℝ)^m)
      have ht:0<t:=by dsimp [t];positivity
      have htH:t<H/(d:ℝ)^m:=by
        have e:0<(d:ℝ)^m:=by positivity
        dsimp [t];rw [div_mul_eq_div_div]
        exact div_lt_div_of_pos_right (half_lt_self hH) e
      have hNB:∀D:Set ℂ,IsPreconnected D→D⊆filledJuliaSet d c\Bush→x∈D→x'∉D:=
        hNoBypass ⟨x,hx⟩ ⟨x',hx'⟩ (fun he=>hEq (congrArg Subtype.val he))
      obtain ⟨θ,hθ,hWθ⟩:=actual_old_gate_meets_raw_source hd hc M hAB0 ht htH hAx hBx hBush hAvoid hNB
      exact ⟨t,ht,htH,θ,hθ,hWθ⟩
  obtain ⟨t,ht,htH,θ,hθ,hWt⟩:=hPoint
  exact actual_partial_gate_interval_inside_old hd hc hH hTarget hB1 hA hB hW hWsub hAvoidΩ hOldA hOldB ht htH hθ hWt

end GeneralMultibrot.ActualALGatePersistence
