/-
Private general-degree Multibrot. Genuine old fixed marks lie outside
every new satellite child phase, as do their entire old marked
inverse fibers. The raw-source closure can meet the old/new center
system only at its actual distinguished new divider.
-/
module
public import GeneralMultibrot.ActualFixedPointsCriticalGap
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualRawStripNesting

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFixedPointsCriticalGap GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualMarkedRayCuts
noncomputable section
namespace GeneralMultibrot.ActualSatelliteOlderMarkExclusion
set_option maxHeartbeats 1800000

/-- In the actual normalized unicritical model, every fixed point
other than the true dividing mark misses the closure of its genuine
characteristic-value sector; it also misses every true phase of a
satellite child captured by that sector. -/
theorem actual_other_fixed_point_avoids_satellite_child {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b β:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    (hβFix:criticalIter d c β=β) (hβNe:β≠b)
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (L:LittleReturn d c q)
    (hClosed:criticalIter d c '' littleFill L⊆closure (gapSector hd c b A B)) :
    β∉closure (gapSector hd c b A B) ∧ ∀i<q,β∉(criticalIter d c)^[i] '' littleFill L := by
  let f:=criticalIter d c
  let F:=f^[q]
  obtain ⟨α,γ,hCrit,_,hαγ,hBig,_,hγ,_,_,_,_,_⟩:=
    actual_fixed_portrait_sector_diagram hd hc hFix hRep hG hB1 hcS
  have hQ:α+1<γ+1:=by linarith
  have hβOut:β∉gapSector hd c b A B:=
    (actual_other_fixed_point_in_critical_gap hd hq hc hFix hRep hβFix hβNe hG hB1 hcS
      hAP hAM hCrit hQ hBig hγ).2
  have hβAll:∀i:ℕ,f^[i] β=β:=fun i=>Function.iterate_fixed hβFix i
  have hβK:β∈filledJuliaSet d c:=by
    change Bornology.IsBounded (range fun i:ℕ=>(criticalIter d c)^[i] β)
    refine isBounded_iff_forall_norm_le.2 ⟨‖β‖,?_⟩
    rintro _ ⟨i,rfl⟩
    change ‖f^[i] β‖≤‖β‖
    rw [hβAll]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hβCl:β∉closure (gapSector hd c b A B):=by
    intro hz
    rcases CutTopology.closure_comp hLine.1 _ hz with h|h
    · exact hβOut h
    · have e:β∈({b}:Set ℂ):=hLine.2 ▸ (⟨hβK,h⟩:β∈filledJuliaSet d c∩(actualClosedRay hd c A b∪actualClosedRay hd c B b))
      exact hβNe e
  have hβ0:β∉littleFill L:=by
    intro h
    exact hβCl (hClosed ⟨β,h,hβFix⟩)
  refine ⟨hβCl,?_⟩
  intro i hi hz
  obtain ⟨w,hw,he⟩:=hz
  have hF:F w=β:=by
    change f^[q] w=β
    rw [←Nat.sub_add_cancel hi.le,iterate_add_apply]
    change f^[q-i] (f^[i] w)=β
    rw [he,hβAll]
  exact hβ0 (hF ▸ littleFill_return_invariant L hw)

/-- Once each relative child phase has its actual normalized model
image, the old fixed value β and its entire actual parent-return
fiber miss every child. The model exclusion is proved above, not
assumed as a binary marking. -/
theorem actual_old_fixed_and_fiber_avoid_relative_children {d n q:ℕ} (hd:2≤d) (hq:2≤q)
    {c a b β:ℂ} (ha:a∈multibrotSet d)
    (L:LittleReturn d a q) {J:ℂ→ℂ} {K:Set ℂ}
    (hConj:∀z∈K,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hb:b∈K) (hβ:β∈K)
    (hFix:(criticalIter d c)^[n] b=b)
    (hβFix:(criticalIter d c)^[n] β=β) (hβNe:J β≠J b)
    (hRep:1<‖cycleMultiplier d a (J b) 1‖)
    {A B:ℝ} (hG:NextGap (landingAngles d hd a (J b)) A B) (hB1:B<A+1)
    (haS:a∈gapSector hd a (J b) A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hClosed:criticalIter d a '' littleFill L⊆closure (gapSector hd a (J b) A B))
    (C:Fin q→Set ℂ)
    (hImg:∀i,J '' C i⊆(criticalIter d a)^[i.val] '' littleFill L)
    (hCycle:∀i,MapsTo ((criticalIter d c)^[n]) (C i) (⋃j,C j)) :
    (∀i,β∉C i) ∧ ∀x:ℂ,(criticalIter d c)^[n] x=β→∀i,x∉C i := by
  have hModFix:criticalIter d a (J b)=J b:=by rw [←hConj b hb,hFix]
  have hModβ:criticalIter d a (J β)=J β:=by rw [←hConj β hβ,hβFix]
  have hAvoid:∀i<q,J β∉(criticalIter d a)^[i] '' littleFill L:=
    (actual_other_fixed_point_avoids_satellite_child hd hq ha hModFix hRep hModβ hβNe
      hG hB1 haS hAP hAM L hClosed).2
  have hβC:∀i,β∉C i:=fun i h=>hAvoid i.val i.isLt (hImg i (mem_image_of_mem J h))
  refine ⟨hβC,?_⟩
  intro x hx i hxi
  have h:(criticalIter d c)^[n] x∈⋃j,C j:=hCycle i hxi
  rw [hx] at h
  obtain ⟨j,hj⟩:=mem_iUnion.1 h
  exact hβC j hj

/-- Exact marked-center incidence in the closure of an actual narrow
raw return source. This uses the genuine global cut, earlier center
exclusion, actual orbit permutation and the true mark image; no
unproved boundary-side counting. -/
theorem actual_raw_source_closure_center_contact {d n:ℕ} (hd:2≤d) {c q a b:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ}
    (hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    {X Y:Set ℂ} (hX:X⊆filledJuliaSet d c) (hY:Y⊆filledJuliaSet d c)
    (hXMap:MapsTo ((criticalIter d c)^[n]) X X)
    (hYMap:MapsTo ((criticalIter d c)^[n]) Y Y)
    (hYInj:InjOn ((criticalIter d c)^[n]) Y)
    (hXavoid:Disjoint X (gapSector hd c q A B))
    (hYavoid:Disjoint Y (gapSector hd c q A B))
    (hq: q∉X) (hb:b∈Y) (hF:(criticalIter d c)^[n] b=q)
    (hbW:b∈closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H q) a)) :
    (X∪Y)∩closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H q) a)={b} := by
  let F:=(criticalIter d c)^[n]
  let U:=gapSector hd c q A B
  let R:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F ⁻¹' R) a
  have hW:MapsTo F W U:=(connectedComponentIn_subset _ _).trans (preimage_mono inter_subset_left)
  have hCl:MapsTo F (closure W) (closure U):=by
    intro z hz
    exact closure_mono (image_subset_iff.mpr hW) (mem_closure_image (return_continuous d c n).continuousAt hz)
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  ext z
  constructor
  · rintro ⟨hz,hzW⟩
    have hFz:=hCl hzW
    rcases hz with hzX|hzY
    · have hXz:F z∈X:=hXMap hzX
      rcases CutTopology.closure_comp hLine.1 _ hFz with h|h
      · exact (disjoint_left.1 hXavoid hXz h).elim
      · have e:F z∈({q}:Set ℂ):=hLine.2 ▸ (show F z∈filledJuliaSet d c∩(actualClosedRay hd c A q∪actualClosedRay hd c B q) from ⟨hX hXz,h⟩)
        exact (hq ((mem_singleton_iff.1 e) ▸ hXz)).elim
    · have hYz:F z∈Y:=hYMap hzY
      rcases CutTopology.closure_comp hLine.1 _ hFz with h|h
      · exact (disjoint_left.1 hYavoid hYz h).elim
      · have e:F z∈({q}:Set ℂ):=hLine.2 ▸ (show F z∈filledJuliaSet d c∩(actualClosedRay hd c A q∪actualClosedRay hd c B q) from ⟨hY hYz,h⟩)
        exact mem_singleton_iff.mpr (hYInj hzY hb ((mem_singleton_iff.1 e).trans hF.symm))
  · intro hz
    rcases mem_singleton_iff.1 hz with rfl
    exact ⟨Or.inr hb,hbW⟩

end GeneralMultibrot.ActualSatelliteOlderMarkExclusion
