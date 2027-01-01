/-
Private general-degree Multibrot. All exterior points of an actual
old-star cell belong to the canonical finite genuine angular gate
family, not a selected symbolic subfamily.
-/
module
public import GeneralMultibrot.ActualGlobalGateCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualGateEndpointDistinct
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualTubeSheetSelection
noncomputable section
namespace GeneralMultibrot.ActualGlobalGateExhaustion
set_option maxHeartbeats 1700000

/-- The full old real angle set is invariant under integral turns. -/
theorem old_angles_shift {d:ℕ} (hd:2≤d) (c:ℂ) (X:Set ℂ) {θ:ℝ}
    (h:θ∈oldAngles hd c X) (j:ℤ) : θ+j∈oldAngles hd c X := by
  change phaseAngle (θ+j)∈oldPhaseUnion hd c X
  rwa [phaseAngle_add_int]

/-- Every non-marked physical phase lies in one true full angular
interval between consecutive marks, and the interval is strictly
shorter than a turn when there are at least two distinct phases. -/
theorem global_old_gap_containing {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:X.Finite) (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hTwo:∃ x y:ℝ,x∈oldAngles hd c X∧y∈oldAngles hd c X∧phaseAngle x≠phaseAngle y)
    {θ:ℝ} (hθ:θ∉oldAngles hd c X) :
    ∃A B:ℝ,NextGap (oldAngles hd c X) A B∧B<A+1∧θ∈Ioo A B := by
  classical
  let Θ:=oldAngles hd c X
  have hF:∀a:ℝ,(Θ∩Ioo a (a+1)).Finite:=by
    intro a
    apply Set.Finite.of_injOn (f:=phaseAngle) (s:=Θ∩Ioo a (a+1)) (t:=oldPhaseUnion hd c X) (fun x hx=>hx.1) _ (oldPhaseUnion_finite hd hc hX hOld)
    intro x hx y hy e
    rcases lt_trichotomy x y with hlt|he|hgt
    · exact (phaseAngle_ne_of_strict_turn hlt (hy.2.2.trans_le (by linarith [hx.2.1]:a+1≤x+1)) e).elim
    · exact he
    · exact (phaseAngle_ne_of_strict_turn hgt (hx.2.2.trans_le (by linarith [hy.2.1]:a+1≤y+1)) e.symm).elim
  obtain ⟨u,v,hu,hv,huv⟩:=hTwo
  let k:ℤ:=⌊θ-u⌋
  have hk:u+(k:ℝ)≤θ:=by dsimp [k];linarith [Int.floor_le (θ-u)]
  have hk2:θ<u+(k:ℝ)+1:=by dsimp [k];linarith [Int.lt_floor_add_one (θ-u)]
  have hu0:u+(k:ℝ)∈Θ:=old_angles_shift hd c X hu k
  have hkt:u+(k:ℝ)<θ:=lt_of_le_of_ne hk (fun e=>hθ (e ▸ hu0))
  have hu1:u+(k:ℝ)+1∈Θ:=by simpa using old_angles_shift hd c X hu0 1
  let S:=Θ∩Ioo (θ-1) θ
  let T:=Θ∩Ioo θ (θ+1)
  have hSFin:S.Finite:=by simpa [S,show θ-1+1=θ by ring] using hF (θ-1)
  have hTFin:T.Finite:=hF θ
  have hSn:S.Nonempty:=⟨u+(k:ℝ),hu0,by linarith,hkt⟩
  have hTn:T.Nonempty:=⟨u+(k:ℝ)+1,hu1,hk2,by linarith⟩
  obtain ⟨A,hAS,hAmax⟩:=Set.exists_max_image S id hSFin hSn
  obtain ⟨B,hBT,hBmin⟩:=Set.exists_min_image T id hTFin hTn
  have hAT:A+1∈Θ:=by simpa using old_angles_shift hd c X hAS.1 1
  have hB1:B≤A+1:=hBmin _ ⟨hAT,by linarith [hAS.2.1],by linarith [hAS.2.2]⟩
  have hGap:NextGap Θ A B:=by
    refine ⟨hAS.1,hBT.1,hAS.2.2.trans hBT.2.1,hB1,?_⟩
    intro w hw hwAB
    rcases lt_trichotomy w θ with hlt|he|hgt
    · exact (not_lt_of_ge (hAmax _ ⟨hw,by linarith [hAS.2.1,hwAB.1],hlt⟩)) hwAB.1
    · exact hθ (he ▸ hw)
    · exact (not_lt_of_ge (hBmin _ ⟨hw,hgt,by linarith [hBT.2.2,hwAB.2]⟩)) hwAB.2
  have hStrict:B<A+1:=by
    by_contra! h
    have he:B=A+1:=le_antisymm hB1 h
    obtain ⟨w,hw,hNe⟩:∃ w∈Θ,phaseAngle w≠phaseAngle A:=by
      by_cases e:phaseAngle u=phaseAngle A
      · exact ⟨v,hv,fun e' =>huv (e.trans e'.symm)⟩
      · exact ⟨u,hu,e⟩
    let j:ℤ:= -⌊w-A⌋
    have hLo:A≤w+(j:ℝ):=by dsimp [j];push_cast;linarith [Int.floor_le (w-A)]
    have hHi:w+(j:ℝ)<A+1:=by dsimp [j];push_cast;linarith [Int.lt_floor_add_one (w-A)]
    have hLo':A<w+(j:ℝ):=lt_of_le_of_ne hLo (fun e=>hNe (by rw [e,phaseAngle_add_int]))
    exact hGap.2.2.2.2 _ (old_angles_shift hd c X hw j) ⟨hLo',he.symm ▸ hHi⟩
  exact ⟨A,B,hGap,hStrict,hAS.2.2,hBT.2.1⟩

/-- The full actual positive exterior rectangle of any true old
angular gap is in the same actual global old cell as one of its points. -/
theorem actual_global_gap_rectangle_in_cell {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} {A B H:ℝ} (hH:0<H)
    (hGap:NextGap (oldAngles hd c X) A B)
    {t θ:ℝ} (ht:0<t) (htH:t<H) (hθ:θ∈Ioo A B)
    (hz:physicalStrip hd c (t,θ)∈cell d hd c X H a) :
    physicalStrip hd c '' (Ioo 0 H×ˢIoo A B)⊆cell d hd c X H a := by
  let R:=physicalStrip hd c '' (Ioo 0 H×ˢIoo A B)
  have hRc:IsPreconnected R:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ h=>h.1.1)
  have hSub:R⊆(truncatedCuts d hd c X H)ᶜ:=by
    rintro z ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩ (hOld|hOut)
    · exact hGap.2.2.2.2 u ((actual_old_cut_phase_iff hd hc hs.1).1 hOld) hu
    · have e:H≤greenPotential d c (physicalStrip hd c (s,u)):=hOut
      rw [physicalStrip_green hd hc hs.1] at e
      exact (not_le_of_gt hs.2) e
  have hEq:cell d hd c X H a=connectedComponentIn (truncatedCuts d hd c X H)ᶜ (physicalStrip hd c (t,θ)):=connectedComponentIn_eq hz
  rw [hEq]
  exact hRc.subset_connectedComponentIn ⟨(t,θ),⟨⟨ht,htH⟩,hθ⟩,rfl⟩ hSub

/-- Every actual exterior point in a cell belongs to a true canonical
normalized gate, with the same full physical exterior rectangle. -/
theorem actual_exterior_point_in_global_gate {d:ℕ} (hd:2≤d) {c a z:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite) (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hTwo:∃ x y:ℝ,x∈oldAngles hd c X∧y∈oldAngles hd c X∧phaseAngle x≠phaseAngle y)
    {H:ℝ} (hH:0<H) (hz:z∈cell d hd c X H a) (hPos:0<greenPotential d c z) :
    ∃g:↥(gatePairs hd c X (cell d hd c X H a) H),
      z∈physicalStrip hd c '' (Ioo 0 H×ˢIoo g.1.1 g.1.2) := by
  obtain ⟨⟨t,θ⟩,ht,htG,hzEq⟩:=physicalStrip_onto hd hc hPos
  have htH:t<H:=by
    by_contra! h
    apply connectedComponentIn_subset _ _ hz
    right
    change H≤greenPotential d c z
    change t=greenPotential d c z at htG
    rw [←htG];exact h
  have hθ:θ∉oldAngles hd c X:=by
    intro h
    have e:physicalStrip hd c (t,θ)∈oldCuts d hd c X:=(actual_old_cut_phase_iff hd hc ht).2 h
    exact connectedComponentIn_subset _ _ hz (Or.inl (hzEq ▸ e))
  obtain ⟨A,B,hGap,hB1,hIn⟩:=global_old_gap_containing hd hc hX hOld hTwo hθ
  have hRect:=actual_global_gap_rectangle_in_cell hd hc hH hGap ht htH hIn (hzEq.symm ▸ hz)
  let k:ℤ:= -⌊A⌋
  have hA:A+(k:ℝ)∈Ico (0:ℝ) 1:=by
    constructor
    · dsimp [k];push_cast;linarith [Int.floor_le A]
    · dsimp [k];push_cast;linarith [Int.lt_floor_add_one A]
  have hG':NextGap (oldAngles hd c X) (A+k) (B+k):=nextGap_shift (fun x hx j=>old_angles_shift hd c X hx j) hGap k
  have hg:(A+k,B+k)∈gatePairs hd c X (cell d hd c X H a) H:=
    ⟨hA,hG',by linarith,actual_shifted_gate_subset hd hRect k⟩
  refine ⟨⟨(A+k,B+k),hg⟩,⟨(t,θ+k),⟨⟨ht,htH⟩,by constructor <;> linarith [hIn.1,hIn.2]⟩,?_⟩⟩
  rw [physical_turn,hzEq]

end GeneralMultibrot.ActualGlobalGateExhaustion
