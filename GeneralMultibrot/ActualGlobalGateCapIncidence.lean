/-
Private general-degree Multibrot. Exact attachment of canonical
physical old-star gates to the outer equipotential curve. Every
non-marked point of the actual outer frontier is in precisely the
open cap arc of a genuine old angular gate; all closed cap arcs
belong to the frontier including their actual old-ray endpoints.
-/
module
public import GeneralMultibrot.ActualGlobalGateExhaustion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualGlobalGateExhaustion GeneralMultibrot.ActualOldGateCount
open GeneralMultibrot.ActualGateEndpointDistinct GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualShiftedRayModel GeneralMultibrot.ActualTubeSheetSelection
noncomputable section
namespace GeneralMultibrot.ActualGlobalGateCapIncidence
set_option maxHeartbeats 1600000

/-- The entire closed angular cap of each true old-star gate lies on
its actual cell frontier, including both endpoint rays. -/
theorem actual_closed_gate_cap_in_frontier {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {H:ℝ} (hH:0<H) (g:↥(gatePairs hd c X (cell d hd c X H a) H)) :
    physicalStrip hd c '' ({H}×ˢIcc g.1.1 g.1.2)⊆frontier (cell d hd c X H a) := by
  let Ω:=cell d hd c X H a
  have hO:IsOpen Ω:=(truncatedCuts_closed_connected hd hc hX hOld hH).1.isOpen_compl.connectedComponentIn
  rintro z ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩
  change t=H at ht;subst t
  rw [hO.frontier_eq]
  refine ⟨physical_gate_rectangle_closure hd hc g.2.2.1.2.2.1 hH g.2.2.2.2 H ⟨hH,le_rfl⟩ θ hθ,?_⟩
  intro e
  have hOut:physicalStrip hd c (H,θ)∈outer d c H:=by
    change H≤greenPotential d c (physicalStrip hd c (H,θ))
    rw [physicalStrip_green hd hc hH]
  exact connectedComponentIn_subset _ _ e (Or.inr hOut)

/-- The actual outer frontier away from finite old-ray cap vertices
is exactly the disjoint family of the open canonical cap arcs. -/
theorem actual_open_outer_frontier_eq_gates {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hTwo:∃x y:ℝ,x∈oldAngles hd c X∧y∈oldAngles hd c X∧phaseAngle x≠phaseAngle y)
    {H:ℝ} (hH:0<H) :
    let Ω:=cell d hd c X H a
    {z|z∈frontier Ω∧greenPotential d c z=H∧z∉oldCuts d hd c X}=
      ⋃g:↥(gatePairs hd c X Ω H),physicalStrip hd c '' ({H}×ˢIoo g.1.1 g.1.2) := by
  dsimp only
  let Ω:=cell d hd c X H a
  ext z;constructor
  · rintro ⟨hz,hzG,hzNo⟩
    have hzPos:0<greenPotential d c z:=by rw [hzG];exact hH
    obtain ⟨⟨t,θ⟩,ht,htG,hzEq⟩:=physicalStrip_onto hd hc hzPos
    change t=greenPotential d c z at htG
    rw [hzG] at htG;subst t
    have hθ:θ∉oldAngles hd c X:=by
      intro h
      exact hzNo (hzEq ▸ (actual_old_cut_phase_iff hd hc hH).2 h)
    obtain ⟨A,B,hGap,hB1,hIn⟩:=global_old_gap_containing hd hc hX hOld hTwo hθ
    let N:=physicalStrip hd c '' (Ioo (H/2) (2*H)×ˢIoo A B)
    have hN:IsOpen N:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) (fun _ h=>(half_pos hH).trans h.1.1)
    have hzN:z∈N:=⟨(H,θ),⟨⟨half_lt_self hH,by linarith⟩,hIn⟩,hzEq⟩
    obtain ⟨w,hwN,hwΩ⟩:=mem_closure_iff.1 hz.1 N hN hzN
    obtain ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩:=hwN
    have hs0:0<s:=(half_pos hH).trans hs.1
    have hsH:s<H:=by
      by_contra! h
      apply connectedComponentIn_subset _ _ hwΩ
      right
      change H≤greenPotential d c (physicalStrip hd c (s,u))
      rwa [physicalStrip_green hd hc hs0]
    have hRect:=actual_global_gap_rectangle_in_cell hd hc hH hGap hs0 hsH hu hwΩ
    let k:ℤ:= -⌊A⌋
    have hA:A+(k:ℝ)∈Ico (0:ℝ) 1:=by
      constructor
      · dsimp [k];push_cast;linarith [Int.floor_le A]
      · dsimp [k];push_cast;linarith [Int.lt_floor_add_one A]
    have hG':NextGap (oldAngles hd c X) (A+k) (B+k):=nextGap_shift (fun x hx j=>old_angles_shift hd c X hx j) hGap k
    have hg:(A+k,B+k)∈gatePairs hd c X Ω H:=⟨hA,hG',by linarith,actual_shifted_gate_subset hd hRect k⟩
    refine mem_iUnion.2 ⟨⟨(A+k,B+k),hg⟩,⟨(H,θ+k),⟨rfl,by constructor <;> linarith [hIn.1,hIn.2]⟩,?_⟩⟩
    rw [physical_turn,hzEq]
  · intro hz
    obtain ⟨g,⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩⟩:=mem_iUnion.1 hz
    change t=H at ht;subst t
    have hF:physicalStrip hd c (H,θ)∈frontier Ω:=actual_closed_gate_cap_in_frontier hd hc hX hOld hH g
      ⟨(H,θ),⟨rfl,hθ.1.le,hθ.2.le⟩,rfl⟩
    refine ⟨hF,physicalStrip_green hd hc hH,?_⟩
    intro e
    exact g.2.2.1.2.2.2.2 θ ((actual_old_cut_phase_iff hd hc hH).1 e) hθ

end GeneralMultibrot.ActualGlobalGateCapIncidence
