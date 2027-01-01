/-
Private general-degree Multibrot. Canonical complete family of all
actual open angular gates in one physical old-star cell, represented
by their left phases in [0,1). Its finite cardinal is bounded by the
actual neighbor attachment count, without any manual choice of gates.
-/
module
public import GeneralMultibrot.ActualGateEndpointDistinct
public import GeneralMultibrot.CanonicalActualOldCutPaths

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualOldGateCardinality GeneralMultibrot.ActualGateEndpointDistinct
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualGlobalGateCount
set_option maxHeartbeats 1800000

/-- Actual complete real angle set of the finite old dividing stars. -/
def oldAngles {d:ℕ} (hd:2≤d) (c:ℂ) (X:Set ℂ):Set ℝ:=phaseAngle ⁻¹' oldPhaseUnion hd c X

/-- All true positive-height gates of a given actual cell, without
repeated full turns. Each endpoint is from the complete old-star set. -/
def gatePairs {d:ℕ} (hd:2≤d) (c:ℂ) (X Ω:Set ℂ) (H:ℝ):Set (ℝ×ℝ):=
  {p|p.1∈Ico 0 1∧NextGap (oldAngles hd c X) p.1 p.2∧p.2<p.1+1∧
    physicalStrip hd c '' (Ioo 0 H×ˢIoo p.1 p.2)⊆Ω}

/-- The real phase interval between two consecutive marks determines
one unique right endpoint. -/
theorem actual_gap_right_unique {Θ:Set ℝ} {A B C:ℝ}
    (hAB:NextGap Θ A B) (hAC:NextGap Θ A C):B=C := by
  rcases lt_trichotomy B C with h|h|h
  · exact (hAC.2.2.2.2 B hAB.2.1 ⟨hAB.2.2.1,h⟩).elim
  · exact h
  · exact (hAB.2.2.2.2 C hAC.2.1 ⟨hAC.2.2.1,h⟩).elim

/-- Distinct gate pairs have distinct normalized left phases. -/
theorem gate_left_phase_injective {d:ℕ} (hd:2≤d) (c:ℂ) (X Ω:Set ℂ) (H:ℝ):
    Injective (fun g:↥(gatePairs hd c X Ω H)=>phaseAngle g.1.1) := by
  intro g h he
  have hg:g.1.1∈Ico (0:ℝ) 1:=g.2.1
  have hh:h.1.1∈Ico (0:ℝ) 1:=h.2.1
  have hA:g.1.1=h.1.1:=by
    rcases lt_trichotomy g.1.1 h.1.1 with hlt|heq|hgt
    · exact (phaseAngle_ne_of_strict_turn hlt (hh.2.trans_le (by linarith [hg.1]:1≤g.1.1+1)) he).elim
    · exact heq
    · exact (phaseAngle_ne_of_strict_turn hgt (hg.2.trans_le (by linarith [hh.1]:1≤h.1.1+1)) he.symm).elim
  have hBg:NextGap (oldAngles hd c X) g.1.1 h.1.2:=by rw [hA];exact h.2.2.1
  exact Subtype.ext (Prod.ext hA (actual_gap_right_unique g.2.2.1 hBg))

/-- Every true gate pair belongs to a finite index type because its
complete old-star left phase belongs to the genuine finite set. -/
theorem gate_pairs_finite {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:X.Finite) (hOld:∀ x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (Ω:Set ℂ) (H:ℝ) : Finite ↥(gatePairs hd c X Ω H) := by
  letI:Finite ↥(oldPhaseUnion hd c X):=(oldPhaseUnion_finite hd hc hX hOld).to_subtype
  exact Finite.of_injective (fun g:↥(gatePairs hd c X Ω H)=>
    (⟨phaseAngle g.1.1,g.2.2.1.1⟩:↥(oldPhaseUnion hd c X)))
    (fun g h e=>gate_left_phase_injective hd c X Ω H (congrArg Subtype.val e))

/-- Distinct normalized actual gate intervals have disjoint full
unit-circle images, because all their endpoints are true old marks. -/
theorem gate_open_phase_disjoint {d:ℕ} (hd:2≤d) (c:ℂ) (X Ω:Set ℂ) (H:ℝ) :
    Pairwise (fun (g h:↥(gatePairs hd c X Ω H))=>
      Disjoint (phaseAngle '' Ioo g.1.1 g.1.2) (phaseAngle '' Ioo h.1.1 h.1.2)) := by
  intro g h hne
  refine disjoint_left.2 ?_
  intro u hu hv
  obtain ⟨s,hs,hsu⟩:=hu
  obtain ⟨t,ht,htu⟩:=hv
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp (hsu.trans htu.symm)
  let Θ:=oldAngles hd c X
  have hΘmove:∀a∈Θ,∀k:ℤ,a+k∈Θ:=by
    intro a ha k
    change phaseAngle (a+k)∈oldPhaseUnion hd c X
    rw [phaseAngle_add_int];exact ha
  have hHshift:NextGap Θ (h.1.1+k) (h.1.2+k):=nextGap_shift hΘmove h.2.2.1 k
  have hA:g.1.1=h.1.1+k:=by
    rcases lt_trichotomy g.1.1 (h.1.1+k) with hlt|he|hlt
    · exact (g.2.2.1.2.2.2.2 _ hHshift.1 ⟨hlt,by linarith [ht.1,hs.2]⟩).elim
    · exact he
    · exact (hHshift.2.2.2.2 _ g.2.2.1.1 ⟨hlt,by linarith [ht.2,hs.1]⟩).elim
  exact hne (gate_left_phase_injective hd c X Ω H (by change phaseAngle g.1.1=phaseAngle h.1.1;rw [hA,phaseAngle_add_int]))

/-- Complete finite actual angular gate family of one actual Jordan old
cell has cardinal at most its true adjacent-center count, hence at
most d when the Phase A attachment induction is established. -/
theorem actual_global_gate_count_le_degree {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {H:ℝ} (hH:0<H) (hJordan:TauCeti.IsJordanDomain (cell d hd c X H a))
    (hAdj:Nat.card ↥(X∩frontier (cell d hd c X H a))≤d) :
    Nat.card ↥(gatePairs hd c X (cell d hd c X H a) H)≤d := by
  let Ω:=cell d hd c X H a
  let ι:=↥(gatePairs hd c X Ω H)
  letI:Finite ι:=gate_pairs_finite hd hc hX hOld Ω H
  let A:ι→ℝ:=fun g=>g.1.1
  let B:ι→ℝ:=fun g=>g.1.2
  have hEnd(k:ι×Bool):phaseAngle (endpoint A B k)∈oldPhaseUnion hd c X:=by
    rcases k with ⟨i,s⟩
    cases s
    · exact i.2.2.1.1
    · exact i.2.2.1.2.1
  have hB(k:ι×Bool):∃b∈X,endpoint A B k∈landingAngles d hd c b:=by
    obtain ⟨b,hb,hPh⟩:=mem_iUnion₂.1 (hEnd k)
    exact ⟨b,hb,hPh.2⟩
  choose b hb hLand using hB
  have hNo(k:ι×Bool):Disjoint (actualClosedRay hd c (endpoint A B k) (b k)) Ω:=by
    refine disjoint_left.2 ?_
    intro z hz hzΩ
    have hzStar:z∈oldCuts d hd c X:=mem_iUnion₂.2 ⟨b k,hb k,ray_sub_star hd (hLand k) hz⟩
    exact connectedComponentIn_subset _ _ hzΩ (Or.inl hzStar)
  exact actual_gate_count_le_degree hd hc hJordan hX hAdj hH
    (fun g=>g.2.2.1.2.2.1) (fun g=>g.2.2.2.1) (gate_open_phase_disjoint hd c X Ω H)
    (fun g=>g.2.2.2.2) hb hLand hNo

end GeneralMultibrot.ActualGlobalGateCount
