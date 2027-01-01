/-
Private general-degree Multibrot. Actual d-fold path lifts outside the
critical value and exact old-star crossing reduction, derived from the
real unicritical covering and its root-of-unity rotations. No lift
existence or multiplicity hypothesis is left in this lemma.
-/
module
public import GeneralMultibrot.ActualPeriodicLiftCrossingCount
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Set Function Topology Filter Complex unitInterval
open scoped BigOperators
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualPeriodicLiftCrossingCount
noncomputable section
namespace GeneralMultibrot.ActualPeriodicLiftCrossingCount

/-- First lift the actual path in the punctured polynomial covering.
Rotate that lift by every distinct actual d-th root of unity. The
result consists of d continuous and everywhere distinct actual lifts. -/
theorem actual_d_path_lifts {d : ℕ} (hd : 0<d) (c : ℂ)
    (α : C(I,ℂ)) (hα : ∀ t,α t≠c) :
    ∃ β : Fin d→C(I,ℂ),(∀ j t,criticalIter d c (β j t)=α t) ∧
      ∀ t,Injective (fun j=>β j t) := by
  let γ : C(I,{z : ℂ // z≠c}) := ⟨fun t=>⟨α t,hα t⟩,α.continuous.subtype_mk _⟩
  have cov := criticalIter_punctured_isCovering d hd c
  obtain ⟨z₀,hz₀⟩ := criticalIter_punctured_surjective d hd c (γ 0)
  let L := cov.liftPath γ z₀ hz₀.symm
  have hL : ∀ t,criticalIter d c (L t:ℂ)=α t := fun t=>
    congrArg Subtype.val (congrFun (cov.liftPath_lifts γ z₀ hz₀.symm) t)
  let S := {z : ℂ // z^d=1}
  have hCard : Nat.card S=d := powerFiber_natCard d hd 1 one_ne_zero
  let e : S≃Fin d := (Nat.equivFinOfCardPos (show Nat.card S≠0 by rw [hCard];exact hd.ne')).trans (finCongr hCard)
  let β : Fin d→C(I,ℂ) := fun j=>⟨fun t=>(e.symm j:ℂ)*(L t:ℂ),by
    exact continuous_const.mul (continuous_subtype_val.comp L.continuous)⟩
  refine ⟨β,?_,?_⟩
  · intro j t
    change criticalIter d c ((e.symm j:ℂ)*(L t:ℂ))=α t
    rw [criticalIter_rotation d c _ _ (e.symm j).2,hL t]
  · intro t i j h
    change (e.symm i:ℂ)*(L t:ℂ)=(e.symm j:ℂ)*(L t:ℂ) at h
    exact e.symm.injective (Subtype.ext (mul_right_cancel₀ (L t).2 h))

/-- Actual all-lifts width standardization crossing selection: for a
genuine noncritical path with finite old-star crossing times, there is
an actual continuous lifted path with at most 1/d as many crossing
times. If the target endpoint is the critical-value petal, the separate
physical petal incidence theorem makes all these lifts periodic. -/
theorem actual_path_lift_crossing_reduction {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (hX : BijOn (criticalIter d c) X X) (hcX : c∉X)
    (α : C(I,ℂ)) (hα : ∀ t,α t≠c)
    (B : Finset I) (hB : ∀ t,t∈B↔α t∈oldCuts d hd c X) :
    ∃ β : C(I,ℂ), (∀ t,criticalIter d c (β t)=α t) ∧
      ∃ B' : Finset I,(∀ t,t∈B'↔β t∈oldCuts d hd c X) ∧ d*B'.card≤B.card := by
  classical
  obtain ⟨β,hβ,hi⟩ := actual_d_path_lifts (by omega : 0<d) c α hα
  obtain ⟨j,hj⟩ := actual_periodic_lift_crossing_reduction hd hc hX hcX α (fun j=>β j) hα hβ hi B hB
  let B' := crossingTimes B (oldCuts d hd c X) (β j)
  refine ⟨β j,hβ j,B',?_,hj⟩
  intro t
  have he : t∈B'↔t∈B∧β j t∈oldCuts d hd c X := Finset.mem_filter
  rw [he]
  constructor
  · exact And.right
  · intro ht
    refine ⟨(hB t).mpr ?_,ht⟩
    rw [← hβ j t]
    exact old_cut_forward hd hc hX.mapsTo ht

end GeneralMultibrot.ActualPeriodicLiftCrossingCount
