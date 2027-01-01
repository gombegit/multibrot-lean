/-
Private general-degree Multibrot. Exact crossing decrease for the
actual proper periodic lift family in AL 6.4. The cut count is on
true physical Γ, not an artificial axis or a global period. The
actual proper parameter remains fixed throughout all lifts.
-/
module
public import GeneralMultibrot.CanonicalActualProperPeripheralLift
public import GeneralMultibrot.CanonicalCutFreePeriodicSlide
public import GeneralMultibrot.ActualPeriodicLiftCrossingCount

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualPeriodicLiftCrossingCount

/-- All actual proper critical lifts at one periodic return have
total Γ-crossing count exactly the original count. Therefore at
least one has at most its d-th part. The only multiplicity is the
true degree-d local polynomial. -/
theorem actual_proper_periodic_crossing_reduction {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (hX : BijOn (criticalIter d c) X X) (hcx : c∉X)
    {h k : ℝ} {P Q : ℂ→ℂ} {J K : Set ℝ}
    (α : ProperIdealPath k 0 k J K) (β : Fin d→ProperIdealPath h 0 h univ univ)
    (hF : ∀ j t,t∈Ioo (0:I) 1→criticalIter d c (P ((β j).path t))=Q (α.path t))
    (hA : ∀ t∈Ioo (0:I) 1,Q (α.path t)≠c)
    (hi : ∀ t∈Ioo (0:I) 1,Injective (fun j=>P ((β j).path t)))
    (hFin : {t : I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}.Finite) :
    ∃ j : Fin d,{t : I|t∈Ioo 0 1∧P ((β j).path t)∈oldCuts d hd c X}.Finite ∧
      d*{t : I|t∈Ioo 0 1∧P ((β j).path t)∈oldCuts d hd c X}.ncard≤
        {t : I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}.ncard := by
  classical
  let D : Set I := {t : I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}
  letI : Fintype D := hFin.fintype
  let q : D→ℂ := fun t=>Q (α.path t)
  let p (j : Fin d) : D→ℂ := fun t=>P ((β j).path t)
  have hq : ∀ t : D,q t≠c := fun t=>hA t t.2.1
  have hp : ∀ j t,criticalIter d c (p j t)=q t := fun j t=>hF j t t.2.1
  have hpi : ∀ t : D,Injective (fun j=>p j t) := fun t=>hi t t.2.1
  have hMem : ∀ t : D,t∈(Finset.univ:Finset D)↔q t∈oldCuts d hd c X :=
    fun t=>⟨fun _=>t.2.2,fun _=>Finset.mem_univ _⟩
  obtain ⟨j,hGain⟩ := actual_periodic_lift_crossing_reduction hd hc hX hcx
    q p hq hp hpi Finset.univ hMem
  let C : Finset D := crossingTimes Finset.univ (oldCuts d hd c X) (p j)
  let E : Set I := {t : I|t∈Ioo 0 1∧P ((β j).path t)∈oldCuts d hd c X}
  have hCE : Subtype.val '' (C:Set D)=E := by
    ext t;constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.2.1,(Finset.mem_filter.mp hs).2⟩
    · rintro ⟨ht,hCut⟩
      have hqCut : Q (α.path t)∈oldCuts d hd c X := by
        rw [←hF j t ht]
        exact old_cut_forward hd hc hX.mapsTo hCut
      refine ⟨⟨t,ht,hqCut⟩,?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCut⟩
  have hEFin : E.Finite := by rw [←hCE];exact (Finset.finite_toSet C).image Subtype.val
  have hEcard : E.ncard=C.card := by
    rw [←hCE,Set.ncard_image_of_injective _ Subtype.coe_injective]
    simp
  have hDcard : D.ncard=Fintype.card D := by rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact ⟨j,hEFin,by rw [hEcard,hDcard];simpa [C] using hGain⟩

/-- On every genuine regular (or chosen critical) lift, crossing Γ
cannot increase even before the critical averaging reduction. -/
theorem actual_proper_single_crossing_nonincrease {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : MapsTo (criticalIter d c) X X)
    {h k : ℝ} {P Q : ℂ→ℂ} {J K L M : Set ℝ}
    (α : ProperIdealPath k 0 k J K) (β : ProperIdealPath h 0 h L M)
    (hF : ∀ t,t∈Ioo (0:I) 1→criticalIter d c (P (β.path t))=Q (α.path t))
    (hFin : {t : I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}.Finite) :
    {t : I|t∈Ioo 0 1∧P (β.path t)∈oldCuts d hd c X}.Finite∧
      {t : I|t∈Ioo 0 1∧P (β.path t)∈oldCuts d hd c X}.ncard≤
        {t : I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}.ncard := by
  have hs : {t : I|t∈Ioo 0 1∧P (β.path t)∈oldCuts d hd c X}⊆
      {t : I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X} := by
    rintro t ⟨ht,hCut⟩
    refine ⟨ht,?_⟩
    rw [←hF t ht]
    exact old_cut_forward hd hc hX hCut
  exact ⟨hFin.subset hs,Set.ncard_le_ncard hs hFin⟩

end GeneralMultibrot.CanonicalFullContinuum
