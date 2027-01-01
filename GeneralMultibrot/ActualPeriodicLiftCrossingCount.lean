/-
Private general-degree Multibrot. AL §6.4 genuine d-way crossing count.
The old star system is the real polynomial's complete marked old rays,
not a combinatorial graph with assumed one-of-d incidence. Given true
distinct lifts of a path outside the critical value and finitely many
actual crossings, the total crossing count of all d lifts equals the
original count. Thus one periodic lift has at most its d-th part.
-/
module
public import GeneralMultibrot.ActualOldStarFiber

@[expose] public section
open Set Function Complex
open scoped BigOperators
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarPullback
open GeneralMultibrot.ActualOldStarFiber GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualMarkedRayCuts
noncomputable section
namespace GeneralMultibrot.ActualPeriodicLiftCrossingCount

/-- The true complete old ray system is forward invariant. -/
theorem old_cut_forward {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : MapsTo (criticalIter d c) X X) :
    MapsTo (criticalIter d c) (oldCuts d hd c X) (oldCuts d hd c X) := by
  intro z hz
  obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.1 hz
  obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.1 hzx
  refine mem_iUnion₂.2 ⟨criticalIter d c x,hX hx,mem_iUnion₂.2
    ⟨u^d,one_step_phase_lands hd hc hu,?_⟩⟩
  rcases hzu with h|⟨t,ht,rfl⟩
  · exact Or.inl (congrArg (criticalIter d c) h)
  · exact Or.inr ⟨(d:ℝ)*t,mul_pos (by exact_mod_cast (show 0<d by omega)) ht,
      (map_ray hd (globalChart d hd) hc hu.1 ht).symm⟩

/-- Distinct d actual lift points exhaust the noncritical polynomial fiber,
so no old-cut inverse can be absent from the chosen lifts. -/
theorem actual_d_distinct_fiber_exhaust {d : ℕ} (hd : 0<d) (c w : ℂ) (hw : w≠c)
    (g : Fin d→ℂ) (hg : Injective g) (hF : ∀ j,criticalIter d c (g j)=w) :
    ∀ z,criticalIter d c z=w→∃ j,g j=z := by
  classical
  let S := {z : ℂ // criticalIter d c z=w}
  have hC : Nat.card S=d := criticalIter_fiber_natCard d hd c w hw
  letI : Finite S := Nat.finite_of_card_ne_zero (by rw [hC];exact hd.ne')
  letI : Fintype S := Fintype.ofFinite S
  let g' : Fin d→S := fun j=>⟨g j,hF j⟩
  have hi : Injective g' := fun i j e=>hg (congrArg Subtype.val e)
  have hs : Surjective g' := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective g' hi hn
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card,hC] at hh
    exact (lt_irrefl _) hh
  intro z hz
  obtain ⟨j,hj⟩ := hs ⟨z,hz⟩
  exact ⟨j,congrArg Subtype.val hj⟩

/-- Crossing *times* of each actual lifted path. This counts crossings
with multiplicity of visits and remains exact even for a non-simple
parameterized path. A simple representative gives the ordinary crossing
number. -/
noncomputable def crossingTimes {T : Type*} [DecidableEq T]
    (B : Finset T) (Γ : Set ℂ) (β : T→ℂ) : Finset T := by
  classical
  exact B.filter (fun t=>β t∈Γ)

/-- All d true lifts collectively have exactly the original number of old
star crossing times. For a periodic critical petal all d are periodic,
so minimizing among them decreases any positive crossing count. The
theorem does not assume their endpoint petals are periodic. -/
theorem actual_periodic_lift_crossing_sum {T : Type*} [DecidableEq T]
    {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X : Set ℂ} (hX : BijOn (criticalIter d c) X X) (hcX : c∉X)
    (α : T→ℂ) (β : Fin d→T→ℂ) (hα : ∀ t,α t≠c)
    (hβ : ∀ j t,criticalIter d c (β j t)=α t)
    (hi : ∀ t,Injective (fun j=>β j t))
    (B : Finset T) (hB : ∀ t,t∈B↔α t∈oldCuts d hd c X) :
    ∑ j : Fin d,(crossingTimes B (oldCuts d hd c X) (β j)).card=B.card := by
  classical
  let Γ := oldCuts d hd c X
  let C : Fin d→Finset T := fun j=>crossingTimes B Γ (β j)
  have hC : ∀ j t,t∈C j↔t∈B∧β j t∈Γ := by
    intro j t
    exact Finset.mem_filter
  have hDis : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint C := by
    intro i hi' j hj' hij
    apply Finset.disjoint_left.mpr
    intro t ht_i ht_j
    have e : β i t=β j t := old_cut_injOn hd hc hX hcX
      ((hC i t).mp ht_i).2 ((hC j t).mp ht_j).2 ((hβ i t).trans (hβ j t).symm)
    exact hij (hi t e)
  have hU : Finset.univ.biUnion C=B := by
    ext t
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨j,_,hj⟩; exact ((hC j t).mp hj).1
    · intro ht
      obtain ⟨z,hz,_⟩ := unique_old_star_preimage hd hc hX hcX ((hB t).mp ht)
      obtain ⟨j,hj⟩ := actual_d_distinct_fiber_exhaust (by omega : 0<d) c (α t) (hα t)
        (fun j=>β j t) (hi t) (fun j=>hβ j t) z hz.2
      exact ⟨j,Finset.mem_univ j,(hC j t).mpr ⟨ht,hj.symm ▸ hz.1⟩⟩
  have he := Finset.card_biUnion (s:=Finset.univ) hDis
  rw [hU] at he
  exact he.symm

/-- The selected actual lift has at most one d-th of the crossings.
A path with N intersections costs at most N/d after a critical-petal
round, with the exact local degree d, not the absolute return degree. -/
theorem actual_periodic_lift_crossing_reduction {T : Type*} [DecidableEq T]
    {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X : Set ℂ} (hX : BijOn (criticalIter d c) X X) (hcX : c∉X)
    (α : T→ℂ) (β : Fin d→T→ℂ) (hα : ∀ t,α t≠c)
    (hβ : ∀ j t,criticalIter d c (β j t)=α t)
    (hi : ∀ t,Injective (fun j=>β j t))
    (B : Finset T) (hB : ∀ t,t∈B↔α t∈oldCuts d hd c X) :
    ∃ j : Fin d,d*(crossingTimes B (oldCuts d hd c X) (β j)).card≤B.card := by
  classical
  let C := fun j : Fin d=>(crossingTimes B (oldCuts d hd c X) (β j)).card
  have he := actual_periodic_lift_crossing_sum hd hc hX hcX α β hα hβ hi B hB
  change ∑ j,C j=B.card at he
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image Finset.univ C hne
  refine ⟨j,?_⟩
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun (_ : Fin d)=>C j) (g:=C)
    (fun k hk=>hmin k hk)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,he] at h
  exact h

end GeneralMultibrot.ActualPeriodicLiftCrossingCount
