/-
Private general-degree Multibrot. Actual AL 6.3 periodic lifts of
genuinely completed accessible physical arcs. Exhaust all d inverse
endpoints, prove the exact periodic selection (one noncritical or
all d critical), and exclude the entire closed selected path from
every nonperiodic fan attached at a forbidden physical tip. All
hypotheses refer to actual polynomial petals and actual arc values.
-/
module
public import GeneralMultibrot.ActualPeriodicAccessCriticalLanding
public import GeneralMultibrot.ActualPeriodicFanIncidence

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.ActualPeriodicLiftCrossingCount
open GeneralMultibrot.PolynomialCovering

/-- Every actual point-fiber is exhausted exactly by the d lifted
paths, including both physical endpoints. -/
theorem actual_d_path_lifts_exhaust {d : ℕ} (hd : 0<d) (c : ℂ)
    (α : C(I,ℂ)) (hα : ∀ t,α t≠c) :
    ∃ β : Fin d→C(I,ℂ),(∀ j t,criticalIter d c (β j t)=α t) ∧
      (∀ t,Injective (fun j=>β j t)) ∧
      ∀ t z,criticalIter d c z=α t→∃! j : Fin d,β j t=z := by
  obtain ⟨β,hβ,hi⟩ := actual_d_path_lifts hd c α hα
  refine ⟨β,hβ,hi,?_⟩
  intro t z hz
  obtain ⟨j,hj⟩ := actual_d_distinct_fiber_exhaust hd c (α t) (hα t)
    (fun j=>β j t) (hi t) (fun j=>hβ j t) z hz
  exact ⟨j,hj,fun i h=>hi t (h.trans hj.symm)⟩

/-- True inverse arc endpoints: a noncritical periodic petal has exactly
one lift, while the actual full inverse critical petal has all d true
lifts. The result uses the same family β of continuous physical lifts
at both the critical and noncritical cases. -/
theorem actual_periodic_access_lift_selection {d : ℕ} (hd : 0<d) (c : ℂ)
    (α : C(I,ℂ)) (hα : ∀ t,α t≠c) {Q R : Set ℂ} (hQ : α 0∈Q)
    (hMap : MapsTo (criticalIter d c) R Q) :
    ∃ β : Fin d→C(I,ℂ),(∀ j t,criticalIter d c (β j t)=α t) ∧
      (∀ t,Injective (fun j=>β j t)) ∧
      (BijOn (criticalIter d c) R Q→∃! j,β j 0∈R) ∧
      (R=(criticalIter d c) ⁻¹' Q→∀ j,β j 0∈R) := by
  obtain ⟨β,hβ,hi,hEx⟩ := actual_d_path_lifts_exhaust hd c α hα
  refine ⟨β,hβ,hi,?_,?_⟩
  · intro hBij
    obtain ⟨z,hz,hzEq⟩ := hBij.surjOn hQ
    obtain ⟨j,hj,hu⟩ := hEx 0 z hzEq
    have hjm : β j 0∈R := by rw [hj];exact hz
    refine ⟨j,hjm,?_⟩
    intro i hi'
    exact hu i (hBij.injOn hi' hz ((hβ i 0).trans hzEq.symm))
  · intro he j
    rw [he,mem_preimage,hβ]
    exact hQ

/-- Exact periodic inverse selection including a true critical inner
landing. The unique noncritical target petal must omit c, as the
actual petal decomposition ensures. A true full inverse critical
petal contains all d source endpoints whether or not they coincide
physically at 0. -/
theorem actual_periodic_access_lift_selection_all {d : ℕ} (hd : 0<d) (c : ℂ)
    (α : C(I,ℂ)) (hα : ∀ t : I,0<t→α t≠c) {Q R : Set ℂ} (hQ : α 0∈Q)
    (hMap : MapsTo (criticalIter d c) R Q) :
    ∃ β : Fin d→C(I,ℂ),(∀ j t,criticalIter d c (β j t)=α t)∧
      (∀ t : I,0<t→Injective (fun j=>β j t))∧
      (c∉Q→BijOn (criticalIter d c) R Q→∃! j,β j 0∈R)∧
      (R=(criticalIter d c) ⁻¹' Q→∀ j,β j 0∈R) := by
  by_cases h : α 0=c
  · obtain ⟨β,hβ,_,hi⟩ := actual_d_access_lifts_critical_end hd c α h hα
    refine ⟨β,hβ,hi,fun hc _=>False.elim (hc (h ▸ hQ)),?_⟩
    intro he j
    rw [he,mem_preimage,hβ]
    exact hQ
  · have he : ∀ t : I,α t≠c := by
      intro t
      by_cases ht : t=0
      · rwa [ht]
      · exact hα t (by
          change 0<(t:ℝ)
          exact lt_of_le_of_ne t.2.1 (fun e=>ht (Subtype.ext e.symm)))
    obtain ⟨β,hβ,hi,hNon,hCrit⟩ := actual_periodic_access_lift_selection hd c α he hQ hMap
    exact ⟨β,hβ,fun t _=>hi t,fun _=>hNon,hCrit⟩

/-- The **whole closed** periodic lift, including its actual accessible
endpoint, is disjoint from the actual nonperiodic fan. The target
arc avoids the old bush except at its inner endpoint; that endpoint
avoids the images of all physical fan attachments in the periodic
bush. This is the exact input to the finite/infinite fan-junction
replacement of AL 6.3. -/
theorem actual_periodic_closed_lift_avoids_fan {d : ℕ} {c : ℂ}
    (α β : C(I,ℂ)) (hβ : ∀ t,criticalIter d c (β t)=α t)
    {C Z F : Set ℂ} (hFan : MapsTo (criticalIter d c) F Z)
    (hαout : ∀ t∈Ioc (0:I) 1,α t∉Z)
    (hβ0 : β 0∈C) (hSafe : α 0∉criticalIter d c '' (C∩F)) :
    Disjoint (range β) F := by
  rw [disjoint_left]
  rintro z ⟨t,rfl⟩ ht
  by_cases he : t=0
  · subst t
    exact hSafe ⟨β 0,⟨hβ0,ht⟩,hβ 0⟩
  · have hPos : (0:I)<t := by
      change 0<(t:ℝ)
      exact lt_of_le_of_ne t.2.1 (fun h=>he (Subtype.ext h.symm))
    exact hαout _ ⟨hPos,unitInterval.le_one _⟩ ((hβ t) ▸ hFan ht)

/-- The closed lift selection disjointness is preserved for each true
horizontal inverse path in the interior, since their actual
polynomial images in the target are disjoint. -/
theorem actual_periodic_lift_avoids_all_inverse_arcs {d : ℕ} {c : ℂ}
    {κ : Type*} (α β : C(I,ℂ)) (γ : κ→C(I,ℂ))
    (hβ : ∀ t,criticalIter d c (β t)=α t)
    {D : Set ℂ} (hAvoid : Disjoint (α '' Ioo (0:I) 1) D)
    (hγ : ∀ j t,t∈Ioo (0:I) 1→criticalIter d c (γ j t)∈D) :
    Disjoint (β '' Ioo (0:I) 1) (⋃ j,γ j '' Ioo (0:I) 1) := by
  rw [disjoint_left]
  rintro z ⟨t,ht,rfl⟩ hz
  obtain ⟨j,s,hs,he⟩ := mem_iUnion.mp hz
  have h := hγ j s hs
  rw [he,hβ] at h
  exact disjoint_left.mp hAvoid ⟨t,ht,rfl⟩ h

end GeneralMultibrot.ActualPeriodicLiftCrossingCount
