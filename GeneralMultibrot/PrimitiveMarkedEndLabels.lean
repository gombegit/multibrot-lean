/-
SPDX-License-Identifier: Apache-2.0
Concrete marked lifted end-region bookkeeping, preserving genuine labels
in unions of disjoint open physical collars, initial/final tail capture,
and exact arbitrary-middle lift parametrization. These are topology facts
about actual universal covering preimages, not abstract class assumptions.
-/
module
public import GeneralMultibrot.PrimitiveSplitHorizontal
public import GeneralMultibrot.PrimitiveNestedCollars

@[expose] public section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.PrimitiveHomotopyLiftEnds GeneralMultibrot.PrimitiveSplitHorizontal
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveNestedCollars

namespace GeneralMultibrot.PrimitiveMarkedEndLabels
noncomputable section
set_option maxHeartbeats 5000000

/-- A component of a disjoint union of actual open regions which meets
one region is its component in that same region. -/
theorem component_disjoint_open_union {ι : Type*} (U : ι→Set ℂ)
    (hU : ∀ i,IsOpen (U i)) (hd : ∀ i j,i≠j→Disjoint (U i) (U j))
    {i : ι} {x : ℂ} (hx : x∈U i) :
    connectedComponentIn (⋃ j,U j) x=connectedComponentIn (U i) x := by
  let C := connectedComponentIn (⋃ j,U j) x
  let R := ⋃ j : {j : ι//j≠i},U j
  have hRo : IsOpen R := isOpen_iUnion fun j=>hU j
  have hRd : Disjoint (U i) R := by
    refine disjoint_left.2 ?_
    intro z hz hr
    obtain ⟨j,hj⟩ := mem_iUnion.1 hr
    exact disjoint_left.1 (hd i j (fun h=>j.property h.symm)) hz hj
  have hUnion : (⋃ j,U j)=U i∪R := by
    ext z;constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.1 h
      by_cases he : j=i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
    · rintro (h|h)
      · exact mem_iUnion.2 ⟨i,h⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.1 h;exact mem_iUnion.2 ⟨j.val,hj⟩
  have hCx : x∈C := mem_connectedComponentIn (mem_iUnion.2 ⟨i,hx⟩)
  have hCC : C⊆U i∪R := hUnion ▸ connectedComponentIn_subset _ _
  have hCS : C⊆U i := isPreconnected_connectedComponentIn.subset_left_of_subset_union (hU i) hRo hRd hCC ⟨x,hCx,hx⟩
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hCx hCS) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
    ((connectedComponentIn_subset _ _).trans (subset_iUnion U i))

/-- Any two points in a genuine component of an open planar region admit
an actual path inside that same region. -/
theorem joined_in_open_component {O : Set ℂ} (hO : IsOpen O) {a x y : ℂ}
    (hx : x∈connectedComponentIn O a) (hy : y∈connectedComponentIn O a) : JoinedIn O x y := by
  have hpc : IsPathConnected (connectedComponentIn O a) := hO.connectedComponentIn.isConnected_iff_isPathConnected.1
    ⟨⟨x,hx⟩,isPreconnected_connectedComponentIn⟩
  exact (hpc.joinedIn x hx y hy).mono (connectedComponentIn_subset _ _)

/-- A projected true horizontal lower-end reaches any neighborhood of its
actual finite lower endpoint, uniformly for sufficiently negative time. -/
theorem initial_lower_neighborhood (b : C(unitInterval,ℂ)) {O : Set ℂ} (hO : IsOpen O) (hb : b 0∈O) :
    ∃ m : ℝ,∀ t≤m,b (unitInterval.sigmoid t)∈O :=
  eventually_atBot.1 ((b.continuous.tendsto 0).comp unitInterval.tendsto_sigmoid_atBot |>.eventually (hO.mem_nhds hb))

theorem initial_upper_neighborhood (b : C(unitInterval,ℂ)) {O : Set ℂ} (hO : IsOpen O) (hb : b 1∈O) :
    ∃ m : ℝ,∀ t≥m,b (unitInterval.sigmoid t)∈O :=
  eventually_atTop.1 ((b.continuous.tendsto 1).comp unitInterval.tendsto_sigmoid_atTop |>.eventually (hO.mem_nhds hb))

theorem tail_lower_component {L : ℝ→ℂ} (hL : Continuous L) {O : Set ℂ} {m : ℝ}
    (h : ∀ t≤m,L t∈O) : ∀ t≤m,L t∈connectedComponentIn O (L m) := by
  let S := L '' Iic m
  have hs : IsPreconnected S := isPreconnected_Iic.image L hL.continuousOn
  have hSO : S⊆O := by rintro _ ⟨t,ht,rfl⟩;exact h t ht
  have hSm : L m∈S := ⟨m,le_rfl,rfl⟩
  exact fun t ht=>hs.subset_connectedComponentIn hSm hSO ⟨t,ht,rfl⟩

theorem tail_upper_component {L : ℝ→ℂ} (hL : Continuous L) {O : Set ℂ} {m : ℝ}
    (h : ∀ t≥m,L t∈O) : ∀ t≥m,L t∈connectedComponentIn O (L m) := by
  let S := L '' Ici m
  have hs : IsPreconnected S := isPreconnected_Ici.image L hL.continuousOn
  have hSO : S⊆O := by rintro _ ⟨t,ht,rfl⟩;exact h t ht
  have hSm : L m∈S := ⟨m,le_rfl,rfl⟩
  exact fun t ht=>hs.subset_connectedComponentIn hSm hSO ⟨t,ht,rfl⟩

/-- Every actual horizontal proper path has a continuous lift of its open
interior after sigmoid proper-time parameterization. -/
theorem initial_horizontal_lift {D : Set ℂ} {P : ℂ→↥(Dᶜ)} (hP : IsCoveringMap P) (hPs : Surjective P)
    (b : C(unitInterval,ℂ)) (hb : HorizontalProper D b) :
    ∃ L : ℝ→ℂ,Continuous L ∧ ∀ t,(P (L t):ℂ)=b (unitInterval.sigmoid t) := by
  let f : C(ℝ,↥(Dᶜ)) := ⟨fun t=>⟨b (unitInterval.sigmoid t),hb.2.2 _ (ne_of_gt (unitInterval.sigmoid_pos t)) (ne_of_lt (unitInterval.sigmoid_lt_one t))⟩,
    (b.continuous.comp unitInterval.continuous_sigmoid).subtype_mk _⟩
  obtain ⟨a,ha⟩ := hPs (f 0)
  obtain ⟨L,hL,hLu⟩ := hP.existsUnique_continuousMap_lifts f 0 a ha
  exact ⟨L,L.continuous,fun t=>congrArg Subtype.val (congrFun hL.2 t)⟩

/-- The inverse proper time parameter of any strict interior t in the unit
interval. -/
def logit (t : unitInterval) : ℝ := -Real.log ((t:ℝ)⁻¹-1)

theorem sigmoid_logit {t : unitInterval} (h0 : 0<t) (h1 : t<1) : unitInterval.sigmoid (logit t)=t := by
  apply Subtype.ext
  have h : 0<(t:ℝ)⁻¹-1 := by rw [sub_pos,one_lt_inv_iff₀];exact ⟨h0,h1⟩
  exact (by simp [logit,Real.sigmoid_def,Real.exp_log h] : Real.sigmoid (logit t)=(t:ℝ))

theorem logit_sigmoid (t : ℝ) : logit (unitInterval.sigmoid t)=t :=
  unitInterval.sigmoid_injective (sigmoid_logit (unitInterval.sigmoid_pos _) (unitInterval.sigmoid_lt_one _))

/-- True compact truncation lifted from the original proper-time lift,
whose two endpoints are the actual chosen truncation lift points. -/
def truncationLift (L : ℝ→ℂ) (hL : Continuous L) {m n : ℝ} (hmn : m≤n) : C(unitInterval,ℂ) := by
  let u := unitInterval.sigmoid m
  let v := unitInterval.sigmoid n
  have hu0 : 0<u := unitInterval.sigmoid_pos _
  have hv1 : v<1 := unitInterval.sigmoid_lt_one _
  have huv : u≤v := unitInterval.sigmoid_monotone hmn
  have hpos (t : unitInterval) : 0<travel u v t := hu0.trans_le (travel_bounds huv).1
  have hlt (t : unitInterval) : travel u v t<1 := (travel_bounds huv).2.trans_lt hv1
  have hC : Continuous (fun t : unitInterval=>((travel u v t:unitInterval):ℝ)) := continuous_subtype_val.comp (travel_cont_time _ _)
  have hInv : Continuous (fun t : unitInterval=>((travel u v t:unitInterval):ℝ)⁻¹) := hC.inv₀ (fun t=>ne_of_gt (show 0<(travel u v t:ℝ) from hpos t))
  have hlog : Continuous (fun t : unitInterval=>logit (travel u v t)) :=
    ((hInv.sub continuous_const).log (fun t=>ne_of_gt (by
      have h1 : (travel u v t:ℝ)<1 := hlt t
      have h0 : 0<(travel u v t:ℝ) := hpos t
      change 0<(travel u v t:ℝ)⁻¹-1
      rw [sub_pos,one_lt_inv_iff₀]
      exact ⟨h0,h1⟩))).neg
  exact ⟨fun t=>L (logit (travel u v t)),hL.comp hlog⟩

theorem truncationLift_zero (L : ℝ→ℂ) (hL : Continuous L) {m n : ℝ} (hmn : m≤n) : truncationLift L hL hmn 0=L m := by
  change L (logit (travel (unitInterval.sigmoid m) (unitInterval.sigmoid n) 0))=_
  rw [travel_zero,logit_sigmoid]

theorem truncationLift_one (L : ℝ→ℂ) (hL : Continuous L) {m n : ℝ} (hmn : m≤n) : truncationLift L hL hmn 1=L n := by
  change L (logit (travel (unitInterval.sigmoid m) (unitInterval.sigmoid n) 1))=_
  rw [travel_one,logit_sigmoid]

theorem truncationLift_projection {D : Set ℂ} {P : ℂ→↥(Dᶜ)} {b : C(unitInterval,ℂ)}
    {L : ℝ→ℂ} (hL : Continuous L) (hLP : ∀ t,(P (L t):ℂ)=b (unitInterval.sigmoid t))
    {m n : ℝ} (hmn : m≤n) (t : unitInterval) :
    (P (truncationLift L hL hmn t):ℂ)=truncate b (unitInterval.sigmoid m) (unitInterval.sigmoid n) t := by
  change (P (L (logit (travel (unitInterval.sigmoid m) (unitInterval.sigmoid n) t))):ℂ)=b (travel (unitInterval.sigmoid m) (unitInterval.sigmoid n) t)
  rw [hLP,sigmoid_logit ((unitInterval.sigmoid_pos m).trans_le (travel_bounds (unitInterval.sigmoid_monotone hmn)).1)
    ((travel_bounds (unitInterval.sigmoid_monotone hmn)).2.trans_lt (unitInterval.sigmoid_lt_one n))]

/-- Actual closed collar includes the whole low truncation, including its
physical boundary landing, whenever the sigmoid tail stays in the collar. -/
theorem lower_truncation_closed {N : Set ℂ} (hN : IsClosed N) (b : C(unitInterval,ℂ)) {m : ℝ}
    (h : ∀ t≤m,b (unitInterval.sigmoid t)∈N) : ∀ t,truncate b 0 (unitInterval.sigmoid m) t∈N := by
  have hb0 : b 0∈N := hN.mem_of_tendsto ((b.continuous.tendsto 0).comp unitInterval.tendsto_sigmoid_atBot) (eventually_atBot.2 ⟨m,h⟩)
  intro t
  let v := travel 0 (unitInterval.sigmoid m) t
  change b v∈N
  by_cases hv : v=0
  · simpa [hv] using hb0
  have hv0 : 0<v := lt_of_le_of_ne (show 0≤v from v.property.1) (Ne.symm hv)
  have hv1 : v<1 := (travel_bounds (unitInterval.sigmoid_pos m).le).2.trans_lt (unitInterval.sigmoid_lt_one m)
  have hy : logit v≤m := unitInterval.sigmoid_le_iff.1 (by rw [sigmoid_logit hv0 hv1];exact (travel_bounds (unitInterval.sigmoid_pos m).le).2)
  simpa only [sigmoid_logit hv0 hv1] using h _ hy

theorem upper_truncation_closed {N : Set ℂ} (hN : IsClosed N) (b : C(unitInterval,ℂ)) {m : ℝ}
    (h : ∀ t≥m,b (unitInterval.sigmoid t)∈N) : ∀ t,truncate b (unitInterval.sigmoid m) 1 t∈N := by
  have hb1 : b 1∈N := hN.mem_of_tendsto ((b.continuous.tendsto 1).comp unitInterval.tendsto_sigmoid_atTop) (eventually_atTop.2 ⟨m,h⟩)
  intro t
  let v := travel (unitInterval.sigmoid m) 1 t
  change b v∈N
  by_cases hv : v=1
  · simpa [hv] using hb1
  have hv0 : 0<v := (unitInterval.sigmoid_pos m).trans_le (travel_bounds (unitInterval.sigmoid_lt_one m).le).1
  have hv1 : v<1 := lt_of_le_of_ne (show v≤1 from v.property.2) hv
  have hy : m≤logit v := unitInterval.sigmoid_le_iff.1 (by rw [sigmoid_logit hv0 hv1];exact (travel_bounds (unitInterval.sigmoid_lt_one m).le).1)
  simpa only [sigmoid_logit hv0 hv1] using h _ hy

end
end GeneralMultibrot.PrimitiveMarkedEndLabels
