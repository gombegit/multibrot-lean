/-
Fullness of actual open and compact polynomial preimage components.
This supplies a topological replacement for some phase-domain
straightening arguments in the little-cycle nonseparation proof.
-/
module
public import GeneralMultibrot.LittleCycleFullness
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleCycleFullness
open Classical
namespace GeneralMultibrot.ActualPreimageFullness

set_option maxHeartbeats 1500000

/-- Images of bounded open neighborhoods whose frontier maps into a
    bounded full set cannot leave that full set. -/
theorem image_inside_full_of_frontier {F : ℂ → ℂ} (hF : Continuous F) (hFo : IsOpenMap F)
    {O V : Set ℂ} (hOc : IsCompact (closure O))
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (hmap : MapsTo F (frontier O) V) : MapsTo F O V := by
  have hcl : closure (F '' O) ⊆ F '' closure O ∪ ∅ := by
    rw [union_empty]
    exact closure_minimal (image_mono subset_closure) (hOc.image hF).isClosed
  have hFr : frontier (F '' O) ⊆ F '' frontier O := by
    simpa using TauCeti.frontier_image_subset_of_closure_subset hFo hcl
  have hFrV := hFr.trans hmap.image_subset
  have hB : Bornology.IsBounded (F '' O) := (hOc.image hF).isBounded.subset (image_mono subset_closure)
  have hsub := TauCeti.subset_filledHull_of_frontier_subset hB hFrV
  rw [TauCeti.filledHull_eq_self hVf (unbounded_compl_of_bounded hVb)] at hsub
  exact fun z hz => hsub ⟨z,hz,rfl⟩

/-- A bounded component of a preimage of a bounded full open set, under
    a genuine continuous open map, is full. The complement's possible
    bounded compact component is cut out by a bounded open neighborhood
    whose frontier lies in the source; its image is trapped by fullness. -/
theorem open_preimage_component_full {F : ℂ → ℂ} (hF : Continuous F) (hFo : IsOpenMap F)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    {a : ℂ} (hUb : Bornology.IsBounded (connectedComponentIn (F ⁻¹' V) a)) :
    IsPreconnected (connectedComponentIn (F ⁻¹' V) a)ᶜ := by
  let U := connectedComponentIn (F ⁻¹' V) a
  have hUo : IsOpen U := (hVo.preimage hF).connectedComponentIn
  have hUm : MapsTo F U V := connectedComponentIn_subset _ _
  refine compl_preconnected_of_all_components_unbounded hUb ?_
  intro x hx hHb
  have hHc : IsCompact (connectedComponentIn Uᶜ x) :=
    isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn hHb
  obtain ⟨O,hOo,hHO,hOc,hfrdis⟩ :=
    hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hHc
  have hxO : x ∈ O := hHO (mem_connectedComponentIn hx)
  have hfrU : frontier O ⊆ U := fun z hz => by
    by_contra h
    exact disjoint_left.mp hfrdis hz h
  have hOm : MapsTo F O V := image_inside_full_of_frontier hF hFo hOc hVb hVf (fun z hz => hUm (hfrU hz))
  let W := connectedComponentIn O x
  have hWo : IsOpen W := hOo.connectedComponentIn
  have hxW : x ∈ W := mem_connectedComponentIn hxO
  have hWO : W ⊆ O := connectedComponentIn_subset _ _
  have hWb : Bornology.IsBounded W := hOc.isBounded.subset (hWO.trans subset_closure)
  have hWne : W ≠ univ := fun hh => NormedSpace.unbounded_univ ℝ ℂ (hh ▸ hWb)
  obtain ⟨q,hq⟩ := nonempty_frontier_iff.mpr ⟨⟨x,hxW⟩,hWne⟩
  have hqfrO : q ∈ frontier O := by
    have hclW : closure W ⊆ W ∪ Oᶜ := by
      simpa [W] using CutTopology.closure_comp hOo.isClosed_compl x
    rw [hOo.frontier_eq]
    exact ⟨closure_mono hWO hq.1,(hclW hq.1).resolve_left
      (fun h => hq.2 (hWo.interior_eq.symm ▸ h))⟩
  have hqU := hfrU hqfrO
  obtain ⟨w,hwU,hwW⟩ := mem_closure_iff.mp hq.1 U hUo hqU
  have hWR : W ⊆ F ⁻¹' V := fun z hz => hOm (hWO hz)
  have hWU := (isPreconnected_connectedComponentIn : IsPreconnected W).subset_connectedComponentIn hwW hWR
  rw [← connectedComponentIn_eq hwU] at hWU
  exact hx (hWU hxW)

/-- A compact connected component of the preimage of a compact full set is
    full. Unlike the open case, here the complementary bounded hole itself
    is open and can be filled directly. -/
theorem compact_preimage_component_full {F : ℂ → ℂ} (hF : Continuous F) (hFo : IsOpenMap F)
    {V : Set ℂ} (hV : IsCompact V) (hVf : IsPreconnected Vᶜ)
    {a : ℂ} (hUb : Bornology.IsBounded (connectedComponentIn (F ⁻¹' V) a)) :
    IsPreconnected (connectedComponentIn (F ⁻¹' V) a)ᶜ := by
  let U := connectedComponentIn (F ⁻¹' V) a
  have hUc : IsClosed U := (hV.isClosed.preimage hF).connectedComponentIn
  have hUm : MapsTo F U V := connectedComponentIn_subset _ _
  refine compl_preconnected_of_all_components_unbounded hUb ?_
  intro x hx hHb
  let H := connectedComponentIn Uᶜ x
  have hHo : IsOpen H := hUc.isOpen_compl.connectedComponentIn
  have hHc : IsCompact (closure H) := hHb.isCompact_closure
  have hxH : x ∈ H := mem_connectedComponentIn hx
  have hclH : closure H ⊆ H ∪ U := by
    simpa [H] using CutTopology.closure_comp hUc x
  have hfrU : frontier H ⊆ U := fun z hz =>
    (hclH hz.1).resolve_left (fun h => hz.2 (hHo.interior_eq.symm ▸ h))
  have hHm : MapsTo F H V := image_inside_full_of_frontier hF hFo hHc hV.isBounded hVf
    (fun z hz => hUm (hfrU hz))
  have hclm := hHm.closure_left hF hV.isClosed
  have hHne : H ≠ univ := fun hh => NormedSpace.unbounded_univ ℝ ℂ (hh ▸ hHb)
  obtain ⟨q,hq⟩ := nonempty_frontier_iff.mpr ⟨⟨x,hxH⟩,hHne⟩
  have hqU := hfrU hq
  have hUcl := (isPreconnected_connectedComponentIn : IsPreconnected H).closure.subset_connectedComponentIn hq.1
    (show closure H ⊆ F ⁻¹' V from hclm)
  rw [← connectedComponentIn_eq hqU] at hUcl
  exact hx (hUcl (subset_closure hxH))

/-- Source and target component fullness are genuine consequences of
    boundedness and actual polynomial preimages in all degrees. -/
theorem actual_return_source_full {d n : ℕ} (hd : 2 ≤ d) {c a : ℂ}
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ) :
    IsPreconnected (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a)ᶜ :=
  open_preimage_component_full (return_continuous d c n) (iterate_isOpenMap hd c n) hVo hVb hVf
    ((iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _))

/-- If the actual little fill is connected, each actual forward phase is
    a compact connected component of the corresponding backward preimage.
    This uses only return invariance and the exact membership equation,
    not injectivity assertions or any degree-two model. -/
theorem little_phase_component {d n : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (L : LittleReturn d c n) (hK : IsPreconnected (littleFill L))
    {i : ℕ} (hi : i ≤ n) {a : ℂ} (ha : a ∈ (criticalIter d c)^[i] '' littleFill L) :
    (criticalIter d c)^[i] '' littleFill L =
      connectedComponentIn (((criticalIter d c)^[n-i]) ⁻¹' littleFill L) a := by
  let G := (criticalIter d c)^[i]
  let H := (criticalIter d c)^[n-i]
  let F := (criticalIter d c)^[n]
  let K := littleFill L
  let P := G '' K
  let O := G '' L.U
  let R := H ⁻¹' K
  have hcomp (z : ℂ) : H (G z) = F z := by
    change ((criticalIter d c)^[n-i]) (((criticalIter d c)^[i]) z) = (criticalIter d c)^[n] z
    rw [← iterate_add_apply,Nat.sub_add_cancel hi]
  have hPR : P ⊆ R := by
    rintro _ ⟨z,hz,rfl⟩
    change H (G z) ∈ K
    rw [hcomp]
    exact littleFill_return_invariant L hz
  have hP : IsCompact P := (littleFill_isCompact L).image (return_continuous d c i)
  have hPc : IsPreconnected P := hK.image _ (return_continuous d c i).continuousOn
  have hOo : IsOpen O := iterate_isOpenMap hd c i _ L.Uopen
  have he : P = O ∩ R := by
    ext w; constructor
    · intro hw; exact ⟨image_mono (littleFill_subset_U L) hw,hPR hw⟩
    · rintro ⟨⟨z,hz,rfl⟩,hR⟩
      have hFz : F z ∈ K := by change H (G z) ∈ K at hR; rwa [hcomp] at hR
      refine ⟨z,?_,rfl⟩
      intro j
      cases j with
      | zero => simpa using hz
      | succ j =>
        rw [iterate_succ_apply]
        exact hFz j
  have hsub := hPc.subset_connectedComponentIn ha hPR
  refine subset_antisymm hsub ?_
  have hc : IsPreconnected (connectedComponentIn R a) := isPreconnected_connectedComponentIn
  have hC : connectedComponentIn R a ⊆ R := connectedComponentIn_subset _ _
  have hcover : connectedComponentIn R a ⊆ O ∪ Pᶜ := fun z hz => by
    by_cases h : z∈P
    · exact Or.inl (he ▸ h).1
    · exact Or.inr h
  -- Restrict disjointness to R: inside R, O has exactly the compact P trace.
  have haP : a ∈ P := ha
  have haO : a ∈ O := (show a ∈ O ∩ R by rwa [← he]).1
  intro z hz
  change z ∈ P
  by_contra hnot
  obtain ⟨w,hwC,hwOP⟩ := hc O Pᶜ hOo hP.isClosed.isOpen_compl hcover
    ⟨a,mem_connectedComponentIn (hPR haP),haO⟩ ⟨z,hz,hnot⟩
  have hwP : w ∈ P := by rw [he]; exact ⟨hwOP.1,hC hwC⟩
  exact hwOP.2 hwP

/-- Full target, connected actual little fill, and one-point phase contact
    suffice for the nonseparation hypothesis of the little-cycle density
    theorem. Each compact forward phase is full by actual backward
    component fullness, not by a presumed hybrid model. -/
theorem littleCycle_full_of_source_and_touch {d n : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (L : LittleReturn d c n) (hU : IsPreconnected L.Uᶜ)
    (hK : IsPreconnected (littleFill L)) (b : ℕ → ℂ)
    (hTouch : ∀ i k, i < k → k < n →
      ∀ z ∈ ((criticalIter d c)^[i] '' littleFill L) ∩ ((criticalIter d c)^[k] '' littleFill L), z=b k) :
    IsPreconnected (littleCycle L)ᶜ := by
  let S := fun i => (criticalIter d c)^[i] '' littleFill L
  have hS : ∀ i < n, IsCompact (S i) := fun i _ => (littleFill_isCompact L).image (return_continuous d c i)
  have hKFull := littleFill_full_of_source_full hd L hU
  have hSF : ∀ i < n, IsPreconnected (S i)ᶜ := by
    intro i hi
    by_cases hne : (S i).Nonempty
    · obtain ⟨a,ha⟩ := hne
      have he := little_phase_component hd L hK hi.le ha
      rw [show S i = _ from he]
      refine compact_preimage_component_full (return_continuous d c (n-i))
        (iterate_isOpenMap hd c (n-i)) (littleFill_isCompact L) hKFull ?_
      rw [← he]
      exact (hS i hi).isBounded
    · rw [Set.not_nonempty_iff_eq_empty.mp hne,compl_empty]
      exact isPreconnected_univ
  exact (finite_marked_union_full S b n hS hSF hTouch).2

end GeneralMultibrot.ActualPreimageFullness
