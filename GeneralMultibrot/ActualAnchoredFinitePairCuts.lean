/-
A genuine finite planar compact graph with pair cuts sharing a
physical connected core has the same-component relation determined
by all its pair cuts, provided their intersections are connected.
For actual ray stars that common core is the equipotential, and
all pairs in one star are based on the same anchor arm. This file
proves the topological implication and the exact anchored-arm
intersection condition using the verified Janiszewski theorem.
-/
module
public import GeneralMultibrot.PlanarTopologyFacts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualAnchoredFinitePairCuts
set_option maxHeartbeats 3000000

theorem finite_union_preconnected_common_point {ι:Type*} (s:Finset ι) (D:ι→Set ℂ)
    (hP:∀i∈s,IsPreconnected (D i)) {x:ℂ} (hx:∀i∈s,x∈D i) :
    IsPreconnected (⋃i∈s,D i):=by
  refine isPreconnected_of_forall_pair ?_
  intro y hy z hz
  obtain ⟨i,hi,hyD⟩:=mem_iUnion₂.mp hy
  obtain ⟨j,hj,hzD⟩:=mem_iUnion₂.mp hz
  let E:=D i∪D j
  have he:IsPreconnected E:=IsPreconnected.union x (hx i hi) (hx j hj) (hP i hi) (hP j hj)
  exact ⟨E,union_subset (fun w hw=>mem_iUnion₂.mpr ⟨i,hi,hw⟩) (fun w hw=>mem_iUnion₂.mpr ⟨j,hj,hw⟩),
    Or.inl hyD,Or.inr hzD,he⟩

theorem finite_cut_union_same_component_iff {ι:Type*} (s:Finset ι) (D:ι→Set ℂ)
    (hD:∀i∈s,IsCompact (D i)) {x:ℂ} (hx:∀i∈s,x∈D i)
    (hI:∀ i∈s,∀ j∈s,IsPreconnected (D i∩D j)) {z w:ℂ} :
    w∈connectedComponentIn (⋃i∈s,D i)ᶜ z↔
      ∀i∈s,w∈connectedComponentIn (D i)ᶜ z:=by
  classical
  constructor
  · intro h i hi
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr (fun v hv=>mem_iUnion₂.mpr ⟨i,hi,hv⟩)) h
  · revert hD hx hI
    induction s using Finset.induction_on with
    | empty=>
      intro hD hx hI hall
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty]
      exact isPreconnected_univ.subset_connectedComponentIn (mem_univ z) subset_rfl (mem_univ w)
    | @insert i s hi ih=>
      intro hD hx hI hall
      let U:=⋃j∈s,D j
      have hD':∀j∈s,IsCompact (D j):=fun j hj=>hD j (Finset.mem_insert_of_mem hj)
      have hU:IsCompact U:=s.isCompact_biUnion hD'
      have hUnion:⋃j∈insert i s,D j=D i∪U:=by simp [U,Finset.set_biUnion_insert]
      have hSame:w∈connectedComponentIn Uᶜ z:=ih hD' (fun j hj=>hx j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk=>hI j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        (fun j hj=>hall j (Finset.mem_insert_of_mem hj))
      have hSamei:w∈connectedComponentIn (D i)ᶜ z:=hall i (Finset.mem_insert_self _ _)
      have hInter:D i∩U=⋃j∈s,(D i∩D j):=by
        ext y
        constructor
        · rintro ⟨hy,hU⟩
          obtain ⟨j,hj,hyj⟩:=mem_iUnion₂.mp hU
          exact mem_iUnion₂.mpr ⟨j,hj,hy,hyj⟩
        · intro h
          obtain ⟨j,hj,hy,hyj⟩:=mem_iUnion₂.mp h
          exact ⟨hy,mem_iUnion₂.mpr ⟨j,hj,hyj⟩⟩
      have hInt:IsPreconnected (D i∩U):=by
        rw [hInter]
        exact finite_union_preconnected_common_point s _ (fun j hj=>hI i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj))
          (fun j hj=>⟨hx i (Finset.mem_insert_self _ _),hx j (Finset.mem_insert_of_mem hj)⟩)
      rw [hUnion]
      exact TauCeti.janiszewski (hD i (Finset.mem_insert_self _ _)).isClosed hU.isClosed
        (hD i (Finset.mem_insert_self _ _)).isBounded hU.isBounded hInt hSamei hSame

/-- Geometric interface for any actual finite family of simple ray
arms ending at the common outer circle and at a prescribed finite
vertex. Distinct arms have no intersections away from their shared
landing vertices. Each pair is anchored at a common first arm of its
star. Then its intersection with any other pair is connected. -/
theorem actual_anchored_pair_intersection {ι:Type*} (E:ι→Set ℂ) (v:ι→ℂ) (base:ι→ι)
    (R:Set ℂ) (hR:IsPreconnected R)
    (hE:∀i,IsPreconnected (E i)) (hTouch:∀i,(R∩E i).Nonempty)
    (hV:∀i,v i∈E i) (hBase:∀i,v (base i)=v i)
    (hSameBase:∀i j,v i=v j→base i=base j)
    (hMeet:∀i j,i≠j→E i∩E j⊆({v i}∩{v j}))
    (i j:ι):
    IsPreconnected ((R∪(E i∪E (base i)))∩(R∪(E j∪E (base j)))):=by
  classical
  by_cases hij:v i=v j
  · have hB:=hSameBase i j hij
    by_cases he:i=j
    · subst j
      rw [inter_self]
      rw [←union_assoc]
      have hTouch':((R∪E i)∩E (base i)).Nonempty:=by
        obtain ⟨z,hzR,hzE⟩:=hTouch (base i)
        exact ⟨z,Or.inl hzR,hzE⟩
      exact IsPreconnected.union' hTouch' (IsPreconnected.union' (hTouch i) hR (hE i)) (hE (base i))
    · have hEq:(R∪(E i∪E (base i)))∩(R∪(E j∪E (base j)))=R∪E (base i):=by
        rw [←hB]
        ext z
        constructor
        · rintro ⟨h,h'⟩
          by_cases hzR:z∈R
          · exact Or.inl hzR
          · rcases h.resolve_left hzR with hEi|hBi
            · rcases h'.resolve_left hzR with hEj|hBj
              · have hEqz:z=v i:=(hMeet i j he ⟨hEi,hEj⟩).1
                have hv:z=v (base i):=hEqz.trans (hBase i).symm
                exact Or.inr (hv.symm ▸ hV (base i))
              · exact Or.inr hBj
            · exact Or.inr hBi
        · rintro (h|h)
          · exact ⟨Or.inl h,Or.inl h⟩
          · exact ⟨Or.inr (Or.inr h),Or.inr (Or.inr h)⟩
      rw [hEq]
      exact IsPreconnected.union' (hTouch (base i)) hR (hE (base i))
  · have hEq:(R∪(E i∪E (base i)))∩(R∪(E j∪E (base j)))=R:=by
      ext z
      constructor
      · rintro ⟨h,h'⟩
        by_contra hzR
        have hIm(k l:ι)(hne:v k≠v l)(hk:z∈E k)(hl:z∈E l):False:=by
          have he:=hMeet k l (fun e=>hne (congrArg v e)) ⟨hk,hl⟩
          have h1:z=v k:=he.1
          have h2:z=v l:=he.2
          exact hne (h1.symm.trans h2)
        rcases h.resolve_left hzR with hEi|hBi <;> rcases h'.resolve_left hzR with hEj|hBj
        · exact hIm i j hij hEi hEj
        · exact hIm i (base j) (by rwa [hBase]) hEi hBj
        · exact hIm (base i) j (by rwa [hBase]) hBi hEj
        · exact hIm (base i) (base j) (by rwa [hBase,hBase]) hBi hBj
      · intro h
        exact ⟨Or.inl h,Or.inl h⟩
    rwa [hEq]

end GeneralMultibrot.ActualAnchoredFinitePairCuts
