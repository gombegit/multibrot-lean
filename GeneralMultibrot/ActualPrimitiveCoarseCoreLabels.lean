/- A single finite top family labels every genuinely older ORIGINAL
preimage core. At no point are positive smoothing disks assumed to be
invariant under f. The exact relative-clopen step implies that every
old level consists of whole labels in the same top inverse family. -/
module
public import GeneralMultibrot.ActualPrimitiveCoreNesting
public import GeneralMultibrot.PrimitiveKahnSourcePaths
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.ActualPrimitiveCoreNesting
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveCoarseCoreLabels
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {d p:ℕ}[NeZero p]{c:ℂ}{U:Set ℂ}{K:Fin p→Set ℂ}
local notation "D"=>coreLevel (d:=d) (c:=c) (K:=K)
variable (M:PolynomialPhaseNeighborhoods d p c U K)

theorem actual_coreLevel_mono (M:PolynomialPhaseNeighborhoods d p c U K):Monotone D:=by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨O,_,h⟩:=actual_coreLevel_relative_open M n
  rw [h]
  exact inter_subset_left

theorem actual_core_component_to_level (M:PolynomialPhaseNeighborhoods d p c U K) (hK:∀i,IsClosed (K i))
    {n N:ℕ}(h:n≤N){x:ℂ}(hx:x∈D n):
    connectedComponentIn (D n) x=connectedComponentIn (D N) x:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  induction k with
  | zero=>simp
  | succ k ih=>
    exact (ih (Nat.le_add_right _ _)).trans (actual_core_component_step M hK (n+k)
      (actual_coreLevel_mono M (Nat.le_add_right _ _) hx))

variable {I:Type}[Finite I]{N:ℕ}(G:I→Set ℂ)
variable (hGc:∀i,IsClosed (G i))(hGconn:∀i,IsPreconnected (G i))
variable (hGdis:Pairwise (Disjoint on G))(hGtop:D N=⋃i,G i)

/-- Every member of an actual finite top-level compact connected
partition is literally the whole top connected component it labels. -/
theorem actual_top_core_component (G:I→Set ℂ)
    (hGc:∀i,IsClosed (G i))(hGconn:∀i,IsPreconnected (G i))
    (hGdis:Pairwise (Disjoint on G))(hGtop:D N=⋃i,G i)(i:I){x:ℂ}(hx:x∈G i):
    connectedComponentIn (D N) x=G i:=by
  let B:=⋃j:{j:I//j≠i},G j.val
  have hBc:IsClosed B:=isClosed_iUnion_of_finite (fun j=>hGc j.val)
  have hDis:Disjoint (G i) B:=by
    refine disjoint_left.2 ?_
    intro z hzi hzB
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzB
    exact disjoint_left.1 (hGdis (Ne.symm j.property)) hzi hj
  have hCover:D N⊆G i∪B:=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hGtop▸hz)
    by_cases he:j=i
    · exact Or.inl (he▸hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
  have hSub:G i⊆D N:=fun z hz=>hGtop.symm▸mem_iUnion.2 ⟨i,hz⟩
  have hxTop:x∈D N:=hSub hx
  refine subset_antisymm ?_ ((hGconn i).subset_connectedComponentIn hx hSub)
  apply GeneralMultibrot.PrimitiveKahnSource.stay (hGc i) hBc hDis isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hCover)
  exact ⟨x,mem_connectedComponentIn hxTop,hx⟩

def oldLabels (G:I→Set ℂ)(t:ℕ):Set I:={i|G i⊆D t}

/-- A selected original component cannot partially belong to an older
level: it is wholly older or wholly disjoint from that actual core.
The partition marks are independent of the positive smoothing scale. -/
theorem actual_old_label_dichotomy (M:PolynomialPhaseNeighborhoods d p c U K) (G:I→Set ℂ)
    (hGc:∀i,IsClosed (G i))(hGconn:∀i,IsPreconnected (G i))
    (hGdis:Pairwise (Disjoint on G))(hGtop:D N=⋃i,G i)(hK:∀i,IsClosed (K i)){t:ℕ}(ht:t≤N)(i:I):
    G i⊆D t∨Disjoint (G i) (D t):=by
  by_cases h:(G i∩D t).Nonempty
  · obtain ⟨x,hx,hxt⟩:=h
    left
    rw [←actual_top_core_component G hGc hGconn hGdis hGtop i hx,
      ←actual_core_component_to_level M hK ht hxt]
    exact connectedComponentIn_subset _ _
  · right
    exact disjoint_left.2 (fun z hz hzt=>h ⟨z,hz,hzt⟩)

/-- Exact actual older union, with no invented combinatorial labels. -/
theorem actual_old_core_union (M:PolynomialPhaseNeighborhoods d p c U K) (G:I→Set ℂ)
    (hGc:∀i,IsClosed (G i))(hGconn:∀i,IsPreconnected (G i))
    (hGdis:Pairwise (Disjoint on G))(hGtop:D N=⋃i,G i)(hK:∀i,IsClosed (K i)){t:ℕ}(ht:t≤N):
    D t=⋃i∈oldLabels (d:=d) (c:=c) (K:=K) G t,G i:=by
  ext z
  constructor
  · intro hz
    have hzN: z∈D N:=actual_coreLevel_mono M ht hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hGtop▸hzN)
    have hG:=actual_old_label_dichotomy M G hGc hGconn hGdis hGtop hK ht i
    rcases hG with hO|hD
    · exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hO,hi⟩⟩
    · exact False.elim (disjoint_left.1 hD hi hz)
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨hiO,hiG⟩:=mem_iUnion.1 hi
    exact hiO hiG

/-- Exact older label sets themselves are increasing. -/
theorem actual_old_labels_mono (M:PolynomialPhaseNeighborhoods d p c U K) (G:I→Set ℂ) : Monotone (oldLabels (d:=d) (c:=c) (K:=K) G):=by
  intro t l htl i hi
  exact hi.trans (actual_coreLevel_mono M htl)

end GeneralMultibrot.ActualPrimitiveCoarseCoreLabels

#check GeneralMultibrot.ActualPrimitiveCoarseCoreLabels.actual_old_core_union
#print axioms GeneralMultibrot.ActualPrimitiveCoarseCoreLabels.actual_old_core_union
