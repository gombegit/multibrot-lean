/-
Private all-degree Multibrot AL S4. Actual compact inverse-component
composition and unique periodic phase incidence. In particular a
component containing a specified periodic flower cannot contain any
other periodic flower (nor any of its points), because their true
forward return permutation separates their target flowers.
-/
module
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import GeneralMultibrot.ActualPreimageFullness

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualPreimageFullness
noncomputable section
namespace GeneralMultibrot.ActualFineIslandComponentChain
set_option maxHeartbeats 1300000

/-- Actual connected components of successive full preimages compose.
The intermediate set is the true connected component, not merely a
chosen image neighborhood or numerically selected root cluster. -/
theorem actual_inverse_component_compose {F G:ℂ→ℂ}(hF:Continuous F)
    {B:Set ℂ}{x:ℂ}(hx:G (F x)∈B):
    connectedComponentIn ((G∘F) ⁻¹'B) x=
      connectedComponentIn (F ⁻¹'connectedComponentIn (G ⁻¹'B) (F x)) x:=by
  let S:=((G∘F) ⁻¹'B)
  let A:=connectedComponentIn S x
  let C:=connectedComponentIn (G ⁻¹'B) (F x)
  have hxS:x∈S:=hx
  have hxC:F x∈C:=mem_connectedComponentIn hx
  have hAC:F '' A⊆C:=
    (isPreconnected_connectedComponentIn.image F hF.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn hxS)) (by
        rintro _ ⟨z,hz,rfl⟩
        exact (connectedComponentIn_subset S x) hz)
  have hA:A⊆F ⁻¹'C:=fun z hz=>hAC (mem_image_of_mem F hz)
  refine subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxS) hA) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxC)
    ((connectedComponentIn_subset _ _).trans (preimage_mono (connectedComponentIn_subset _ _)))

/-- True full compact inverse component retains compact connectedness,
fullness and its target membership under any physical finite iterate. -/
theorem actual_inverse_component_compact_full {d t:ℕ}(hd:2≤d)(c:ℂ)
    {B:Set ℂ}(hB:IsCompact B)(hBf:IsPreconnected Bᶜ){x:ℂ}
    (hx:((criticalIter d c)^[t]) x∈B):
    let C:=connectedComponentIn (((criticalIter d c)^[t]) ⁻¹'B) x
    IsCompact C∧IsConnected C∧IsPreconnected Cᶜ:=by
  let F:=((criticalIter d c)^[t])
  let C:=connectedComponentIn (F ⁻¹'B) x
  have hC:IsClosed C:=(hB.isClosed.preimage (return_continuous d c t)).connectedComponentIn
  have hCb:IsBounded C:=(iterate_preimage_bounded hd c t hB.isBounded).subset (connectedComponentIn_subset _ _)
  exact ⟨Metric.isCompact_of_isClosed_isBounded hC hCb,⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩,
    compact_preimage_component_full (return_continuous d c t) (iterate_isOpenMap hd c t) hB hBf hCb⟩

/-- Actual forward permutation, iterated without any assumption on
symbolic degree or angular ordering. -/
theorem actual_cycle_iterate_maps {ι:Type*}{F:ℂ→ℂ}(σ:ι≃ι)(B:ι→Set ℂ)
    (hF:∀i,MapsTo F (B i) (B (σ i))):∀t i,MapsTo (F^[t]) (B i) (B (((σ:ι→ι)^[t]) i)):=by
  intro t;induction t with
  | zero=>intro i;simpa using (mapsTo_id (B i))
  | succ t ih=>
    intro i
    rw [iterate_succ,iterate_succ]
    exact (ih (σ i)).comp (hF i)

/-- A genuine inverse component containing periodic flower i contains
no point of ANY other periodic flower, because their actual iterate
images lie in distinct physical target flowers. -/
theorem actual_periodic_flower_component_unique {ι:Type*}{F:ℂ→ℂ}(σ:ι≃ι)(B:ι→Set ℂ)
    (hB:∀i,IsPreconnected (B i))(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo F (B i) (B (σ i)))(t:ℕ)(i:ι){x:ℂ}(hx:x∈B i):
    let C:=connectedComponentIn ((F^[t]) ⁻¹'B (((σ:ι→ι)^[t]) i)) x
    B i⊆C∧∀j,j≠i→Disjoint C (B j):=by
  let σt:ι→ι:=((σ:ι→ι)^[t])
  let C:=connectedComponentIn ((F^[t]) ⁻¹'B (σt i)) x
  have hMt(j:ι):MapsTo (F^[t]) (B j) (B (σt j)):=actual_cycle_iterate_maps σ B hF t j
  have hσt:Injective σt:=σ.injective.iterate t
  refine ⟨(hB i).subset_connectedComponentIn hx (hMt i),?_⟩
  intro j hji
  rw [disjoint_left]
  intro z hzC hzj
  exact disjoint_left.mp (hBd (σt i) (σt j) (fun h=>hji (hσt h).symm))
    (show (F^[t]) z∈B (σt i) from connectedComponentIn_subset ((F^[t]) ⁻¹'B (σt i)) x hzC) (hMt j hzj)

/-- The selected actual periodic island contains the marked critical
value if and only if its corresponding original periodic flower is
the critical-value flower. This is the exact local-degree switch. -/
theorem actual_periodic_island_critical_iff {ι:Type*}{F:ℂ→ℂ}(σ:ι≃ι)(B:ι→Set ℂ)
    (hB:∀i,IsPreconnected (B i))(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo F (B i) (B (σ i)))(t:ℕ)(i i₀:ι){x c:ℂ}(hx:x∈B i)(hc:c∈B i₀):
    let C:=connectedComponentIn ((F^[t]) ⁻¹'B (((σ:ι→ι)^[t]) i)) x
    c∈C↔i=i₀:=by
  obtain ⟨hSub,hDis⟩:=actual_periodic_flower_component_unique σ B hB hBd hF t i hx
  constructor
  · intro hcC
    by_contra h
    exact disjoint_left.mp (hDis i₀ (Ne.symm h)) hcC hc
  · intro h
    exact hSub (h.symm ▸ hc)

end GeneralMultibrot.ActualFineIslandComponentChain
