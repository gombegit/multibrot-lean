/-
SPDX-License-Identifier: Apache-2.0
Actual connected punctured planar preimage. A proper open polynomial
pulls back a full compact set to a full compact set, even when the
preimage has many components. Janiszewski on a bounded truncation
then removes that compact set inside the actual full inverse domain.
No artificial choice of local sheets or MLC enters connectedness.
-/
module
public import GeneralMultibrot.PrimitiveActualRegularCover
public import GeneralMultibrot.PlanarTopologyFacts

@[expose] public section
open Set Topology Metric Function
open scoped Classical
open GeneralMultibrot.PrimitiveActualOneStepSheets
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PlanarTopologyFacts
open GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.PrimitiveFullPuncturedPreimage
noncomputable section
set_option maxHeartbeats 2500000

/-- Removing an arbitrary compact full subset from a bounded open
connected plane domain leaves it connected, including disconnected
compact subsets. Use the actual compact truncation of the outside. -/
theorem full_compact_remove {U K : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : IsPreconnected U)
    (hK : IsCompact K) (hKf : IsPreconnected Kᶜ) (hKU : K⊆U) :
    IsPreconnected (U\K) := by
  obtain ⟨R,hR⟩ := hUb.exists_norm_le
  let r := max 1 (R+1)
  have hUball : U⊆ball (0:ℂ) r := fun z hz=>mem_ball_zero_iff.mpr
    ((hR z hz).trans_lt (lt_of_lt_of_le (by linarith) (le_max_right 1 (R+1))))
  let C := closedBall (0:ℂ) r\U
  have hC : IsCompact C := (isCompact_closedBall (0:ℂ) r).diff hUo
  have hCU : Disjoint C U := disjoint_sdiff_left
  have hCK : IsPreconnected (C∩K) :=
    (show C∩K=∅ from disjoint_iff_inter_eq_empty.mp (hCU.mono_right hKU)).symm ▸ isPreconnected_empty
  have hUC : U⊆Cᶜ := fun z hz h=>h.2 hz
  refine isPreconnected_of_forall_pair fun x hx y hy=>?_
  have hxC : x∈Cᶜ := hUC hx.1
  have hyC : y∈Cᶜ := hUC hy.1
  have hxy := TauCeti.janiszewski hC.isClosed hK.isClosed hC.isBounded hK.isBounded hCK
    (hUc.subset_connectedComponentIn hx.1 hUC hy.1)
    (hKf.subset_connectedComponentIn hx.2 subset_rfl hy.2)
  let B := connectedComponentIn (C∪K)ᶜ x
  have hxB : x∈B := mem_connectedComponentIn (show x∈(C∪K)ᶜ from by rw [compl_union];exact ⟨hxC,hx.2⟩)
  have hB : B⊆U\K := by
    intro z hz
    have hBsub : B⊆(C∪K)ᶜ := connectedComponentIn_subset _ _
    have hzk : z∈Kᶜ := (show z∈Cᶜ∩Kᶜ by rw [←compl_union];exact hBsub hz).2
    refine ⟨?_,hzk⟩
    by_contra hn
    have hCover : B⊆U∪(closedBall (0:ℂ) r)ᶜ := by
      intro q hq
      by_cases hqU : q∈U
      · exact Or.inl hqU
      · exact Or.inr fun hqC=>hBsub hq (Or.inl ⟨hqC,hqU⟩)
    have hzOut : z∈(closedBall (0:ℂ) r)ᶜ := (hCover hz).resolve_left hn
    have hDis : Disjoint U (closedBall (0:ℂ) r)ᶜ := disjoint_left.mpr fun q hq hq' =>
      hq' (ball_subset_closedBall (hUball hq))
    have hSub := (isPreconnected_connectedComponentIn : IsPreconnected B).subset_left_of_subset_union
      hUo isClosed_closedBall.isOpen_compl hDis hCover ⟨x,hxB,hx.1⟩
    exact hn (hSub hz)
  exact ⟨B,hB,hxB,hxy,isPreconnected_connectedComponentIn⟩

/-- The full inverse image of any compact full set under a genuine
proper open map of the plane is itself full. -/
theorem proper_open_preimage_full {F : ℂ→ℂ} (hF : IsProperMap F) (hFo : IsOpenMap F)
    {K : Set ℂ} (hK : IsCompact K) (hKf : IsPreconnected Kᶜ) :
    IsPreconnected (F⁻¹' K)ᶜ := by
  let L := F⁻¹' K
  have hL : IsCompact L := hF.isCompact_preimage hK
  refine compl_preconnected_of_all_components_unbounded hL.isBounded ?_
  intro z hz hB
  let W := connectedComponentIn Lᶜ z
  have hWo : IsOpen W := hL.isClosed.isOpen_compl.connectedComponentIn
  have hWsub : W⊆Lᶜ := connectedComponentIn_subset _ _
  have hzW : z∈W := mem_connectedComponentIn hz
  have hfr : frontier W⊆L := by
    have hcl : closure W⊆W∪L := by simpa [W] using CutTopology.closure_comp hL.isClosed z
    intro w hw
    exact (hcl hw.1).resolve_left (fun h=>hw.2 (hWo.interior_eq.symm ▸ h))
  have hmap : MapsTo F W K := image_inside_full_of_frontier hF.continuous hFo
    hB.isCompact_closure hK.isBounded hKf (fun _ hz=>hfr hz)
  exact hWsub hzW (hmap hzW)

/-- The genuine one-step preimage of the physical marked exterior is
open, bounded and connected when the actual critical value belongs
to the original full compact union, not to its exterior. -/
theorem actual_punctured_preimage_geometry {d : ℕ} (hd : 2≤d) (c : ℂ)
    {U K : Set ℂ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : IsPreconnected U) (hK : IsCompact K) (hKfull : IsPreconnected Kᶜ)
    (hKU : K⊆U) (hc : c∈K) :
    IsOpen ((criticalIter d c)⁻¹' (U\K))∧
    Bornology.IsBounded ((criticalIter d c)⁻¹' (U\K))∧
    IsPreconnected ((criticalIter d c)⁻¹' (U\K)) := by
  let F := criticalIter d c
  have hF := actual_criticalIter_proper hd c
  have hFo := GeneralMultibrot.FatouComponentCover.criticalIter_isOpenMap hd c
  have hV : IsOpen (F⁻¹' U) := hUo.preimage hF.continuous
  have hVb : Bornology.IsBounded (F⁻¹' U) :=
    (hF.isCompact_preimage hUb.isCompact_closure).isBounded.subset (preimage_mono subset_closure)
  have hVc := (preimage_connected_of_has_criticalValue hd c hUo hUc (hKU hc)).isPreconnected
  have hL := hF.isCompact_preimage hK
  have hLf := proper_open_preimage_full hF hFo hK hKfull
  exact ⟨(hUo.sdiff hK.isClosed).preimage hF.continuous,
    hVb.subset (preimage_mono sdiff_subset),
    full_compact_remove hV hVb hVc hL hLf (preimage_mono hKU)⟩

end
end GeneralMultibrot.PrimitiveFullPuncturedPreimage
