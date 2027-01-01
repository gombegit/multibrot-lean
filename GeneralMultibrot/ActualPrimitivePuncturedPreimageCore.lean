/- Exact generic full compact preimage and punctured planar inverse
geometry factored from original checkpoint. -/
module
public import GeneralMultibrot.PlanarTopologyFacts
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull
public import GeneralMultibrot.TauCeti.Topology.Frontier
public import GeneralMultibrot.TopologyCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.PlanarTopologyFacts
namespace GeneralMultibrot.ActualPrimitivePuncturedPreimageCore
set_option autoImplicit false
set_option maxHeartbeats 3500000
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
  rw [TauCeti.filledHull_eq_self hVf ((fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hVb.union hb)))] at hsub
  exact fun z hz => hsub ⟨z,hz,rfl⟩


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
  have hNo:∀z∉L,¬Bornology.IsBounded (connectedComponentIn Lᶜ z):=by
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

  have hH:TauCeti.filledHull L=L:=by
    refine subset_antisymm ?_ TauCeti.subset_filledHull
    intro z hz
    by_contra hn
    exact hNo z hn (TauCeti.mem_filledHull_iff.mp hz)
  change IsPreconnected Lᶜ
  rw[←hH]
  exact (TauCeti.isConnected_compl_filledHull (by simp[Complex.rank_real_complex]) hL.isBounded).isPreconnected

end GeneralMultibrot.ActualPrimitivePuncturedPreimageCore
