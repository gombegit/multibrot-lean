/-
Private general-degree Multibrot, AL S4. End label belongs to a
whole genuine rectangle sheet, not just one arbitrarily chosen leaf.
Actual properness transports neighborhoods of the complete compact
preimage; connected horizontal subrectangles at low positive height
cannot jump between disjoint true inverse islands. No boundary
local connectivity or Euclidean limiting point is assumed.
-/
module
public import GeneralMultibrot.ActualFilledFineCover

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.ActualRectangleEndCoherence
set_option maxHeartbeats 1500000

/-- Properness of the actual filled map: every open neighborhood of
its COMPLETE compact fiber over K contains the full inverse of some
open neighborhood of K inside the actual target disk. -/
theorem proper_map_compact_obstacle_neighborhood {D D' K U:Set ℂ}{G:ℂ→ℂ}
    (hD':IsOpen D')(GM:MapsTo G D D')(hProp:IsProperMap GM.restrict)
    (hK:K⊆D')(hU:IsOpen U)(hAll:D∩G⁻¹'K⊆U):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧∀z∈D,G z∈W→z∈U:=by
  let g:D→D':=GM.restrict
  let C:Set D:=Subtype.val ⁻¹'Uᶜ
  have hC:IsClosed C:=hU.isClosed_compl.preimage continuous_subtype_val
  have hBad:IsClosed (g '' C):=hProp.isClosedMap _ hC
  let W:Set ℂ:=Subtype.val '' (g '' C)ᶜ
  have hW:IsOpen W:=hD'.isOpenMap_subtype_val _ hBad.isOpen_compl
  have hKW:K⊆W:=by
    intro z hz
    let z':D':=⟨z,hK hz⟩
    refine ⟨z',?_,rfl⟩
    rintro ⟨w,hw,he⟩
    have hwK:G w∈K:=by
      have hval:G w=z:=congrArg Subtype.val he
      rwa [hval]
    exact hw (hAll ⟨w.2,hwK⟩)
  refine ⟨W,hW,hKW,?_⟩
  intro z hz hzW
  obtain ⟨v,hv,he⟩:=hzW
  by_contra hnot
  have hC':(⟨z,hz⟩:D)∈C:=hnot
  exact hv ⟨⟨z,hz⟩,hC',Subtype.ext he.symm⟩

/-- If one vertical leaf of an honest rectangle sheet approaches a
selected compact preimage component K₁, every leaf on any fixed
closed horizontal subinterval does. The true complete preimage is
K₁∪K₂, where K₂ is the union of all the other compact components. -/
theorem actual_rectangle_sheet_same_low_island {D D' K K₁ K₂:Set ℂ}{G:ℂ→ℂ}
    (hD':IsOpen D')(GM:MapsTo G D D')(hProp:IsProperMap GM.restrict)
    (hK:K⊆D')(hC₁:IsCompact K₁)(hC₂:IsCompact K₂)(h12:Disjoint K₁ K₂)
    (hPre:D∩G⁻¹'K⊆K₁∪K₂)
    {a b x₀:ℝ}(hx₀:x₀∈Icc a b){L q:ℝ×ℝ→ℂ}
    (Lc:ContinuousOn L (Icc a b×ˢIoo 0 1))
    (Lm:MapsTo L (Icc a b×ˢIoo 0 1) D)
    (hRel:∀x∈Icc a b,∀y∈Ioo 0 1,G (L (x,y))=q (x,y))
    (hTarget:∀W∈𝓝ˢ K,∃ε>0,∀x∈Icc a b,∀y∈Ioo 0 ε,q (x,y)∈W)
    (hStart:∀U∈𝓝ˢ K₁,∃ε>0,∀y∈Ioo 0 ε,L (x₀,y)∈U):
    ∀x∈Icc a b,∀O∈𝓝ˢ K₁,∃ε>0,∀y∈Ioo 0 ε,L (x,y)∈O:=by
  intro x hx O hO
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩:=normal_separation hC₁.isClosed hC₂.isClosed h12
  let U₀:=U∩interior O
  have hU₀:IsOpen U₀:=hU.inter isOpen_interior
  have hK₁:K₁⊆U₀:=fun z hz=>⟨hKU hz,mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO z hz)⟩
  have hU₀V:Disjoint U₀ V:=hUV.mono_left inter_subset_left
  have hFull:D∩G⁻¹'K⊆U₀∪V:=hPre.trans (union_subset_union hK₁ hKV)
  obtain ⟨W,hW,hKW,hNear⟩:=proper_map_compact_obstacle_neighborhood hD' GM hProp hK (hU₀.union hV) hFull
  obtain ⟨ε,hε,hQ⟩:=hTarget W (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨δ,hδ,hL₀⟩:=hStart U₀ (hU₀.mem_nhdsSet.mpr hK₁)
  let η:=min ε (min δ 1)
  have hη:0<η:=lt_min hε (lt_min hδ one_pos)
  have hη1:η≤1:=(min_le_right _ _).trans (min_le_right _ _)
  have hηδ:η≤δ:=(min_le_right _ _).trans (min_le_left _ _)
  let R:=Icc a b×ˢIoo 0 η
  have hR:R⊆Icc a b×ˢIoo 0 1:=fun z hz=>⟨hz.1,hz.2.1,hz.2.2.trans_le hη1⟩
  have hRc:IsPreconnected R:=isPreconnected_Icc.prod isPreconnected_Ioo
  have hLR:IsPreconnected (L '' R):=hRc.image L (Lc.mono hR)
  have hLuv:L '' R⊆U₀∪V:=by
    rintro _ ⟨⟨u,v⟩,hz,rfl⟩
    have hzy:=hR hz
    exact hNear _ (Lm hzy) (by rw [hRel u hz.1 v hzy.2];exact hQ u hz.1 v ⟨hz.2.1,hz.2.2.trans_le (min_le_left _ _)⟩)
  have ht:η/2∈Ioo 0 η:=⟨half_pos hη,half_lt_self hη⟩
  have hHit:(L '' R∩U₀).Nonempty:=⟨L (x₀,η/2),mem_image_of_mem L ⟨hx₀,ht⟩,
    hL₀ _ ⟨ht.1,ht.2.trans_le hηδ⟩⟩
  have hSub:L '' R⊆U₀:=hLR.subset_left_of_subset_union hU₀ hV hU₀V hLuv hHit
  exact ⟨η,hη,fun y hy=>interior_subset (hSub (mem_image_of_mem L ⟨hx,hy⟩)).2⟩


/-- Pointwise full within-rectangle approach to an ideal compact
boundary gives uniform low approach on every closed horizontal
subinterval. This is the relative compact tube lemma, not a claimed
Euclidean continuous extension of a wild Julia boundary. -/
theorem actual_uniform_low_rectangle_from_pointwise {a b:ℝ}{K:Set ℂ}{q:ℝ×ℝ→ℂ}
    (hPoint:∀x∈Icc a b,∀W∈𝓝ˢ K,
      {z|q z∈W}∈𝓝[Icc a b×ˢIoo 0 1] (x,0)):
    ∀W∈𝓝ˢ K,∃ε>0,∀x∈Icc a b,∀y∈Ioo 0 ε,q (x,y)∈W:=by
  intro W hW
  have hN:{z|q z∈W}∈𝓝ˢ[Icc a b×ˢIoo 0 1] (Icc a b×ˢ({0}:Set ℝ)):=by
    refine mem_nhdsSetWithin_iff_forall.mpr ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have h:y=0:=mem_singleton_iff.1 hy
    subst y
    exact hPoint x hx W hW
  obtain ⟨U,hU,hRect⟩:=generalized_tube_lemma_right isCompact_Icc isCompact_singleton hN
  rw [nhdsSetWithin_singleton] at hU
  obtain ⟨V,hV,hVU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.mp hV
  let ε:=min δ 1
  have hε:0<ε:=lt_min hδ one_pos
  refine ⟨ε,hε,fun x hx y hy=>hRect ⟨hx,hVU ⟨hBall ?_,hy.1,hy.2.trans_le (min_le_right _ _)⟩⟩⟩
  change dist y (0:ℝ)<δ
  simpa [Real.dist_eq,abs_of_pos hy.1] using hy.2.trans_le (min_le_left _ _)

end GeneralMultibrot.ActualRectangleEndCoherence
