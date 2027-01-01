/-
Private general-degree Multibrot AL S4/8.1. An arbitrary genuine
low-marked path chooses the SAME complete analytic sheet as a
vertical reference leaf. The actual compact-end selection follows
from properness of the filled map and separation of the complete
inverse compact obstacles, not from a nonexistent continuous
extension of the Julia boundary.
-/
module
public import GeneralMultibrot.ActualFineRectangleEndCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualFineRectangleEndCount GeneralMultibrot.ActualRectangleEndCoherence
noncomputable section
namespace GeneralMultibrot.ActualRectangleSelectedPathEnd
set_option maxHeartbeats 1500000

/-- The exact arbitrary true path-to-vertical-sheet end identity.
The filled proper map includes the compact obstacles; the analytic
sheet lives in its genuine punctured locus. -/
theorem actual_selected_path_end {D D' K K₁ K₂:Set ℂ}{F:ℂ→ℂ}
    (hD':IsOpen D')(Fm:MapsTo F D D')(hProp:IsProperMap Fm.restrict)
    (hK:K⊆D')(hC₁:IsCompact K₁)(hC₂:IsCompact K₂)(h12:Disjoint K₁ K₂)
    (hPre:D∩F⁻¹'K⊆K₁∪K₂){W:ℝ}{L q:ℂ→ℂ}
    (Lc:ContinuousOn L (Bx W))(Lm:MapsTo L (Bx W) D)
    (hRel:∀z∈Bx W,F (L z)=q z)
    (hPoint:∀x∈Ioo 0 W,∀O∈𝓝ˢ K,q⁻¹'O∈𝓝[Bx W] (x:ℂ))
    {u g:ℝ→ℂ}(um:MapsTo u (Ioo 0 1) (Bx W))
    (hPath:∀t∈Ioo 0 1,g t=L (u t))
    {x:ℝ}(hx:x∈Ioo 0 W)(h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (hNear:∀O∈𝓝ˢ K₁,g⁻¹'O∈𝓝[>] (0:ℝ)):
    ∀r∈Ioo 0 W,lowEndApproach L r K₁:=by
  apply (actual_single_leaf_end_iff_whole_rectangle hD' Fm hProp hK hC₁ hC₂ h12 hPre Lc Lm hRel hPoint hx).mp
  intro O hO
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩:=normal_separation hC₁.isClosed hC₂.isClosed h12
  let U₀:=U∩interior O
  have hU₀:IsOpen U₀:=hU.inter isOpen_interior
  have hK₁:K₁⊆U₀:=fun z hz=>⟨hKU hz,mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO z hz)⟩
  have hU₀V:Disjoint U₀ V:=hUV.mono_left inter_subset_left
  have hFull:D∩F⁻¹'K⊆U₀∪V:=hPre.trans (union_subset_union hK₁ hKV)
  obtain ⟨T,hT,hKT,hMap⟩:=proper_map_compact_obstacle_neighborhood hD' Fm hProp hK (hU₀.union hV) hFull
  obtain ⟨A,hA,hAq⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hPoint x hx T (hT.mem_nhdsSet.mpr hKT))
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.mp hA
  let R:=ball (x:ℂ) ε∩Bx W
  have hSub:R⊆Bx W:=inter_subset_right
  have hBconv:Convex ℝ (Bx W):=((convex_Ioo 0 W).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
  have hR:Convex ℝ R:=(convex_ball _ _).inter hBconv
  have hCon:IsPreconnected (L '' R):=hR.isPreconnected.image L (Lc.mono hSub)
  have hCover:L '' R⊆U₀∪V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hMap _ (Lm hz.2) (by rw [hRel _ hz.2];exact hAq ⟨hBall hz.1,hz.2⟩)
  have hHit:(L '' R∩U₀).Nonempty:=by
    have hI:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
    have hB:∀ᶠ t in 𝓝[>] (0:ℝ),u t∈ball (x:ℂ) ε:=h0.eventually (Metric.ball_mem_nhds _ hε)
    have hG:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈U₀:=hNear U₀ (hU₀.mem_nhdsSet.mpr hK₁)
    obtain ⟨t,ht,hb,hu⟩:=(hI.and (hB.and hG)).exists
    exact ⟨L (u t),mem_image_of_mem _ ⟨hb,um ht⟩,by rwa [←hPath t ht]⟩
  have hStay:L '' R⊆U₀:=hCon.subset_left_of_subset_union hU₀ hV hU₀V hCover hHit
  refine ⟨min ε 1,lt_min hε one_pos,fun y hy=>interior_subset (hStay (mem_image_of_mem L ?_)).2⟩
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_pos hy.1]
    exact hy.2.trans_le (min_le_left _ _)
  · change (((x:ℂ)+(y:ℂ)*I).re∈Ioo 0 W)∧(((x:ℂ)+(y:ℂ)*I).im∈Ioo 0 1)
    simpa using And.intro hx (show y∈Ioo 0 1 from ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩)

end GeneralMultibrot.ActualRectangleSelectedPathEnd
