/- A true selected analytic sheet above a marked vertical line
has one complete compact source-hole end. Use properness of
the actual filled return, complete compact fiber union and
connected short tails. An arbitrary compact Julia boundary
need not be locally connected. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALThinIslandSeparation
public import GeneralMultibrot.ActualRectangleEndCoherence
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.ActualALThinIslandSeparation
open GeneralMultibrot.ActualRectangleEndCoherence
namespace GeneralMultibrot.ActualALSheetApproachLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {I:Type}[Finite I]{D D' Q:Set ℂ}{F:ℂ→ℂ}
variable (K:I→Set ℂ)(hK:∀i,IsCompact (K i))(hKD:∀i,K i⊆D)
variable (hDis:Pairwise (Disjoint on K))
variable (hD:IsOpen D)(hD':IsOpen D')(FM:MapsTo F D D')(hProp:IsProperMap FM.restrict)
variable (hQD:Q⊆D')(hPre:D∩F⁻¹'Q⊆⋃i,K i)
variable (g:ℝ→ℂ)(gc:ContinuousOn g (Ioo 0 1))(gm:MapsTo g (Ioo 0 1) D)
variable (target:∀O∈𝓝ˢ Q,∃δ>0,∀t∈Ioo (0:ℝ) δ,F (g t)∈O)

include hK hKD hDis hD hD' FM hProp hQD hPre gc gm target in
/-- The exact same selected sheet has a single actual compact
end, with all sufficiently short tails in every neighborhood
of that whole fine hole. This is not an assumed Euclidean
landing, and supplies the mark index for the actual S4 count. -/
theorem actual_sheet_approach_label:
    ∃i:I,∀O∈𝓝ˢ (K i),∃δ>0,∀t∈Ioo (0:ℝ) δ,g t∈O:=by
  classical
  obtain ⟨V,hV,hKV,_,_,hSep⟩:=actual_disjoint_prescribed_compact_buffers hD K (fun _=>univ)
    hK hKD hDis (fun _=>isOpen_univ) (fun _=>subset_univ _)
  have hCover:D∩F⁻¹'Q⊆⋃i,V i:=hPre.trans (iUnion_mono hKV)
  obtain ⟨W,hWo,hQW,hFW⟩:=proper_map_compact_obstacle_neighborhood hD' FM hProp hQD (isOpen_iUnion hV) hCover
  obtain ⟨ε,hε,hNear⟩:=target W (hWo.mem_nhdsSet.2 hQW)
  let η:=min ε 1
  have hη:0<η:=lt_min hε one_pos
  have hS:Ioo 0 η⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right (min_le_right _ _)
  have hG:g '' Ioo 0 η⊆⋃i,V i:=by
    rintro _ ⟨t,ht,rfl⟩
    exact hFW _ (gm (hS ht)) (hNear _ ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩)
  have hC:IsPreconnected (g '' Ioo 0 η):=isPreconnected_Ioo.image g (gc.mono hS)
  have ht:η/2∈Ioo 0 η:=⟨half_pos hη,half_lt_self hη⟩
  have hHit:g (η/2)∈g '' Ioo 0 η:=mem_image_of_mem _ ht
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hG hHit)
  have hStay:g '' Ioo 0 η⊆V i:=hC.subset_of_subset_iUnion hV hSep hG ⟨_,hHit,hi⟩
  refine ⟨i,?_⟩
  intro O hO
  let V':=fun j=>if j=i then V j∩interior O else V j
  have hV':∀j,IsOpen (V' j):=by
    intro j;by_cases hj:j=i <;> simp[V',hj,hV,isOpen_interior,IsOpen.inter]
  have hKV':∀j,K j⊆V' j:=by
    intro j
    by_cases hj:j=i
    · subst j
      intro z hz
      have hzi:z∈V i∩interior O:=⟨hKV i hz,mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO z hz)⟩
      simpa[V'] using hzi
    · simpa[V',hj] using hKV j
  have hSub:∀j,V' j⊆V j:=by intro j;by_cases hj:j=i <;> simp[V',hj,inter_subset_left]
  obtain ⟨W',hW'o,hQW',hFW'⟩:=proper_map_compact_obstacle_neighborhood hD' FM hProp hQD
    (isOpen_iUnion hV') (hPre.trans (iUnion_mono hKV'))
  obtain ⟨δ,hδ,hLow⟩:=target W' (hW'o.mem_nhdsSet.2 hQW')
  refine ⟨min η δ,lt_min hη hδ,?_⟩
  intro t ht'
  have htη:t∈Ioo 0 η:=⟨ht'.1,ht'.2.trans_le (min_le_left _ _)⟩
  have hIn:g t∈V i:=hStay (mem_image_of_mem _ htη)
  obtain ⟨j,hj⟩:=mem_iUnion.1 (hFW' _ (gm (hS htη))
    (hLow _ ⟨ht'.1,ht'.2.trans_le (min_le_right _ _)⟩))
  have hji:j=i:=by
    by_contra hn
    exact disjoint_left.1 (hSep hn) (hSub j hj) hIn
  subst j
  have hj':g t∈V i∩interior O:=by simpa[V'] using hj
  exact interior_subset hj'.2

end GeneralMultibrot.ActualALSheetApproachLabel
