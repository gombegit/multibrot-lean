/- Recovery reconstruction: the true original fine compact hole
belongs to one open enlarged physical inverse component. Its entire
regular neighborhood approaches the SAME local cover component,
not merely the same target phase. -/
module
public import GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.ActualPrimitiveProperEndExhaustion
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualALSewnLargeTailMarks
set_option maxHeartbeats 3000000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
variable (Q:UpperCollars D w M)
variable (W:ZMod p→Set ℂ)(hW:∀i,IsOpen (W i))
variable (hLarge:∀i,Q.large i=Subtype.val⁻¹'W i)
variable (hClosed:∀i,closure (M.V i)⊆W i)

include hLarge in
theorem actual_enlarged_regular_component (i:ZMod p){V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hV:V⊆region A.D (W i) R.G)
    {x y:source R}(hx:x.val∈V)(hy:y.val∈V):
    y∈connectedComponentIn ((proj R)⁻¹'Q.large i) x:=by
  let U:=V\(A.D∩R.G⁻¹'punctures R)
  have hU:IsPreconnected U:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
    (by simp[Complex.rank_real_complex]) hVo hVc D.sourcePunctureFinite.isClosed D.sourcePunctureFinite.isDiscrete
  have hSub:U⊆source R:=fun z hz=>⟨(hV hz.1).1,R.maps (hV hz.1).1,fun hb=>hz.2 ⟨(hV hz.1).1,hb⟩⟩
  let f:U→source R:=fun z=>⟨z.val,hSub z.property⟩
  have hf:Continuous f:=continuous_subtypeVal.subtype_mk _
  have hIm:IsPreconnected (range f):=by
    letI:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.1 hU
    exact isPreconnected_range hf
  have hMaps:range f⊆(proj R)⁻¹'Q.large i:=by
    rintro _ ⟨z,rfl⟩
    rw[hLarge]
    exact (hV z.property.1).2
  have hxU:x.val∈U:=⟨hx,fun hz=>x.property.2.2 hz.2⟩
  have hyU:y.val∈U:=⟨hy,fun hz=>y.property.2.2 hz.2⟩
  exact hIm.subset_connectedComponentIn ⟨⟨x.val,hxU⟩,rfl⟩ hMaps ⟨⟨y.val,hyU⟩,rfl⟩

include hW hLarge hClosed
theorem actual_large_closed_disk_near
    (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (i:ZMod p)(a:Sheet w):
    ∃U:Set ℂ,IsOpen U∧closedDisk D w M (dk D w M i a)⊆U∧
      ∀z:source R,z.val∈U→
        z∈connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a):=by
  let x:=sheetAt D w M i a
  let C:=closedDisk D w M (dk D w M i a)
  let V:=region A.D (W i) R.G
  let U:=connectedComponentIn V x.val
  have hx0:x.val∈openDisk D w M (dk D w M i a):=by
    rw[actual_openDisk_dk]
    exact mem_connectedComponentIn (actual_mark_in_region D w M i a)
  have hG:C⊆region A.D (closure (M.V i)) R.G:=by
    have hC:=actual_closedDisk_component D w M hd hJ hJV hReg (dk D w M i a) hx0
    dsimp only [C]
    rw[hC]
    exact connectedComponentIn_subset _ _
  have hV:C⊆V:=hG.trans (inter_subset_inter_right _ (preimage_mono (hClosed i)))
  have hC:IsPreconnected C:=isPreconnected_connectedComponentIn.closure
  have hVo:IsOpen V:=actual_region_open A.Dopen (hW i) R.diff.continuousOn
  have hxC:x.val∈C:=subset_closure hx0
  have hCU:C⊆U:=hC.subset_connectedComponentIn hxC hV
  refine ⟨U,hVo.connectedComponentIn,hCU,?_⟩
  intro z hz
  exact actual_enlarged_regular_component D w M Q W hLarge i hVo.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (hCU hxC) hz

/-- A true fine AF full-low tail is in its own enlarged regular
component at every sufficiently low positive time. -/
theorem actual_full_low_same_enlarged
    (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (i:ZMod p)(a:Sheet w){Z:Set ℂ}{P:ℂ→ℂ}{h:ℝ}
    (AF₀:AF Z (𝓝ˢ (closedDisk D w M (dk D w M i a))) P h)
    (β:Ioo (0:ℝ) 1→source R)
    (hβ:∀ε>0,∃r>0,∀s:Ioo (0:ℝ) 1,(s:ℝ)<r→(β s:ℂ)∈P '' S ε):
    ∃r>0,∀s:Ioo (0:ℝ) 1,(s:ℝ)<r→
      β s∈connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a):=by
  obtain ⟨U,hU,hSub,hMem⟩:=actual_large_closed_disk_near D w M Q W hW hLarge hClosed hd hJ hJV hReg i a
  obtain ⟨ε,hε,hLow⟩:=AF₀.low U (hU.mem_nhdsSet.2 hSub)
  obtain ⟨r,hr,hR⟩:=hβ (min ε h) (lt_min hε AF₀.h_pos)
  refine ⟨r,hr,fun s hs=>hMem (β s) ?_⟩
  obtain ⟨z,hz,he⟩:=hR s hs
  exact he ▸ hLow z (S_mono (min_le_right _ _) hz) (hz.2.trans_le (min_le_left _ _))

end GeneralMultibrot.ActualALSewnLargeTailMarks
