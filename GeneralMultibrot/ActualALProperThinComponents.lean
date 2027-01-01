/- Recovery reconstruction: proper physical regions for a sewn
holomorphic return. The ambient map need only be holomorphic on its
actual source, unlike a global polynomial. -/
module
public import GeneralMultibrot.ActualALSewnRegularCover
public import GeneralMultibrot.ActualPrimitiveClosedSourceArch
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALProperThinComponents
set_option maxHeartbeats 2600000

def region (D V:Set ℂ)(G:ℂ→ℂ):Set ℂ:=D∩G⁻¹' V

theorem actual_region_open {D V:Set ℂ}{G:ℂ→ℂ}(hD:IsOpen D)(hV:IsOpen V)(hG:ContinuousOn G D):
    IsOpen (region D V G):=by
  have hO:IsOpen ((D.restrict G) ⁻¹' V):=hV.preimage (continuousOn_iff_continuous_restrict.1 hG)
  have hEq:region D V G=((↑):D→ℂ) '' ((D.restrict G)⁻¹'V):=by
    ext z;constructor
    · intro hz;exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨x.property,hx⟩
  rw[hEq]
  exact hD.isOpenMap_subtype_val _ hO

theorem actual_region_compact {D B V:Set ℂ}{G:ℂ→ℂ}(hM:MapsTo G D B)
    (hP:IsProperMap hM.restrict)(hV:IsCompact V)(hVB:V⊆B):
    IsCompact (region D V G):=by
  let V':Set B:=Subtype.val ⁻¹' V
  have hVc:IsCompact V':=Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
    rw[show ((↑):B→ℂ) '' V'=V from by
      ext z;constructor
      · rintro ⟨v,hv,rfl⟩;exact hv
      · intro hz;exact ⟨⟨z,hVB hz⟩,hz,rfl⟩]
    exact hV)
  have hEq:region D V G=((↑):D→ℂ) '' (hM.restrict⁻¹'V'):=by
    ext z;constructor
    · intro hz;exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    · rintro ⟨z,hz,rfl⟩;exact ⟨z.property,hz⟩
  rw[hEq]
  exact (hP.isCompact_preimage hVc).image continuous_subtype_val

/-- A point at the boundary of a bounded true inverse component lies
over the target frontier, since the full closed target pullback is
compact in the actual domain. -/
theorem actual_region_component_frontier {D B V:Set ℂ}{G:ℂ→ℂ}
    (hD:IsOpen D)(hV:IsOpen V)(hG:ContinuousOn G D)
    (hM:MapsTo G D B)(hP:IsProperMap hM.restrict)
    (hVc:IsCompact (closure V))(hVB:closure V⊆B){a z:ℂ}
    (ha:a∈region D V G)(hz:z∈frontier (connectedComponentIn (region D V G) a)):
    z∈D∧G z∈frontier V:=by
  let W:=region D V G
  let X:=connectedComponentIn W a
  have hWo:IsOpen W:=actual_region_open hD hV hG
  have hXo:IsOpen X:=hWo.connectedComponentIn
  have hK:=actual_region_compact hM hP hVc hVB
  have hCl:closure X⊆region D (closure V) G:=closure_minimal
    ((connectedComponentIn_subset W a).trans (inter_subset_inter_right _ (preimage_mono subset_closure))) hK.isClosed
  have hz':z∈region D (closure V) G:=hCl hz.1
  refine ⟨hz'.1,hV.frontier_eq.symm ▸ ⟨hz'.2,?_⟩⟩
  intro hzV
  have hzW:z∈W:=⟨hz'.1,hzV⟩
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hWo.mem_nhds hzW)
  obtain ⟨w,hwR,hwX⟩:=mem_closure_iff_nhds.1 hz.1 _ (ball_mem_nhds z hr)
  have hSub:ball z r⊆X:=by
    rw[show X=connectedComponentIn W w from (connectedComponentIn_eq hwX)]
    exact (convex_ball z r).isPreconnected.subset_connectedComponentIn hwR hR
  exact hz.2 (hXo.interior_eq.symm ▸ hSub (mem_ball_self hr))

end GeneralMultibrot.ActualALProperThinComponents
