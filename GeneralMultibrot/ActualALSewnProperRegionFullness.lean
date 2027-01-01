/- Recovery reconstruction: local holomorphic proper return on a
bounded simply connected actual filled disk. A bounded hole in a
compact inverse component is trapped in the physical source and
cannot escape the full target under the genuine analytic open map. -/
module
public import GeneralMultibrot.ActualALProperThinComponents
public import GeneralMultibrot.ActualPreimageFullness
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualALSewnProperRegionFullness
set_option maxHeartbeats 3000000

theorem actual_sewn_return_open {d t e:ℕ}{c:ℂ}
    {Y Y' K K':Set ℂ}{A:FilledEnd Y K}{B:FilledEnd Y' K'}
    {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R):
    ∀U⊆A.D,IsOpen U→IsOpen (R.G '' U):=by
  rcases (R.diff.analyticOnNhd A.Dopen).is_constant_or_isOpen
    A.Dsimply.isPathConnected.isConnected.isPreconnected with h|h
  · obtain ⟨w,hw⟩:=h
    obtain ⟨z,hz⟩:=D.sourcePath.nonempty
    let Z:=((↑):target R→ℂ) '' (proj R '' (univ:Set (source R)))
    have hZ:IsOpen Z:=D.targetOpen.isOpenMap_subtype_val _ (D.cover.isOpenMap _ isOpen_univ)
    have hEq:Z={w}:=by
      ext v;constructor
      · rintro ⟨_,⟨u,_,rfl⟩,rfl⟩
        exact hw u.val u.property.1
      · intro hv
        subst v
        have he:R.G z=w:=hw z hz.1
        exact ⟨⟨R.G z,hz.2⟩,⟨⟨z,hz⟩,mem_univ _,rfl⟩,he⟩
    rw[hEq] at hZ
    exact False.elim (not_isOpen_singleton w hZ)
  · exact h

theorem actual_relative_image_inside_full_of_frontier {D V O:Set ℂ}{G:ℂ→ℂ}
    (hG:ContinuousOn G D)(hGo:∀U⊆D,IsOpen U→IsOpen (G '' U))
    (hOo:IsOpen O)(hOc:IsCompact (closure O))(hOD:closure O⊆D)
    (hVb:Bornology.IsBounded V)(hVf:IsPreconnected Vᶜ)
    (hMap:MapsTo G (frontier O) V):MapsTo G O V:=by
  have hImg:IsCompact (G '' closure O):=hOc.image_of_continuousOn (hG.mono hOD)
  have hCl:closure (G '' O)⊆G '' closure O:=
    closure_minimal (image_mono subset_closure) hImg.isClosed
  have hFr:frontier (G '' O)⊆G '' frontier O:=by
    intro z hz
    obtain ⟨v,hv,he⟩:=hCl hz.1
    have hvF:v∈frontier O:=by
      refine hOo.frontier_eq.symm ▸ ⟨hv,?_⟩
      intro hvO
      exact hz.2 ((hGo O (subset_closure.trans hOD) hOo).interior_eq.symm ▸ ⟨v,hvO,he⟩)
    exact ⟨v,hvF,he⟩
  have hBound:Bornology.IsBounded (G '' O):=hImg.isBounded.subset (image_mono subset_closure)
  have hSub:=TauCeti.subset_filledHull_of_frontier_subset hBound (hFr.trans hMap.image_subset)
  rw[TauCeti.filledHull_eq_self hVf (unbounded_compl_of_bounded hVb)] at hSub
  exact fun z hz=>hSub ⟨z,hz,rfl⟩

/-- The compact component fullness proof is relative to the actual
open source and does not pretend the sewn function is entire. -/
theorem actual_relative_compact_component_full {D B V:Set ℂ}{G:ℂ→ℂ}
    (hD:IsOpen D)(hDb:Bornology.IsBounded D)(hDf:IsPreconnected Dᶜ)
    (hG:ContinuousOn G D)(hGo:∀U⊆D,IsOpen U→IsOpen (G '' U))
    (hMap:MapsTo G D B)(hP:IsProperMap hMap.restrict)
    (hV:IsCompact V)(hVf:IsPreconnected Vᶜ)(hVB:V⊆B){a:ℂ}
    (ha:a∈region D V G):
    IsPreconnected (connectedComponentIn (region D V G) a)ᶜ:=by
  let Z:=region D V G
  let C:=connectedComponentIn Z a
  have hZc:=actual_region_compact hMap hP hV hVB
  have hCc:IsCompact C:=hZc.of_isClosed_subset hZc.isClosed.connectedComponentIn (connectedComponentIn_subset _ _)
  have hCD:C⊆D:=(connectedComponentIn_subset _ _).trans inter_subset_left
  refine compl_preconnected_of_all_components_unbounded hCc.isBounded ?_
  intro x hx hHb
  let H:=connectedComponentIn Cᶜ x
  have hHo:IsOpen H:=hCc.isClosed.isOpen_compl.connectedComponentIn
  have hHC:IsCompact (closure H):=hHb.isCompact_closure
  have hHD:H⊆D:=by
    intro z hz
    by_contra hn
    have hSub:Dᶜ⊆Cᶜ:=compl_subset_compl.mpr hCD
    have hHsub:Dᶜ⊆H:=by
      rw[show H=connectedComponentIn Cᶜ z from connectedComponentIn_eq hz]
      exact hDf.subset_connectedComponentIn hn hSub
    exact unbounded_compl_of_bounded hDb (hHb.subset hHsub)
  have hCl:closure H⊆H∪C:=by simpa[H] using CutTopology.closure_comp hCc.isClosed x
  have hClD:closure H⊆D:=hCl.trans (union_subset hHD hCD)
  have hFr:frontier H⊆C:=fun z hz=>(hCl hz.1).resolve_left
    (fun h=>hz.2 (hHo.interior_eq.symm ▸ h))
  have hGV:MapsTo G (frontier H) V:=fun z hz=>(connectedComponentIn_subset Z a (hFr hz)).2
  have hGH:=actual_relative_image_inside_full_of_frontier hG hGo hHo hHC hClD hV.isBounded hVf hGV
  have hHsub:H⊆Z:=fun z hz=>⟨hHD hz,hGH hz⟩
  have hHZ:closure H⊆Z:=closure_minimal hHsub hZc.isClosed
  have hne:H≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hHb)
  obtain ⟨q,hq⟩:=nonempty_frontier_iff.mpr ⟨⟨x,mem_connectedComponentIn hx⟩,hne⟩
  have hqC:=hFr hq
  have hSub:IsPreconnected (closure H):=isPreconnected_connectedComponentIn.closure
  have hHC':closure H⊆C:=by
    rw[show C=connectedComponentIn Z q from connectedComponentIn_eq hqC]
    exact hSub.subset_connectedComponentIn hq.1 hHZ
  exact hx (hHC' (subset_closure (mem_connectedComponentIn hx)))

end GeneralMultibrot.ActualALSewnProperRegionFullness
