/- Part B genuine pair over one fixed periodic physical family:
the chosen marked filled parent disk, its true inverse compact cap,
a degree-d^s sewn proper return for every full relative s and the nonproper inclusion.
No model replacement and no global projection injectivity. -/
module
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualPeriodicFilledCapDegree
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualRelativeBushFilledInclusion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalEndTower
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualRelativeBushFilledInclusion GeneralMultibrot.ActualPeriodicFilledCapDegree
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualFilledCapDegree
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_chosen_filled_parent_pair_all_depths {d p:ℕ}(hd:2≤d)(c:ℂ)
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!r:Fin p,((σ:Fin p→Fin p)^[r.val]) i=j)
    {V:Set ℂ}(hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V)
    (hBV:∀i,B i⊆V)(hBack:(criticalIter d c)⁻¹'V⊆V)
    (s:ℕ)(i:Fin p)(A:FilledEnd (V\⋃j,B j) (B i)):
    let F:=((criticalIter d c)^[s*p])
    let K:=connectedComponentIn (F⁻¹'B i) (b i)
    ∃ E:FilledEnd (F⁻¹'(V\⋃j,B j)) K,
      Nonempty (MarkedReturn E A F (d^s))∧Nonempty (NestedInclusion E A)∧B i⊆K:=by
  classical
  dsimp only
  let f:=criticalIter d c
  let F:=f^[s*p]
  let Z:=⋃j,B j
  let K:=connectedComponentIn (F⁻¹'B i) (b i)
  have hReturn(j:Fin p):((σ:Fin p→Fin p)^[s*p]) j=j:=by
    simpa using actual_full_cycle_iterate_return σ hCycle s j
  have hFB(j:Fin p):MapsTo F (B j) (B j):=by
    have H:=actual_cycle_iterate_maps σ B hF (s*p) j
    simpa [hReturn j] using H
  have hBK:B i⊆K:=(hBconn i).isPreconnected.subset_connectedComponentIn (hb i) (hFB i)
  have hDomains:=actual_periodic_full_preimage_domains hd c σ B hF hc hBV hV hVb hVc (s*p)
  obtain ⟨E⟩:=actual_periodic_depth_filled_end hd c σ B b hb hBc hBconn hBf hBn hBd hF hV hBV (s*p)
    hDomains.1 hDomains.2 i
  -- The actual source cap is precisely the-return-to-same B_i component.
  have hRet:=hReturn i
  simp only [hRet] at E
  have hCV:=actual_periodic_union_contains_critical_values hd c σ B hF hc
  let M:MapsTo F (F⁻¹'(V\Z)) (V\Z):=fun _ hz=>hz
  obtain ⟨hYo,hYn,hCover⟩:=actual_depth_regular_cover hd c σ B hF hV hBc hCV 0 (s*p)
  have hYopen:IsOpen (F⁻¹'(V\Z)):=by simpa [F,f,Z] using hYo
  have hYreg:∀z∈F⁻¹'(V\Z),deriv F z≠0:=by simpa [F,f,Z] using hYn
  have hYavoid:V\Z⊆(criticalValueSet d c (s*p))ᶜ:=fun z hz hv=>hz.2 (hCV (s*p) hv)
  have hMC:IsCoveringMap M.restrict:=
    ((iterate_isCoveringMapOn hd c (s*p)).mono hYavoid).isCoveringMap_restrictPreimage
  have hFK:MapsTo F K (B i):=connectedComponentIn_subset _ _
  obtain ⟨e,he,G,GM,hGd,hGProp,hGcap,hGann,hGRel,hCount⟩:=actual_return_between_filled_ends E A
    hYopen (LittleCycleDynamics.iterate_holo d c (s*p)) hYreg M hMC hFK
  have hCVdis:Disjoint (V\Z) (criticalValueSet d c (s*p)):=by
    rw [disjoint_left]
    exact fun z hz hv=>hz.2 (hCV (s*p) hv)
  have hCritFin:(criticalValueSet d c (s*p)).Finite:=(Set.finite_Icc 1 (s*p)).image _
  obtain ⟨a,ha,hareg⟩:=((hBconn i).isPreconnected.infinite_of_nontrivial (hBn i)).exists_notMem_finite hCritFin
  have hPhysical:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c E A hCVdis
    GM hGd hGProp hGcap hGann hGRel hCount ha hareg
  have hLocal:=ActualFineIslandReturnPeriod.actual_periodic_fine_full_cycle_degree hd c σ B hBc hBconn hBf hBn hBd hF hc hCycle
    s i (x:=b i) (w:=a) (hb i) (by simpa [hRet] using ha) (by simpa using hareg)
  have hDegree:e.toNat=d^s:=by
    have H:{z:ℂ|z∈K∧F z=a}.ncard=d^s:=by simpa [K,F,f,hRet] using hLocal
    exact hPhysical.symm.trans H
  let G0:MarkedReturn E A F (d^s):=
    ⟨G,GM,hGd,hGProp,hGcap,hGann,hGRel,fun w hw=>hDegree ▸ hCount w hw⟩
  have hBackF:F⁻¹'V⊆V:=by
    simpa [F,f] using actual_backward_outer_depth_nested hBack 0 (s*p)
  have hKV:K⊆V:=fun w hw=>hBackF (hBV i (hFK hw))
  have hEarlier:K∩Z=B i:=by
    ext z
    constructor
    · rintro ⟨hz,hzZ⟩
      obtain ⟨j,hzj⟩:=mem_iUnion.1 hzZ
      by_cases H:j=i
      · exact H ▸ hzj
      · exact False.elim (disjoint_left.1 (hBd j i H) (hFB j hzj) (hFK hz))
    · intro hz
      exact ⟨hBK hz,mem_iUnion.2 ⟨i,hz⟩⟩
  have hYSub:F⁻¹'(V\Z)⊆V\Z:=by
    intro z hz
    refine ⟨hBackF hz.1,?_⟩
    intro h
    obtain ⟨j,hzj⟩:=mem_iUnion.1 h
    exact hz.2 (mem_iUnion.2 ⟨j,hFB j hzj⟩)
  obtain ⟨J⟩:=actual_filled_inclusion_from_earlier_intersection E A (hBc i) (hBconn i).isPreconnected
    (hBf i) (hBn i) hKV rfl hEarlier hYSub hVb
  exact ⟨E,⟨G0⟩,⟨J⟩,hBK⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
