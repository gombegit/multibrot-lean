/- Part B genuine pair over one fixed periodic physical family:
the chosen marked filled parent disk, its true inverse compact cap,
a degree-d sewn proper return and the nonproper inclusion.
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

theorem actual_chosen_cross_phase_filled_pair {d p:ℕ}(hd:2≤d)(c:ℂ)
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!r:Fin p,((σ:Fin p→Fin p)^[r.val]) i=j)
    {V:Set ℂ}(hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V)
    (hBV:∀i,B i⊆V)(hBack:(criticalIter d c)⁻¹'V⊆V)
    (t:ℕ)(i:Fin p)(A₀:FilledEnd (V\⋃j,B j) (B i))
    (A₁:FilledEnd (V\⋃j,B j) (B (((σ:Fin p→Fin p)^[t]) i))):
    let F:=((criticalIter d c)^[t])
    let K:=connectedComponentIn (F⁻¹'B (((σ:Fin p→Fin p)^[t]) i)) (b i)
    ∃ E:FilledEnd (F⁻¹'(V\⋃j,B j)) K,∃e:ℕ,0<e∧
      Nonempty (MarkedReturn E A₁ F e)∧Nonempty (NestedInclusion E A₀)∧B i⊆K:=by
  classical
  dsimp only
  let f:=criticalIter d c
  let F:=f^[t]
  let Z:=⋃j,B j
  let K:=connectedComponentIn (F⁻¹'B (((σ:Fin p→Fin p)^[t]) i)) (b i)
  have hFB(j:Fin p):MapsTo F (B j) (B (((σ:Fin p→Fin p)^[t]) j)):=
    actual_cycle_iterate_maps σ B hF t j
  have hBK:B i⊆K:=(hBconn i).isPreconnected.subset_connectedComponentIn (hb i) (hFB i)
  have hDomains:=actual_periodic_full_preimage_domains hd c σ B hF hc hBV hV hVb hVc t
  obtain ⟨E⟩:=actual_periodic_depth_filled_end hd c σ B b hb hBc hBconn hBf hBn hBd hF hV hBV t
    hDomains.1 hDomains.2 i
  have hCV:=actual_periodic_union_contains_critical_values hd c σ B hF hc
  let M:MapsTo F (F⁻¹'(V\Z)) (V\Z):=fun _ hz=>hz
  obtain ⟨hYo,hYn,hCover⟩:=actual_depth_regular_cover hd c σ B hF hV hBc hCV 0 t
  have hYopen:IsOpen (F⁻¹'(V\Z)):=by simpa [F,f,Z] using hYo
  have hYreg:∀z∈F⁻¹'(V\Z),deriv F z≠0:=by simpa [F,f,Z] using hYn
  have hYavoid:V\Z⊆(criticalValueSet d c t)ᶜ:=fun z hz hv=>hz.2 (hCV t hv)
  have hMC:IsCoveringMap M.restrict:=
    ((iterate_isCoveringMapOn hd c t).mono hYavoid).isCoveringMap_restrictPreimage
  have hFK:MapsTo F K (B (((σ:Fin p→Fin p)^[t]) i)):=connectedComponentIn_subset _ _
  obtain ⟨e,he,G,GM,hGd,hGProp,hGcap,hGann,hGRel,hCount⟩:=actual_return_between_filled_ends E A₁
    hYopen (LittleCycleDynamics.iterate_holo d c t) hYreg M hMC hFK
  have heN:0<e.toNat:=by omega
  let G0:MarkedReturn E A₁ F e.toNat:=
    ⟨G,GM,hGd,hGProp,hGcap,hGann,hGRel,hCount⟩
  have hBackF:F⁻¹'V⊆V:=by
    simpa [F,f] using actual_backward_outer_depth_nested hBack 0 t
  have hKV:K⊆V:=fun w hw=>hBackF (hBV _ (hFK hw))
  have hEarlier:K∩Z=B i:=by
    ext z
    constructor
    · rintro ⟨hz,hzZ⟩
      obtain ⟨j,hzj⟩:=mem_iUnion.1 hzZ
      by_cases H:j=i
      · exact H ▸ hzj
      · exact False.elim (disjoint_left.1 (hBd (((σ:Fin p→Fin p)^[t]) j) (((σ:Fin p→Fin p)^[t]) i) (fun h=>H ((σ.injective.iterate t) h))) (hFB j hzj) (hFK hz))
    · intro hz
      exact ⟨hBK hz,mem_iUnion.2 ⟨i,hz⟩⟩
  have hYSub:F⁻¹'(V\Z)⊆V\Z:=by
    intro z hz
    refine ⟨hBackF hz.1,?_⟩
    intro h
    obtain ⟨j,hzj⟩:=mem_iUnion.1 h
    exact hz.2 (mem_iUnion.2 ⟨((σ:Fin p→Fin p)^[t]) j,hFB j hzj⟩)
  obtain ⟨J⟩:=actual_filled_inclusion_from_earlier_intersection E A₀ (hBc i) (hBconn i).isPreconnected
    (hBf i) (hBn i) hKV rfl hEarlier hYSub hVb
  exact ⟨E,e.toNat,heN,⟨G0⟩,⟨J⟩,hBK⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
