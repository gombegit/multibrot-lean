/-
The entire actual iterate preimage of the marked physical punctured
primitive domain is an open bounded connected regular covering,
for every iterate, not just one step. All critical values belong to
the actual compact phase union. No artificial marked sheet geometry.
-/
module
public import GeneralMultibrot.PrimitiveActualCycleDiagram
public import GeneralMultibrot.PrimitiveFullPuncturedPreimage
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveActualCycleDiagram
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveFullPuncturedPreimage
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveIterateHoleCover
set_option maxHeartbeats 2500000

/-- Full actual regular iterate cover of the original punctured domain;
the one-step source inclusion persists for every inverse iterate. -/
theorem actual_iterate_hole_cover {d p:ℕ}[NeZero p](hd:2≤d){c:ℂ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c U K)(L:PhysicalHoles U K)
    (hUb:IsBounded U)(hUs:IsSimplyConnected U)
    (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
    (n:ℕ):
    let Y:=physicalDomain U K
    let F:=(criticalIter d c)^[n]
    let X:=F⁻¹' Y
    IsOpen X∧IsBounded X∧IsPreconnected X∧X⊆Y∧
      (∀z∈X,deriv F z≠0)∧IsCoveringMap (show MapsTo F X Y from fun _ hz=>hz).restrict:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let A:=⋃i,K i
  let Y:=physicalDomain U K
  let X:=F⁻¹' Y
  have hY:IsOpen Y:=L.openDomain
  have hAc:IsCompact A:=isCompact_iUnion L.compact
  have hAU:A⊆U:=iUnion_subset L.sub
  have hAf:IsPreconnected Aᶜ:=by
    let L':PhysicalHoles (univ:Set ℂ) K:=⟨L.two,isOpen_univ,L.compact,fun _=>subset_univ _,L.disj⟩
    have he:Aᶜ=physicalDomain univ K:=by ext z;simp [A,physicalDomain]
    rw [he]
    exact physical_domain_preconnected L' (convex_univ.isSimplyConnected univ_nonempty) hConn hFull hNon
  have hA0:(0:ℂ)∈A:=mem_iUnion.2 ⟨phase 0,M.zero⟩
  have hAMap:MapsTo f A A:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨next i,M.Kmap i hi⟩
  have hCritAll(j:ℕ):criticalOrbit d c j∈A:=(hAMap.iterate j) hA0
  have hCrit:∀j,0<j→j≤n→criticalOrbit d c j∈U:=fun j _ _=>hAU (hCritAll j)
  have hUf:IsPreconnected Uᶜ:=bounded_simplyConnected_full L.openU hUs hUb
  obtain ⟨hUo,hUc,hUbd,hUfull⟩:=iterate_preimage_full_geometry hd c L.openU
    hUs.isPathConnected.isConnected hUb hUf n hCrit
  have hF:=Marked.iterate_proper (c:=c) hd n
  have hFo:=Marked.iterate_open (c:=c) hd n
  have hXo:IsOpen X:=hY.preimage hF.continuous
  have hXb:IsBounded X:=hUbd.subset (preimage_mono sdiff_subset)
  have hXc:IsPreconnected X:=by
    change IsPreconnected (F⁻¹'(U\A))
    rw [preimage_diff]
    exact full_compact_remove hUo hUbd hUc.isPreconnected (hF.isCompact_preimage hAc)
      (proper_open_preimage_full hF hFo hAc hAf) (preimage_mono hAU)
  have hSub:∀j:ℕ,f^[j] ⁻¹' Y⊆Y:=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>
      intro z hz
      change f^[j+1] z∈Y at hz
      rw [iterate_succ_apply] at hz
      exact M.source_subset (ih hz)
  have hYC:Y⊆(criticalValueSet d c n)ᶜ:=by
    intro z hz hCritZ
    have hnot:z∉criticalValueSet d c n:=not_mem_criticalValueSet_iff.2 (fun j _ _ h=>hz.2 (h.symm ▸ hCritAll j))
    exact hnot hCritZ
  have hCov:IsCoveringMap (show MapsTo F X Y from fun _ hz=>hz).restrict:=
    ((iterate_isCoveringMapOn hd c n).mono hYC).isCoveringMap_restrictPreimage
  have hDer:∀z∈X,deriv F z≠0:=by
    intro z hz he
    have hμ:cycleMultiplier d c z n=0:=by
      change deriv ((criticalIter d c)^[n]) z=0 at he
      rwa [deriv_iterate_eq_cycleMultiplier] at he
    obtain ⟨j,hj,hzero⟩:=(cycleMultiplier_eq_zero_iff hd c z n).1 hμ
    have hFZ:F z=criticalOrbit d c (n-j):=by
      change f^[n] z=f^[n-j] 0
      calc f^[n] z=f^[n-j] (f^[j] z):=by rw [←iterate_add_apply,Nat.sub_add_cancel hj.le]
        _=f^[n-j] 0:=by rw [show f^[j] z=0 from hzero]
    have hzY:F z∈Y:=hz
    exact hzY.2 (hFZ.symm ▸ hCritAll (n-j))
  exact ⟨hXo,hXb,hXc,hSub n,hDer,hCov⟩

end GeneralMultibrot.ActualPrimitiveIterateHoleCover
