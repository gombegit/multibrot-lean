/- Private general-degree AL6.3. The full finite physical fine and
coarse hole families provide actual complete marked cover isos
for every fine island at once. No independently required local
collar/mark hypotheses: these follow from whole compact/disjoint
physical holes, and source marks are the exact polynomial
preimage marked points within each genuine fine component. -/
module
public import GeneralMultibrot.CanonicalActualALIterateCoverMarkIso
public import GeneralMultibrot.CanonicalActualSharedInnerEnds

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALAllMarkedInnerCovers
set_option maxHeartbeats 1700000

/-- An actual full finite physical hole configuration contains a
whole ordinary one-hole neighborhood of each member. -/
theorem actual_physical_hole_neighborhood {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}(L:PhysicalHoles U K)(i:Fin p):
    ∃O∈𝓝ˢ (K i),O\K i⊆physicalDomain U K:=by
  classical
  let O:=U\⋃j∈Finset.univ.filter (·≠i),K j
  have hO:IsOpen O:=L.openU.sdiff (isClosed_biUnion_finset fun j _=>(L.compact j).isClosed)
  have hKO:K i⊆O:=fun z hz=>⟨L.sub i hz,by
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    obtain ⟨hjS,hjK⟩:=mem_iUnion.mp hj
    exact disjoint_left.mp (L.disj i j (fun he=>(Finset.mem_filter.mp hjS).2 he.symm)) hz hjK⟩
  have hOY:O\K i⊆physicalDomain U K:=fun z hz=>⟨hz.1.1,by
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    by_cases he:j=i
    · exact hz.2 (he ▸ hj)
    · exact hz.1.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hj⟩⟩)⟩
  exact ⟨O,hO.mem_nhdsSet.mpr hKO,hOY⟩

/-- Genuine marked universal covering lifts for the whole selected
regular fine domain, including exact old-to-new ray census on
each actual inverse physical island. -/
theorem actual_all_physical_inner_marked_covers {d n p q:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {U V:Set ℂ}{K:Fin p→Set ℂ}{K':Fin q→Set ℂ}
    (L:PhysicalHoles U K)(L':PhysicalHoles V K')
    (hKF:∀i,K i⊆filledJuliaSet d c)(hK'F:∀i,K' i⊆filledJuliaSet d c)
    {φ θ:Fin p→ℂ→ℂ}{ψ ξ:Fin q→ℂ→ℂ}
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))(E':∀i,ExteriorPair (K' i) (ψ i) (ξ i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{Q:Option (Fin q)→ℂ→ℂ}{k:Option (Fin q)→ℝ}
    (A:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (B:∀i,UniversalEnd (physicalDomain V K') (𝓝ˢ (K' i)) (ξ i) (Q (some i)) (k (some i)))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P (some i)) (h (some i)))
    (R':∀i,ReflectedOrdinaryEnd (ξ i) (Q (some i)) (k (some i)))
    (σ:Fin p→Fin q)(hF:∀i,MapsTo ((criticalIter d c)^[n]) (K i) (K' (σ i)))
    (FM:MapsTo ((criticalIter d c)^[n]) (physicalDomain U K) (physicalDomain V K'))
    (FC:IsCoveringMap FM.restrict)(FReg:∀z∈physicalDomain U K,deriv ((criticalIter d c)^[n]) z≠0)
    (M':Fin q→Set ℂ)(hM':∀i,M' i⊆K' i):
    ∃C:∀i,MarkedCoverIso (P (some i)) (Q (some (σ i))) ((criticalIter d c)^[n]) (h (some i)) (k (some (σ i))),
      ∀(i:Fin p)(x:ℝ),x∈actualRealRayMarks hd c (K i∩((criticalIter d c)^[n])⁻¹' M' (σ i)) (R i)↔
        (C i).b x∈actualRealRayMarks hd c (M' (σ i)) (R' (σ i)):=by
  have hEach(i:Fin p):=actual_AL_iterate_marked_cover_iso (n:=n) hd hc (E i) (E' (σ i))
    (L.compact i) (L'.compact (σ i)) (hKF i) (hK'F (σ i)) L.openDomain
    (show physicalDomain U K⊆(K i)ᶜ from fun z hz he=>hz.2 (mem_iUnion.mpr ⟨i,he⟩))
    (show physicalDomain V K'⊆(K' (σ i))ᶜ from fun z hz he=>hz.2 (mem_iUnion.mpr ⟨σ i,he⟩))
    (actual_physical_hole_neighborhood L i) (actual_physical_hole_neighborhood L' (σ i))
    (show K i∩((criticalIter d c)^[n])⁻¹' M' (σ i)=K i∩((criticalIter d c)^[n])⁻¹' M' (σ i) from rfl)
    (hM' (σ i)) (A i) (B (σ i)) (R i) (R' (σ i)) FM FC FReg (hF i)
  choose C hC using hEach
  exact ⟨C,hC⟩

end GeneralMultibrot.ActualALAllMarkedInnerCovers
