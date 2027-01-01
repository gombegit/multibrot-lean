/-
Private all-degree Multibrot AL5.1.3. Construct canonical end systems
on a concrete physical marked hole family while retaining the chosen
ordinary conformal coordinate of each INNER hole. Two actual surfaces
with the same physical compact holes may therefore use the exact
same ordinary coordinates; the outer end may be entirely different.
The actual canonical geometric exhaustion and turn data are preserved.
-/
module
public import GeneralMultibrot.CanonicalActualPhysicalDiagram

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.BoundedUniversalCoverCore (DCov)
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualSharedInnerEnds
set_option maxHeartbeats 1700000

/-- Actual inner universal annular end from the particular genuine
ordinary coordinate of the physical compact hole. Its exact -1 turn
is proved from that same ordinary coordinate, not an assumed marking. -/
theorem actual_inner_end_shared_pair {K Y:Set ℂ}{φ θ p:ℂ→ℂ}
    (hK:IsCompact K)(hFull:IsPreconnected Kᶜ)(E:ExteriorPair K φ θ)
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hYb:IsBounded Y)
    (nearY:∃O,IsOpen O∧K⊆O∧O\K⊆Y)(A:DCov (ball (0:ℂ) 1) p Y)
    (ps:∀z∈Y,∃u∈ball (0:ℂ) 1,p u=z):
    ∃P h,UniversalEnd Y (𝓝ˢ K) θ P h∧Turn P h (-1):=by
  obtain ⟨ρ,C⟩:=physical_inner_collar E hYK hYb nearY
  obtain ⟨P,h,U⟩:=exists_universal_end hY A ps C
  obtain ⟨lam,hlam,hlim⟩:=E.phi_norm
  refine ⟨P,h,U,inner_turn_of_physical_marking hK hFull U.af (fun z hz=>hYK (U.af.maps hz)) ?_⟩
  intro y hy hyh a ha
  exact U.physical_winding (fun z hz=>E.theta_maps (hYK hz)) (fun z hz=>E.right _ (hYK hz))
    E.phi_diff (fun w hw he=>E.phi_maps hw (he ▸ ha)) hlam hlim y hy hyh

/-- Actual complete physical canonical end system with all genuinely
marked inner universal ends on specified ordinary exterior pairs.
This is the same physical end/turn/exhaustion theorem but keeps the
ordinary θ needed in cross-surface marked comparisons. -/
theorem actual_physical_marked_inner_system {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {φ θ:Fin p→ℂ→ℂ}(L:PhysicalHoles U K)(hUb:IsBounded U)(hUs:IsSimplyConnected U)
    (hconn:∀i,IsPreconnected (K i))(hfull:∀i,IsPreconnected (K i)ᶜ)(hn:∀i,(K i).Nontrivial)
    (Epair:∀i,ExteriorPair (K i) (φ i) (θ i)):
    ∃ (P:Option (Fin p)→ℂ→ℂ) (h:Option (Fin p)→ℝ),
      Sys (physicalDomain U K) (physicalF U K) P h∧IsPreconnected (physicalDomain U K)∧
      EndExhaustion (U:=U) (K:=K) P h∧Turn (P none) (h none) 1∧
      (∀i,Turn (P (some i)) (h (some i)) (-1))∧
      ∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)):=by
  classical
  let Y:=physicalDomain U K
  have hY:=L.openDomain
  have hYb:IsBounded Y:=hUb.subset sdiff_subset
  have hYc:=physical_domain_preconnected L hUs hconn hfull hn
  have hYne:=physical_domain_nonempty L hUb hn
  obtain ⟨y,hy⟩:=hYne
  obtain ⟨q,D,_,qs⟩:=bounded_cover hY hYb hYc hy
  have inner(i:Fin p):∃P h,UniversalEnd Y (𝓝ˢ (K i)) (θ i) P h∧Turn P h (-1):=by
    have hYK:Y⊆(K i)ᶜ:=fun z hz hk=>hz.2 (mem_iUnion.mpr ⟨i,hk⟩)
    let O:=U\⋃j∈Finset.univ.filter (·≠i),K j
    have hO:IsOpen O:=L.openU.sdiff (isClosed_biUnion_finset fun j _=>(L.compact j).isClosed)
    have hKO:K i⊆O:=fun z hz=>⟨L.sub i hz,by
      intro h;obtain ⟨j,hj⟩:=mem_iUnion.mp h
      obtain ⟨hjS,hjK⟩:=mem_iUnion.mp hj
      exact disjoint_left.mp (L.disj i j (fun he=>(Finset.mem_filter.mp hjS).2 he.symm)) hz hjK⟩
    have hOY:O\K i⊆Y:=fun z hz=>⟨hz.1.1,by
      intro h;obtain ⟨j,hj⟩:=mem_iUnion.mp h
      by_cases he:j=i
      · exact hz.2 (he ▸ hj)
      · exact hz.1.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hj⟩⟩)⟩
    exact actual_inner_end_shared_pair (L.compact i) (hfull i) (Epair i) hY hYK hYb ⟨O,hO,hKO,hOY⟩ D qs
  choose Pi hi hAi hTi using inner
  let i₀:Fin p:=⟨0,by have := L.two;omega⟩
  obtain ⟨P₀,h₀,A₀,O₀,T₀⟩:=actual_outer_end L.openU hUb hUs
    (L.compact i₀) (hconn i₀) (hfull i₀) (hn i₀)
    (isCompact_iUnion L.compact) (subset_iUnion K i₀) (iUnion_subset L.sub) hYc ⟨y,hy⟩
  let P:Option (Fin p)→ℂ→ℂ:=fun e=>e.elim P₀ Pi
  let h:Option (Fin p)→ℝ:=fun e=>e.elim h₀ hi
  have A:∀e,AF Y (physicalF U K e) (P e) (h e):=by rintro (_|i);exact A₀;exact (hAi i).af
  let Sy:=L.sys A
  refine ⟨P,h,Sy,hYc,?_,T₀,hTi,hAi⟩
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨O,hO,hO'⟩:=O₀ t ht
    obtain ⟨C,hCU,hCc,hCO⟩:=hO
    refine ⟨C,hCU,hCc,fun z hz=>?_⟩
    have he:=hO' ⟨hCO hz.2,hz.1⟩
    exact (image_mono (GeneralMultibrot.CanonicalQuadCore.S_mono (min_le_left _ _))) he
  · intro i t ht
    obtain ⟨O,hO,hO'⟩:=(hAi i).onto t ht
    obtain ⟨V,hVo,hKV,hVO⟩:=mem_nhdsSet_iff_exists.mp hO
    refine ⟨V,hVo,hKV,fun z hz=>?_⟩
    have he:=hO' ⟨hVO hz.1,hz.2⟩
    exact (image_mono (GeneralMultibrot.CanonicalQuadCore.S_mono (min_le_left _ _))) he

end GeneralMultibrot.CanonicalActualSharedInnerEnds
