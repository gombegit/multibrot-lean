/- Complete actual old/refined global preimage obstacle families
at arbitrary physical depth. Each original old inverse component
contains a true refined one because its full polynomial image
is the prescribed old compact bush. No symbolic copy label or
absolute-degree estimate is assumed. -/
module
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
public import GeneralMultibrot.ActualPhysicalFilledEndFamily
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualPhysicalFilledEndFamily
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLThinInversePetalFamily
namespace GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
set_option maxHeartbeats 2400000

/-- Every old island component contains an actual younger point
and the true old finite family exhausts the entire old preimage.
The refined union is the literal full polynomial preimage. -/
theorem actual_complete_refined_preimage_palette {d t p q:ℕ}(hd:2≤d)(c:ℂ)
    (B:Fin p→Set ℂ)(C:Fin q→Set ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    (hC:∀i,IsCompact (C i))(hNest:(⋃i,C i)⊆⋃i,B i)
    (hMeet:∀i,(B i∩⋃j,C j).Nonempty):
    let f:ℂ→ℂ:=(criticalIter d c)^[t]
    let L:=f⁻¹'(⋃j,C j)
    ∃m:ℕ,∃K:Fin m→Set ℂ,∃idx:Fin m→Fin p,∃w:Fin m→ℂ,
      (∀j,f (w j)∈B (idx j)∧K j=connectedComponentIn (f⁻¹'B (idx j)) (w j))∧
      (∀j,IsCompact (K j)∧IsPreconnected (K j)∧IsPreconnected (K j)ᶜ∧(K j).Nontrivial)∧
      Pairwise (fun j l=>Disjoint (K j) (K l))∧(⋃j,K j)=f⁻¹'(⋃i,B i)∧
      IsCompact L∧L⊆⋃j,K j∧∀j,(K j∩L).Nonempty:=by
  classical
  dsimp only
  let f:ℂ→ℂ:=(criticalIter d c)^[t]
  choose b hb using fun i=>(hBn i).nonempty
  obtain ⟨m,K,idx,w,hKw,hK,hKd,hAll⟩:=actual_fine_island_family hd c t B b hB
    (fun i=>(hBc i).isPreconnected) hBf hBn hb (fun _ _ h=>hBd h)
  have hKMeet(j:Fin m):(K j∩f⁻¹'(⋃j,C j)).Nonempty:=by
    obtain ⟨a,haB,haC⟩:=hMeet (idx j)
    have hOnto:f ''K j=B (idx j):=by
      rw[(hKw j).2]
      exact actual_iterate_full_component_surj hd c (hB _) (hBc _) (hBf _) (hBn _) t _ (hKw j).1
    obtain ⟨z,hz,he⟩:=hOnto.symm ▸ haB
    exact ⟨z,hz,show f z∈⋃j,C j from he.symm ▸ haC⟩
  have hLc:IsCompact (f⁻¹'(⋃j,C j)):=Metric.isCompact_of_isClosed_isBounded
    ((isCompact_iUnion hC).isClosed.preimage (return_continuous d c t))
    (iterate_preimage_bounded hd c t (isCompact_iUnion hC).isBounded)
  exact ⟨m,K,idx,w,hKw,hK,(fun i j h=>hKd i j h),hAll,hLc,(hAll.symm ▸ preimage_mono hNest),hKMeet⟩

/-- Every genuine old periodic bush meets the refined forward
invariant union through its own actual postcritical phase. -/
theorem actual_periodic_refined_meets_old {p:ℕ}{F:ℂ→ℂ}{B:Fin p→Set ℂ}{L:Set ℂ}
    (σ:Fin p≃Fin p)(hF:∀i,MapsTo F (B i) (B (σ i)))(hL:MapsTo F L L)
    {i₀:Fin p}{c:ℂ}(hc:c∈B i₀∩L)
    (hCycle:∀j:Fin p,∃n:ℕ,((σ:Fin p→Fin p)^[n]) i₀=j):
    ∀j,(B j∩L).Nonempty:=by
  intro j
  obtain ⟨n,hn⟩:=hCycle j
  exact ⟨(F^[n]) c, hn ▸ actual_cycle_iterate_maps σ B hF n i₀ hc.1,(hL.iterate n) hc.2⟩

end GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
