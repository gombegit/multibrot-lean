/- Actual regular fine component degree at ANY time t<=s*p,
especially the genuine S5 rotation time t<p with s=1.
The true critical visit count on a partial cycle is bounded
by completing that real cyclic itinerary, never by d^t.
Source-only until fresh revalidation. -/
module
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualALAllIslandDegree
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualFineIslandMarkCensus
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALAllIslandDegree GeneralMultibrot.ActualFineIslandMarkCensus
open GeneralMultibrot.ActualFineIslandReturnPeriod
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000
set_option Elab.async false

theorem actual_AL_relative_partial_fine_fiber_degree {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')(s t:ℕ)
    (ht:t≤s*towerPeriod 1 T'.relative (i+1)):
    let n:=towerPeriod base T.q (j+1)
    let p:=towerPeriod 1 T'.relative (i+1)
    let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
    let F:ℂ→ℂ:=(criticalIter d c)^[n*t]
    ∀P:FineTimePalette (a:=A.support.a) hd A.time A.support.J C t t,
    ∀k:Fin P.m,∀w∈C (P.index k),w∉criticalValueSet d c (n*t)→
      {z:ℂ|z∈P.D k∧F z=w}.ncard≤d^s:=by
  intro n p C F P k w hw hReg
  let g:=criticalIter d A.support.a
  let J:=A.support.J
  let L:=(M.S (i+1)).P.L
  let B:=actualFlower L
  have hH:0<A.support.H/(d:ℝ)^N:=div_pos A.support.pos (pow_pos (by positivity) _)
  have hC(z:Fin p):J '' C z=B z:=M.packet.Cimg z
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per hH
    (M.S i).P.L L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  have hFull:=actual_state_next_flower_full hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per
    (M.S i).P.L L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  have hp:0<p:=by exact (M.Z (i+1)).per.1
  let i₀:Fin p:=⟨0,hp⟩
  have hBc(z:Fin p):IsCompact (B z):=(hGeo z).1
  have hBconn(z:Fin p):IsConnected (B z):=⟨⟨_,(hGeo z).2.2.1⟩,(hGeo z).2.1⟩
  have hBfull(z:Fin p):IsPreconnected (B z)ᶜ:=(hFull z).1
  have hBnt(z:Fin p):(B z).Nontrivial:=(hFull z).2
  have hBd:Pairwise (Disjoint on B):=fun l r hne=>
    ((M.Z i).cell.disjoint hne).mono (hGeo l).2.2.2.2.2.2 (hGeo r).2.2.2.2.2.2
  have hc:A.support.a∈B i₀:=by
    let q:=T'.relative (i+1)
    let k₀:Fin q:=⟨0,by have:2≤q:=(T'.bound (i+1)).1;omega⟩
    refine mem_iUnion.2 ⟨k₀,?_⟩
    change A.support.a∈(g^[k₀.val*p+i₀.val+1]) '' littleFill L
    simp only[k₀,i₀,Nat.zero_mul,Nat.zero_add,iterate_one]
    exact ⟨0,(M.S (i+1)).geom.zero,criticalIter_zero (by omega) _⟩
  have hMove:∀z:Fin p,MapsTo g (B z) (B (finRotate p z)):=actual_flower_forward_rotate L
  have hCycle:=actual_finRotate_full_cycle hp
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  have hReg':J w∉criticalValueSet d A.support.a t:=by
    rintro ⟨r,hr,hEq⟩
    have hN:1≤n:=G.per.1
    have hZ:(0:ℂ)∈G.K 0:=A.zero
    have hCon:=hConj 0 r 0 hZ
    change J ((criticalIter d c)^[n*r] 0)=g^[r] (J 0) at hCon
    rw[A.support.zero] at hCon
    have he:w=(criticalIter d c)^[n*r] 0:=J.injective (hEq.symm.trans hCon.symm)
    apply hReg
    exact ⟨n*r,⟨Nat.mul_pos hN hr.1,Nat.mul_le_mul_left n hr.2⟩,he.symm⟩
  have hK:P.L k=connectedComponentIn ((g^[t])⁻¹' B (P.index k)) (P.z k):=by rw[←hC];exact (P.modelComp k).2
  have hZ:g^[t] (P.z k)∈B (P.index k):=hC _ ▸ (P.modelComp k).1
  have hw':J w∈B (P.index k):=hC _ ▸ mem_image_of_mem J hw
  have hCount₀:=actual_arbitrary_fine_degree_le hd A.support.a (finRotate p) B hBc hBconn hBfull hBnt hBd hMove hc
    t (P.index k) (P.z k) (J w) hZ hw' hReg'
  have hMono:incomingVisits (finRotate p) i₀ t (P.index k) ≤ incomingVisits (finRotate p) i₀ (s*p) (P.index k):=by
    unfold incomingVisits
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
    intro r hr hn
    positivity
  have hFullCount:=criticalVisits_full_cycles (finRotate p) (P.index k) hCycle s ((finRotate p).symm i₀)
  rw [criticalVisits_sum,(finRotate p).apply_symm_apply] at hFullCount
  have hVisits:incomingVisits (finRotate p) i₀ t (P.index k)≤s:=hMono.trans_eq hFullCount
  have hCount:=hCount₀.trans (Nat.pow_le_pow_right (by omega:0<d) hVisits)
  have hSet:J '' {z:ℂ|z∈P.D k∧F z=w}={z:ℂ|z∈P.L k∧g^[t] z=J w}:=by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨P.image k ▸ mem_image_of_mem J hv.1,by rw[←hConj t t v (P.sub k hv.1),←show F v=(criticalIter d c)^[n*t] v from rfl,hv.2]⟩
    · rintro ⟨hz,he⟩
      obtain ⟨v,hv,rfl⟩:= (P.image k).symm ▸ hz
      exact ⟨v,⟨hv,J.injective (by rw[show F v=(criticalIter d c)^[n*t] v from rfl,hConj t t v (P.sub k hv),he])⟩,rfl⟩
  rw[←Set.ncard_image_of_injective _ J.injective,hSet,hK]
  exact hCount
end GeneralMultibrot.ActualALMeasuredSelection
