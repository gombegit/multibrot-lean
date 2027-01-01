/- Every fine inverse component in the actual normalized lagged
model has a regular fiber bound d^s, and this bound transfers
through the exact hybrid conjugacy to the same actual physical
palette, with no absolute-period degree factor. -/
module
public import GeneralMultibrot.ActualALRelativeAllFineDegree
public import GeneralMultibrot.ActualALPrimaryComponentSelection
public import GeneralMultibrot.ActualALAllIslandDegree
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualFineIslandMarkCensus
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALAllIslandDegree GeneralMultibrot.ActualFineIslandMarkCensus
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000
set_option Elab.async false

theorem actual_AL_relative_palette_onto_primary {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')(s:ℕ):
    let n:=towerPeriod base T.q (j+1)
    let p:=towerPeriod 1 T'.relative (i+1)
    let t:=s*p
    let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
    let F:ℂ→ℂ:=(criticalIter d c)^[n*t]
    ∀P:FineTimePalette (a:=A.support.a) hd A.time A.support.J C t t,
      (∀k,F '' P.D k=C (P.index k))∧∀l,∃k,P.index k=l∧C l⊆P.D k:=by
  intro n p t C F P
  let g:=criticalIter d A.support.a
  let J:=A.support.J
  let L:=(M.S (i+1)).P.L
  let B:=actualFlower L
  have hH:0<A.support.H/(d:ℝ)^N:=div_pos A.support.pos (pow_pos (by positivity) _)
  have hC(z:Fin p):J '' C z=B z:=M.packet.Cimg z
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per hH
    (M.S i).P.L L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  have hK(k:Fin P.m):P.L k=connectedComponentIn ((g^[t])⁻¹' B (P.index k)) (P.z k):=by
    rw[←hC];exact (P.modelComp k).2
  have hZ(k:Fin P.m):g^[t] (P.z k)∈B (P.index k):=hC _ ▸ (P.modelComp k).1
  constructor
  · intro k
    refine subset_antisymm (P.maps k).image_subset ?_
    intro w hw
    have hw':J w∈B (P.index k):=hC _ ▸ mem_image_of_mem _ hw
    obtain ⟨z,hz,hzEq⟩:=actual_fine_component_contains_mark hd A.support.a t (hGeo _).1 (hGeo _).2.1 (hZ k) hw'
    obtain ⟨v,hv,hvEq⟩:= (P.image k).symm ▸ (hK k).symm ▸ hz
    refine ⟨v,hv,J.injective ?_⟩
    change J ((criticalIter d c)^[n*t] v)=J w
    rw[hConj t t v (P.sub k hv),hvEq,hzEq]
  · intro l
    have hInv(z:Fin p):MapsTo (g^[t]) (B z) (B z):=by
      have h:=((hGeo z).2.2.2.2.2.1.iterate s)
      rw[←iterate_mul,Nat.mul_comm] at h;exact h
    have hUnion:(⋃k,P.L k)=(g^[t])⁻¹'(⋃z,B z):=
      P.modelUnion.trans (congrArg (fun S:Set ℂ=>(g^[t])⁻¹' S) (iUnion_congr hC))
    have hBd:Pairwise (Disjoint on B):=fun l r hne=>
      ((M.Z i).cell.disjoint hne).mono (hGeo l).2.2.2.2.2.2 (hGeo r).2.2.2.2.2.2
    obtain ⟨k,hIdx,hSub⟩:=GeneralMultibrot.ActualALPrimaryComponentSelection.actual_primary_component
      (g^[t]) B P.L P.index P.z hK hUnion (fun z=>(hGeo z).2.1)
      (fun z=>⟨_,(hGeo z).2.2.1⟩) hBd hInv l
    refine ⟨k,hIdx,?_⟩
    intro v hv
    have hV:J v∈P.L k:=hSub (hC l ▸ mem_image_of_mem J hv)
    rw[←P.image k] at hV
    obtain ⟨w,hw,he⟩:=hV
    exact J.injective he ▸ hw
end GeneralMultibrot.ActualALMeasuredSelection
