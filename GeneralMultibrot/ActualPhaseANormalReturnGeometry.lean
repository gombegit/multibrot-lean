/- The true Phase A flower return is controlled on a physical
neighborhood of the flower, with uniform constants depending only
on d and the central width bound. This is the normal-family input
of the bounded bush rigidity argument (not rigidity itself). -/
module
public import GeneralMultibrot.ActualReturnMetricNeighborhood
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualComponentVisitDegree
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_PhaseA_metric_return_neighborhood {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S₀:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    {ι:Type}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys (flowerComplement Lnew 1) F P h)
    (idx:Fin p→ι)(hIdx:Injective idx)
    {φ θ:Fin p→ℂ→ℂ}
    (E:∀i:Fin p,ExteriorPair (actualFlower Lnew i) (φ i) (θ i))
    (A:∀i:Fin p,UniversalEnd (flowerComplement Lnew 1) (𝓝ˢ (actualFlower Lnew i))
      (θ i) (P (idx i)) (h (idx i)))
    {B:ℝ}(hB:0<B)(hC:(h (idx ⟨p-1,by have:=hy.1;omega⟩))⁻¹≤B)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let η:=Real.exp (-(32*π*L^2/(1/(4*B))+1))
    let R:=1+η/2
    let r:=1+η/4
    let ε:=Real.exp (-(2*π*((d:ℝ)*roundEnergyBound r L)+1))
    ∀i:Fin p,let K:=actualFlower Lnew i
      let U:=connectedComponentIn (((criticalIter d c)^[p])⁻¹' roundInside K (θ i) R)
        ((criticalIter d c)^[i.val] N.y)
      IsOpen U∧K⊆U∧
        (∀z∈K,∀t∈K,∀w∉U,dist z t*ε≤dist z w)∧
        (∀z:ℂ,∀s:ℝ,0<s→K⊆closedBall z s→
          ∀w∈U,dist ((criticalIter d c)^[p] w) z≤s*R):=by
  intro η R r ε i K U
  have hη:0<η:=Real.exp_pos _
  have hr:1<r:=by dsimp [r];linarith
  have hrR:r<R:=by dsimp [r,R];linarith
  obtain ⟨D,hD,hDis⟩:=actual_PhaseA_uniform_bush_metric_collars hd hq hc hy Lold Lnew O G S₀ N hSub
    H idx hIdx E A hB hC hL0 hL
  have hKsub:∀j,actualFlower Lnew j⊆D j:=fun j=>subset_union_left.trans (hD j).2.2.1
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lnew O G S₀ N hSub
  have hMap:MapsTo ((criticalIter d c)^[p]) K K:=(hGeo i).2.2.2.2.2.1
  have ha:((criticalIter d c)^[i.val] N.y)∈K:=(hGeo i).2.2.1
  have hFib:=actual_PhaseA_collar_return_fiber_bound hd Lnew (by omega:q>0) G.zero
    (fun j=>(hD j).1) hKsub hDis i (hKsub i (hMap ha))
  have hVD:roundInside K (θ i) R⊆D i:=by
    rw [actual_round_inside_eq (E i)]
    refine subset_trans (union_subset_union_right _ (image_mono ?_)) (hD i).2.2.1
    intro w hw
    refine ⟨hw.1,hw.2.trans ?_⟩
    change R<1+η
    dsimp [R]
    linarith
  exact actual_return_metric_neighborhood hd c (hGeo i).1 (hGeo i).2.1 (E i) hMap ha hr hrR
    (hD i).1.isBounded hVD hFib hL0 hL

end GeneralMultibrot.ActualCircleEnergySeparation
