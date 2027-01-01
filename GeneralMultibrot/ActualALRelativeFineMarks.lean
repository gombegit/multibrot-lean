/- Complete actual fine cusp data in the one chosen relative model
palette. The physical and model marks are the exact regular fibers
over their respective corresponding marked divider; their complete
global ray families agree under the true hybrid chart.
Reconstructed source only, pending kernel check. -/
module
public import GeneralMultibrot.ActualALRelativePhysicalMarkMatch
public import GeneralMultibrot.ActualFineIslandCompanionPairs

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualFineIslandMarkCensus
open GeneralMultibrot.ActualFineIslandCompanionPairs GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.LittleCycleDynamics
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.PrimitiveHullInversion (stripExp)
open GeneralMultibrot.ActualOldAttachmentTransport (inside outside)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M){t:ℕ}
    (P:FineTimePalette (a:=A.support.a) hd A.time A.support.J
      (fun k=>actualFlower M.packet.Child.L (M.packet.r k)) t t)

def relativePhysicalFineMarks (l:Fin P.m):Set ℂ:=
  {z∈P.D l|((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) z=R.anchor (P.index l)}

def relativeModelFineMarks (l:Fin P.m):Set ℂ:=
  {z∈P.L l|((criticalIter d A.support.a)^[t]) z=
    (criticalIter d A.support.a)^[ (P.index l).val] M.New.y}

theorem actual_AL_relative_fine_mark_data (hc:c∈RepellingInfinite d)(l:Fin P.m):
    let D:=P.D l
    let B:=relativePhysicalFineMarks A M R P l
    let C:=relativeModelFineMarks A M P l
    D⊆filledJuliaSet d c∧B⊆D∧B.Finite∧B.Nonempty∧
    (actualRayLandingPairs hd c B).Finite∧(actualRayLandingPairs hd c B).Nonempty∧
    A.support.J '' B=C∧TrueGlobalMarkMatch hd c A.support.a A.support.J B C∧
    (∀v∈actualRayLandingPairs hd c B,∃a b:ℝ,
      a<b∧b<a+1∧(v.1=stripExp (0,a)∨v.1=stripExp (0,b))∧
      Tendsto (fun u=>physicalStrip hd c (u,a)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun u=>physicalStrip hd c (u,b)) (𝓝[>] 0) (𝓝 v.2)∧
      (D∩inside hd c v.2 a b).Nonempty∧(D∩outside hd c v.2 a b).Nonempty):=by
  intro D B C
  let J:=A.support.J
  let g:=criticalIter d A.support.a
  let F:=((criticalIter d c)^[towerPeriod base T.q (j+1)*t])
  let k:=P.index l
  let K:=actualFlower M.packet.Child.L (M.packet.r k)
  let x:=J.symm (P.z l)
  obtain ⟨hx,hFx,hFull⟩:=actual_AL_relative_fine_full_component A M t P l
  have hComp:connectedComponentIn (F⁻¹'K) x=D:=hFull.symm
  have hPer:ExactPeriodicPoint d c (R.anchor k) (towerPeriod base T.q (j+1)*towerPeriod 1 T'.relative (i+1)):=by
    rw [R.b_eq]
    exact exact_periodic_shift R.yExact _
  have hn:0<towerPeriod base T.q (j+1):=G.per.1
  have hGlob:littleFill A.support.P.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn A.support.P.L
    (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hDF:D⊆filledJuliaSet d c:=(P.sub l).trans ((A.capSub t).trans hGlob)
  have hKF:K⊆filledJuliaSet d c:=(M.marked.coarseSub k).trans ((A.capSub 0).trans hGlob)
  have hBd:B⊆D:=fun z hz=>hz.1
  have hFinite:=actual_fine_mark_landing_pairs_finite_nonempty hd hc hPer
    (M.marked.coarse.compact k) (M.marked.coarse.conn k) hFx (R.bMem k)
  rw [hComp] at hFinite
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  have hImage:J '' B=C:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨P.image l ▸ mem_image_of_mem _ hw.1,?_⟩
      change (g^[t]) (J w)=(g^[k.val]) M.New.y
      rw [←hConj t t w (P.sub l hw.1),hw.2,R.model]
    · rintro ⟨hz,he⟩
      obtain ⟨w,hw,rfl⟩:=(P.image l).symm ▸ hz
      refine ⟨w,⟨hw,J.injective ?_⟩,rfl⟩
      rw [hConj t t w (P.sub l hw),he,R.model]
  have hMatch:=R.match_all t x k (hComp.symm ▸ ((P.sub l).trans (A.capSub t)))
  change TrueGlobalMarkMatch hd c A.support.a J {v∈connectedComponentIn (F⁻¹'K) x|F v=R.anchor k}
    (J '' {v∈connectedComponentIn (F⁻¹'K) x|F v=R.anchor k}) at hMatch
  rw [hComp,show {v∈D|F v=R.anchor k}=B from rfl,hImage] at hMatch
  have hM:=actual_fine_island_every_ray_companion (z₀:=x) (t:=towerPeriod base T.q (j+1)*t) hd hc hPer
    (M.marked.coarse.compact k) (M.marked.coarse.conn k) hKF (R.bMem k) (R.companions k)
  rw [hComp] at hM
  exact ⟨hDF,hBd,hFinite.1,hFinite.2.1,hFinite.2.2.1,hFinite.2.2.2,hImage,hMatch,hM⟩

end GeneralMultibrot.ActualALMeasuredSelection
