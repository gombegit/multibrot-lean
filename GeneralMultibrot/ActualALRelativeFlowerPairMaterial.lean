/- True occupied material in BOTH sectors of every distinct
global ray pair at the actual relative flower divider, including
the entire higher-degree portrait. This holds in the flower
itself, not merely in the larger parent filled Julia set. -/
module
public import GeneralMultibrot.ActualRelativeMarkedChildGeometry
public import GeneralMultibrot.ActualArbitraryPairTwoSided
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualALRelativeFlowerFull
@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualArbitraryPairTwoSided GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualPositivePhaseAttachment
open GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALRelativeFlowerPairMaterial
set_option maxHeartbeats 1800000

theorem actual_relative_flower_every_pair_material {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {a:ℝ}(ha:a∈landingAngles d hd c y)
    (hP:(phaseAngle a)^(d^(p*q))=phaseAngle a)
    (hM:∀n:ℕ,0<n→(phaseAngle a)^(d^n)=phaseAngle a→p*q≤n)
    (i:Fin p):
    let b:=(criticalIter d c)^[i.val] y
    let K:=actualFlower L i
    b∈K∧∀A B:ℝ,A<B→B<A+1→A∈landingAngles d hd c b→B∈landingAngles d hd c b→
      b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B):=by
  intro b K
  let C:=fun j:Fin q=>(criticalIter d c)^[j.val*p+i.val+1] '' littleFill L
  have hN:0<p*q:=Nat.mul_pos hy.1 (by omega)
  obtain ⟨hC,⟨u,v,hGap,hInj,hCov,hSector⟩,_⟩:=actual_relative_marked_children_geometry hd hq i.isLt hc hy
    Lold L O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hyK ha hP hM
  have hbK:b∈K:=mem_iUnion.2 ⟨⟨0,by omega⟩,(hC ⟨0,by omega⟩).2.1⟩
  have hbPer:ExactPeriodicPoint d c b p:=exact_periodic_shift hy i.val
  have hμ:cycleMultiplier d c b p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hbPer.periodic)).ne')
  have hμ₀:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hy.periodic)).ne')
  let a₀:ℝ:=(d:ℝ)^i.val*a
  have ha₀:a₀∈landingAngles d hd c b:=actual_shifted_angle_lands (k:=i.val) hd hc.1 ha
  have hP₀:(phaseAngle a₀)^(d^(p*q))=phaseAngle a₀:=(actual_orbit_angle_exact_period hd hc.1 hy hμ₀ hN ha hP hM i.val ha₀).1
  have hAdj(A B:ℝ)(hAB:NextGap (landingAngles d hd c b) A B)(hB1:B<A+1):b∈closure (K∩inside hd c b A B):=by
    obtain ⟨j,hj⟩:=hCov A hAB.1
    obtain ⟨n,hn⟩:=phaseAngle_eq_iff.mp hj
    have hG:NextGap (landingAngles d hd c b) A (v j+n):=by
      rw[hn]
      exact nextGap_shift (fun x hx n=>landingAngles_add_int hx n) (hGap j).1 n
    have he:B=v j+n:=by
      rcases lt_trichotomy B (v j+n) with h|h|h
      · exact (hG.2.2.2.2 B hAB.2.1 ⟨hAB.2.2.1,h⟩).elim
      · exact h
      · exact (hAB.2.2.2.2 (v j+n) hG.2.1 ⟨hG.2.2.1,h⟩).elim
    have hS:inside hd c b A B=inside hd c b (u j) (v j):=by rw[hn,he,inside_shift]
    have hCside:C j\{b}⊆K∩inside hd c b A B:=by
      intro z hz
      rw[hS]
      exact ⟨mem_iUnion.2 ⟨j,hz.1⟩,hSector j hz⟩
    exact closure_mono hCside (closure_puncture_of_connected_nontrivial (hC j).2.2.2.1 (hC j).2.1 (hC j).2.2.2.2)
  exact ⟨hbK,fun A B hAB hB1 hA hB=>actual_periodic_vertex_any_pair_two_sided hd hc.1 hbPer hμ hN ha₀ hP₀ hAdj hAB hB1 hA hB⟩

end GeneralMultibrot.ActualALRelativeFlowerPairMaterial
