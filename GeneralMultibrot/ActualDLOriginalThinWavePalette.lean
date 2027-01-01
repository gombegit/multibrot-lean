/-
The genuine common thin target ring and all fixed target
side waves, indexed by the actual whole inverse-petal union.
Both thin families use one target ring on the SAME old
original physical Bprev. The target relative degree is at most
d^(2*b^3), independent of lag and absolute period.
Source-only recovery.
-/
module
public import GeneralMultibrot.ActualDLOriginalThinPetalFamily
public import GeneralMultibrot.ActualDLActualFixedWavePalette
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDLPhysicalObstaclePalette GeneralMultibrot.ActualDLActualFixedWavePalette
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLFixedSewnTargetWaves GeneralMultibrot.ActualDLContextChainAttachments
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_original_thin_wave_palette {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (Tr:OriginalPrunedTargets (n:=towerPeriod base T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i))
    (hc:c∈RepellingInfinite d)
    (s:ℕ){K Ephys:Set ℂ}
    (V:OriginalThinComponents (s:=s) (K:=K) (Ephys:=Ephys) F k Tr)
    (P:OriginalThinPetalFamily V)
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    {Dmax m:ℕ}(hDmax:d^(2*(T.q (j+1)*T.q (j+2)*T.q (j+3)))≤Dmax)
    (hDy:((d^(2*(T.q (j+1)*T.q (j+2)*T.q (j+3))):ℕ):ℝ)≤2^m)
    {M:ℝ}(hM:0≤M)(hWidth:Bprev.h⁻¹≤M):
    let t:=towerPeriod base T.q (j+2)*s
    let W:=K∩((criticalIter d c)^[t])⁻¹'Tr.Tn
    ∃D:RingCoordinates Bprev.D (Bprev.H ''Tr.Tn),
      ∃Pn:PhysicalObstaclePalette (t:=t) hd c (W:=W) A₀ Bprev D M Dmax m (Σ v:Fin 2,P.ι v),
        (∀v l,Pn.source ⟨v,l⟩=P.U v l)∧D.h⁻¹≤M:=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let u:=T.q (j+1)
  let q:=T.q (j+2)
  let r:=T.q (j+3)
  let f:=criticalIter d c
  let Rf:=f^[p*s]
  let Tn:=Tr.Tn
  let B:=actualFlower Gp.R.L
  let b:=fun i:Fin n=>f^[i.val] Gp.y
  let W:=K∩Rf⁻¹'Tn
  let ι:=Σ v:Fin 2,P.ι v
  have hn:0<n:=Gp.per.1
  have hp:0<p:=Gn.per.1
  have hu:0<u:=by have:=(T.stage (j+1)).S.q_ge;omega
  have hq:0<q:=by have:=(T.stage (j+2)).S.q_ge;omega
  have hr:0<r:=by have:=(T.stage (j+3)).S.q_ge;omega
  have hPq:0<p*q:=Nat.mul_pos hp hq
  have hRel:(p*q)*r=n*(u*q*r):=by change (n*u*q)*r=n*(u*q*r);ring
  let idx:ι→Fin ((p*q)*r):=fun l=>⟨(P.index l.1 l.2).val*(p*q)+V.target.val,by
    have ht:((P.index l.1 l.2).val+1)*(p*q)≤(p*q)*r:=by
      rw [Nat.mul_comm (p*q) r]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (P.index l.1 l.2).isLt)
    rw [Nat.add_mul,one_mul] at ht
    exact lt_of_lt_of_le (Nat.add_lt_add_left V.target.isLt _) ht⟩
  let Source:ι→Set ℂ:=fun l=>P.U l.1 l.2
  let Target:ι→Set ℂ:=fun l=>f^[(idx l).val+1] ''littleFill Ga.R.L
  have hTargetSub(l:ι):Target l⊆Tn:=by
    intro z hz
    exact V.targetIn (mem_iUnion.2 ⟨P.index l.1 l.2,hz⟩)
  have hMu:cycleMultiplier d c Tr.y' (p*q)≠0:=
    norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ Tr.per.periodic)).ne')
  have hTargetGeom(l:ι):IsCompact (Target l)∧IsConnected (Target l)∧IsPreconnected (Target l)ᶜ∧
      (Target l).Nontrivial∧Target l⊆Tn:=by
    obtain ⟨hC,hD,hF,hN,_,_,_⟩:=actual_arbitrary_marked_child_phase hc.1 Ga.R Tr.level Tr.per hMu Tr.phaseFixed ((idx l).val+1)
    exact ⟨hC,hD,hF,hN,hTargetSub l⟩
  have hSourceGeom(l:ι):IsCompact (Source l)∧IsConnected (Source l)∧IsPreconnected (Source l)ᶜ∧(Source l).Nontrivial:=by
    have h:=P.facts l.1 l.2
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hSsub(l:ι):Source l⊆W:=(P.facts l.1 l.2).1.trans (V.physicalIn l.1).2
  have hComponent(l:ι):∃x,Rf x∈Target l∧Source l=connectedComponentIn (Rf⁻¹'Target l) x:=by
    obtain ⟨x,hx⟩:=(hSourceGeom l).2.2.2.nonempty
    have h:=P.facts l.1 l.2
    have he:Source l=connectedComponentIn (Rf⁻¹'Target l) x:=h.2.2.2.2.2.2.2.2 x hx
    exact ⟨x,connectedComponentIn_subset (Rf⁻¹'Target l) x (he ▸ hx),he⟩
  have hAtt(l:ι):Attached hd c (Source l):=by
    intro z hz
    obtain ⟨R,hR,_,hZ,hDis,hCl⟩:=(P.facts l.1 l.2).2.2.2.2.2.2.1 z hz
    exact ⟨R,hR,hZ,hDis,hCl⟩
  let U:Set ℂ:=(ActualOldStarCells.outer d c 1)ᶜ
  have hUEq:U={z:ℂ|greenPotential d c z<1}:=by ext z;simp [U,ActualOldStarCells.outer,not_le]
  have hGeo:IsOpen U∧IsSimplyConnected U∧IsBounded U:=
    hUEq.symm ▸ actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)
  obtain ⟨hUo,hUs,hUb⟩:=hGeo
  have hBU:∀j,B j⊆U:=fun j z hz=>by
    rw [hUEq]
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (Gp.global j hz)]
    norm_num
  have hBack:(criticalIter d c)⁻¹'U⊆U:=by
    rw [hUEq]
    intro z hz
    change greenPotential d c (criticalIter d c z)<1 at hz
    rw [greenPotential_step d hd] at hz
    change greenPotential d c z<1
    nlinarith [greenPotential_nonneg d hd c z,show 1≤(d:ℝ) by exact_mod_cast (show 1≤d by omega)]
  have hStrip(l:ι):Tn∩Tr.level.W (idx l)⊆f^[(idx l).val] ''(f ''littleFill Ga.R.L):=by
    apply Tr.thinStrip
    change ((P.index l.1 l.2).val*(p*q)+V.target.val)%(p*q)=((q-1)*p+k.val)%(p*q)
    rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,V.targetVal]
    rfl
  have hTN:Tn⊆B i:=Tr.thinGeom.2.2.2.2.1.trans Tr.fatGeom.2.2.2.2.1
  have hTG:Tn⊆filledJuliaSet d c:=hTN.trans (Gp.global i)
  obtain ⟨i₀,hi₀⟩:=Gp.cv
  have hFix:f^[(p*q)*r] Tr.y'=Tr.y':=by
    rw [iterate_mul]
    exact (show IsFixedPt (f^[p*q]) Tr.y' from Tr.per.periodic.2).iterate r
  obtain ⟨D,hD,_,D₀,RD₀,hWave⟩:=actual_fixed_target_wave_palette hd (Nat.mul_pos (Nat.mul_pos hu hq) hr)
    hRel hc.1 (finRotate n) B b Gp.anchor Gp.compact (fun i=>⟨(Gp.nontrivial i).nonempty,Gp.conn i⟩)
    Gp.full Gp.nontrivial Gp.disjoint Gp.maps hi₀ (GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle hn) hUo hUb
    hUs.isPathConnected.isConnected.isPreconnected hBU hBack i Bprev Ga.R Tr.level hFix Tr.phaseFixed
    Tr.thinGeom.1 Tr.thinGeom.2.1 Tr.thinGeom.2.2.1 Tr.thinGeom.2.2.2.1 hTN
    Tr.thinGeom.2.2.2.2.2 hTG Tr.thinInv
    ((Tr.retained (((p*q)*r)*2)).2) idx hTargetGeom hStrip hDmax hDy hM hWidth
  let Pn:PhysicalObstaclePalette (t:=p*s) hd c (W:=W) A₀ Bprev D M Dmax m ι:=
    ⟨Source,Target,hSourceGeom,fun l=>⟨(hTargetGeom l).1,(hTargetGeom l).2.1,
      (hTargetGeom l).2.2.1,(hTargetGeom l).2.2.2.1⟩,hSsub,hTargetSub,
      hAtt,hComponent,D₀,RD₀,fun l=>Classical.choice (hWave l)⟩
  exact ⟨D,Pn,fun _ _=>rfl,hD⟩

end GeneralMultibrot.ActualALMeasuredSelection
