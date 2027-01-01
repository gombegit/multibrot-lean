/-
Actual four-piece earlier physical reservoir. The fat target
is the genuine complete retained pruning (with every actual
critical value), not only the selected small child. The true
four inverse petals are inside the selected inflated current
flower; their exact target phase indices produce the fixed
target wave palette using only twice the child-to-earlier
relative degree. The same earlier original FilledEnd is
kept throughout. Source-only pending verification.
-/
module
public import GeneralMultibrot.ActualDLOriginalFatObstaclePalette
public import GeneralMultibrot.ActualDLOriginalPrunedTargetPacket
public import GeneralMultibrot.ActualDLActualFixedWavePalette
public import GeneralMultibrot.ActualDLPhysicalObstaclePalette
public import GeneralMultibrot.ActualDLSelectedLagEarlierContext
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLRelativeTargetPhaseIndices GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualDLActualFixedWavePalette GeneralMultibrot.ActualDLPhysicalObstaclePalette
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFixedSewnTargetWaves
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
open GeneralMultibrot.CanonicalFullContinuum (ReflectedOrdinaryEnd)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000


/-- The genuine target-side fixed waves for any one actual fat
petal, chosen before the short-depth measured prefix. -/
theorem actual_H4_fixed_fat_target_waves
    {d base:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (Tr:OriginalPrunedTargets (n:=towerPeriod base T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i))
    (hc:c∈multibrotSet d)(u₀:ℕ)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    {Dmax m:ℕ}(hMax:d^(2*(T.q (j+1)*T.q (j+2)))≤Dmax)
    (hDy:((d^(2*(T.q (j+1)*T.q (j+2))):ℕ):ℝ)≤2^m)
    {M:ℝ}(hM:0≤M)(hWidth:Bprev.h⁻¹≤M):
    let Q:=targetPetal (F.C k) Gn.R u₀
    ∃D:RingCoordinates Bprev.D (Bprev.H ''Tr.Tf),
      ∃D₀:RingCoordinates Bprev.D (Bprev.H ''Q),
      ∃RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h,
        D.h⁻¹≤M∧Nonempty (FixedTargetWaves d D₀ D RD₀ M Dmax m):=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let u:=T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let q:=T.q (j+2)
  let r:=u*q
  let f:=criticalIter d c
  let B:=actualFlower Gp.R.L
  let a:=fun i:Fin n=>f^[i.val] Gp.y
  let V:Set ℂ:=(ActualOldStarCells.outer d c 1)ᶜ
  let C:=F.C k
  let Fat:=F.fat k
  let Tf:=Tr.Tf
  have hn:0<n:=Gp.per.1
  have hu:0<u:=by have:=(T.stage (j+1)).S.q_ge;omega
  have hp:0<p:=Gn.per.1
  have hq:2≤q:=(T.stage (j+2)).S.q_ge
  have hnchild:p*q=n*r:=by change n*u*q=n*(u*q);ring
  have hCi:C.i=k:=(F.ctx k).2.2.2
  let idx:Fin 1→Fin (p*q):=fun _=>targetPhase hp (by omega:0<q) k (q-1+u₀)
  let Target:Fin 1→Set ℂ:=fun j=>f^[(idx j).val+1] ''littleFill Gn.R.L
  have hRet:=actual_return_image_little_fill hd Gn.R.L Gn.R.component Gn.R.connected Gn.R.bounded Gn.R.zero
  have hTarget(j:Fin 1):targetPetal C Gn.R u₀=Target j:=by
    dsimp [Target,targetPetal,idx]
    rw [hCi]
    exact actual_relative_target_phase_image hp (by omega:0<q) Gn.R.L hRet k (q-1+u₀)
  have hTargetGeom(j:Fin 1):IsCompact (Target j)∧IsConnected (Target j)∧
      IsPreconnected (Target j)ᶜ∧(Target j).Nontrivial∧Target j⊆Tf:=by
    rw [←hTarget j]
    obtain ⟨hC,hD,hF,hN,_,_⟩:=Fat.physicalQ u₀
    exact ⟨hC,hD,hF,hN,(actual_original_target_petal_in_flower F k _).trans Tr.baseRetained⟩
  have hVEq:V={z:ℂ|greenPotential d c z<1}:=by
    ext z
    simp [V,ActualOldStarCells.outer,not_le]
  have hGeo:IsOpen V∧IsSimplyConnected V∧IsBounded V:=
    hVEq.symm ▸ actual_green_sublevel_properties hd hc (show (0:ℝ)<1 by norm_num)
  obtain ⟨hVo,hVs,hVb⟩:=hGeo
  have hBV:∀i,B i⊆V:=fun i z hz=>by
    rw [hVEq]
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (Gp.global i hz)]
    norm_num
  have hBack:(criticalIter d c)⁻¹'V⊆V:=by
    rw [hVEq]
    intro z hz
    change greenPotential d c (criticalIter d c z)<1 at hz
    rw [greenPotential_step d hd] at hz
    change greenPotential d c z<1
    nlinarith [greenPotential_nonneg d hd c z,show 1≤(d:ℝ) by exact_mod_cast (show 1≤d by omega)]
  obtain ⟨i₀,hi₀⟩:=Gp.cv
  have hStrip(j:Fin 1):Tf∩F.level.W (idx j)⊆f^[(idx j).val] ''(f ''littleFill Gn.R.L):=by
    apply Tr.fatStrip
    exact actual_relative_target_phase_outer_residue hp (by omega:0<q) ⟨u,rfl⟩ k _
  have hTG:Tf⊆filledJuliaSet d c:=Tr.fatGeom.2.2.2.2.1.trans (Gp.global i)
  have hFix:(criticalIter d c)^[p*q] F.y=F.y:=by
    rw [iterate_mul]
    exact (show IsFixedPt ((criticalIter d c)^[p]) F.y from F.per.periodic.2).iterate q
  obtain ⟨D,hD,_,D₀,RD₀,hWave⟩:=actual_fixed_target_wave_palette hd (Nat.mul_pos hu (by omega)) hnchild hc
    (finRotate n) B a Gp.anchor Gp.compact (fun i=>⟨(Gp.nontrivial i).nonempty,Gp.conn i⟩)
    Gp.full Gp.nontrivial Gp.disjoint Gp.maps hi₀ (actual_finRotate_full_cycle hn) hVo hVb
    hVs.isPathConnected.isConnected.isPreconnected hBV hBack i Bprev Gn.R F.level hFix F.phaseFixed
    Tr.fatGeom.1 Tr.fatGeom.2.1 Tr.fatGeom.2.2.1 Tr.fatGeom.2.2.2.1
    Tr.fatGeom.2.2.2.2.1 Tr.fatGeom.2.2.2.2.2 hTG Tr.fatInv
    ((Tr.retained ((p*q)*2)).1) idx hTargetGeom hStrip hMax hDy hM hWidth
  let z:Fin 1:=0
  have hEq:targetPetal C Gn.R u₀=Target z:=hTarget z
  -- Transport the actual existing ring and its wave record along
  -- the single identical compact argument, before any short data.
  have hCast:∀Q Q':Set ℂ,Q=Q'→
      (∃D₀:RingCoordinates Bprev.D (Bprev.H ''Q'),
        ∃RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h,
          Nonempty (FixedTargetWaves d D₀ D RD₀ M Dmax m))→
      (∃D₀:RingCoordinates Bprev.D (Bprev.H ''Q),
        ∃RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h,
          Nonempty (FixedTargetWaves d D₀ D RD₀ M Dmax m)):=by
    intro Q Q' he
    cases he
    exact id
  obtain ⟨D₁,RD₁,hW₁⟩:=hCast _ _ hEq ⟨D₀ z,RD₀ z,hWave z⟩
  exact ⟨D,D₁,RD₁,hD,hW₁⟩

end GeneralMultibrot.ActualALMeasuredSelection
