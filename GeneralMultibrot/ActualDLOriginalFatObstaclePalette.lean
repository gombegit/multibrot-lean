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
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_original_target_petal_in_flower {d p q:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(u:ℕ):
    targetPetal (F.C k) N u⊆actualFlower N.L k:=by
  let C:=F.C k
  let f:=criticalIter d c
  let j:=q-1+u
  let a:Fin q:=⟨j%q,Nat.mod_lt _ C.hq⟩
  have hCi:C.i=k:=(F.ctx k).2.2.2
  have hRet:=actual_return_image_little_fill hd N.L N.component N.connected N.bounded N.zero
  have he:j*p+k.val+1=a.val*p+k.val+1+(p*q)*(j/q):=by
    dsimp[a]
    have h:=Nat.mod_add_div j q
    conv_lhs=>rw[←h]
    ring
  intro z hz
  change z∈f^[j*p+C.i.val+1] ''littleFill N.L at hz
  rw [hCi,he,iterate_add,image_comp,actual_return_cycle_image N.L hRet] at hz
  exact mem_iUnion.2 ⟨a,hz⟩

/-- Enlarge only the containing compact of a true fat chain;
all chosen obstacle, sector and cutpoint records retain the
same physical identity. -/
def enlargeFatGeometry {d:ℕ}{hd:2≤d}{c:ℂ}{E W B:Set ℂ}
    (G:FiniteFatPrefixGeometry hd c E B)(h:E⊆W):FiniteFatPrefixGeometry hd c W B where
  C:=G.C
  w:=G.w
  V:=G.V
  t:=G.t
  tPos:=G.tPos
  Bcompact:=G.Bcompact
  Bconnected:=G.Bconnected
  BT:=G.BT.trans h
  C0:=G.C0
  Cgeom:=G.Cgeom
  Csub:=fun i s hs=>(G.Csub i s hs).trans h
  touch:=G.touch
  disj:=G.disj
  baseTouch:=G.baseTouch
  vertex:=G.vertex
  window:=G.window
  distinct:=G.distinct
  attached:=G.attached

/-- Actual fat palette on SAME selected earlier original cap,
with fixed target waves. Source time is s current periods;
the wave comparison uses only the true two full child return
cycles, i.e. d^(2*q_prev*q), independent of the large lag. -/
theorem actual_original_fat_obstacle_palette {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (hParent:actualFlower Gn.R.L k⊆actualFlower Gp.R.L i)
    (Tr:OriginalPrunedTargets (n:=towerPeriod base T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i))
    (hc:c∈multibrotSet d)
    (s:ℕ)(hs:3*T.q (j+2)+10≤s)
    {K Ephys:Set ℂ}{x:ℂ}
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gn.R.L k) x)
    (hBase:actualFlower Gn.R.L k⊆Ephys)(hEn:Ephys.Nonempty)(hEK:Ephys⊆K)
    {Dmax m:ℕ}(hMax:d^(2*(T.q (j+1)*T.q (j+2)))≤Dmax)
    (hDy:((d^(2*(T.q (j+1)*T.q (j+2))):ℕ):ℝ)≤2^m)
    {M:ℝ}(hM:0≤M)(hWidth:Bprev.h⁻¹≤M):
    let t:=towerPeriod base T.q (j+2)*s
    let Rf:ℂ→ℂ:=(criticalIter d c)^[t]
    let W:=K∩Rf⁻¹'Tr.Tf
    let C:=F.C k
    let Fat:=F.fat k
    let Mbase:=⋃j:Fin (T.q (j+2)),(criticalIter d F.a)^[j.val] ''littleFill F.L.L
    ∃Gf:FiniteFatPrefixGeometry hd c W (C.H.symm ''Mbase),
      C.H.symm ''Mbase=actualFlower Gn.R.L k∧
      Gf.C=(fun u=>C.H.symm ''Fat.R u)∧
      Gf.t=(fun l:Fin 4=>if l=0 then T.q (j+2)-1 else if l=1 then T.q (j+2)+1 else if l=2 then 2*T.q (j+2)-1 else 2*T.q (j+2)+1)∧
      (∀y∈Ephys,y∈closure (Fat.W (2*T.q (j+2)+2)).S.reg→∀j,y∈closure (Gf.V j).reg)∧
      ∃D:RingCoordinates Bprev.D (Bprev.H ''Tr.Tf),
      ∃Pf:PhysicalObstaclePalette (t:=t) hd c (W:=W) A₀ Bprev D M Dmax m (Fin 4),
        (∀j,Pf.source j=Gf.C (Gf.t j))∧D.h⁻¹≤M:=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let u:=T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let q:=T.q (j+2)
  let r:=u*q
  let t:=p*s
  let f:=criticalIter d c
  let Rf:=f^[t]
  let B:=actualFlower Gp.R.L
  let a:=fun i:Fin n=>f^[i.val] Gp.y
  let V:Set ℂ:=(ActualOldStarCells.outer d c 1)ᶜ
  let C:=F.C k
  let Fat:=F.fat k
  let Tf:=Tr.Tf
  let W:=K∩Rf⁻¹'Tf
  let b:=actualFlower Gn.R.L k
  let Mbase:=⋃j:Fin q,(criticalIter d F.a)^[j.val] ''littleFill F.L.L
  have hn:0<n:=Gp.per.1
  have hu:0<u:=by have:=(T.stage (j+1)).S.q_ge;omega
  have hp:0<p:=Gn.per.1
  have hq:2≤q:=(T.stage (j+2)).S.q_ge
  have hnchild:p*q=n*r:=by change n*u*q=n*(u*q);ring
  have hCi:C.i=k:=(F.ctx k).2.2.2
  obtain ⟨G₀,hBaseEq,hC,hIndices,hWin,hTerm⟩:=
    actual_original_fat_prefix_at_selected F k s hq hs hE hBase hEn (Gn.compact k) (Gn.conn k)
  have hEW:Ephys⊆W:=by
    intro z hz
    refine ⟨hEK hz,Tr.baseRetained ?_⟩
    rw [hE] at hz
    exact connectedComponentIn_subset (Rf⁻¹'actualFlower Gn.R.L k) x hz
  let Gf:=enlargeFatGeometry G₀ hEW
  have hbound : 3*T.q (j+1+1)+10≤s := hs
  have hTimes(j:Fin 4):Gf.t j≤s:=by
    change G₀.t j≤s
    rw [hIndices]
    fin_cases j <;> simp <;> omega
  let idx:Fin 4→Fin (p*q):=fun j=>targetPhase hp (by omega:0<q) k (q-1+(s-Gf.t j))
  let Source:Fin 4→Set ℂ:=fun j=>C.H.symm ''Fat.R (Gf.t j)
  let Target:Fin 4→Set ℂ:=fun j=>f^[(idx j).val+1] ''littleFill Gn.R.L
  have hRet:=actual_return_image_little_fill hd Gn.R.L Gn.R.component Gn.R.connected Gn.R.bounded Gn.R.zero
  have hTarget(j:Fin 4):targetPetal C Gn.R (s-Gf.t j)=Target j:=by
    dsimp [Target,targetPetal,idx]
    rw [hCi]
    exact actual_relative_target_phase_image hp (by omega:0<q) Gn.R.L hRet k (q-1+(s-Gf.t j))
  have hTargetGeom(j:Fin 4):IsCompact (Target j)∧IsConnected (Target j)∧
      IsPreconnected (Target j)ᶜ∧(Target j).Nontrivial∧Target j⊆Tf:=by
    rw [←hTarget]
    obtain ⟨hC,hD,hF,hN,_,_⟩:=Fat.physicalQ (s-Gf.t j)
    exact ⟨hC,hD,hF,hN,(actual_original_target_petal_in_flower F k _).trans Tr.baseRetained⟩
  have hSourceGeom(j:Fin 4):IsCompact (Source j)∧IsConnected (Source j)∧
      IsPreconnected (Source j)ᶜ∧(Source j).Nontrivial:=by
    obtain ⟨hC,hD,hF,hN,_⟩:=Fat.physicalP (Gf.t j)
    exact ⟨hC,hD,hF,hN⟩
  have hSource(j:Fin 4):Source j=Gf.C (Gf.t j):=by change Source j=G₀.C (G₀.t j);rw[hC];rfl
  have hSsub(j:Fin 4):Source j⊆W:=by rw [hSource];exact Gf.Csub j _ le_rfl
  have hComponent(j:Fin 4):∃x,Rf x∈Target j∧Source j=connectedComponentIn (Rf⁻¹'Target j) x:=by
    obtain ⟨x,hx⟩:=(hSourceGeom j).2.2.2.nonempty
    have he:Source j=connectedComponentIn (Rf⁻¹'Target j) x:=by
      rw [←hTarget]
      exact Fat.physicalComp (Gf.t j) s (hTimes j) x hx
    exact ⟨x,connectedComponentIn_subset (Rf⁻¹'Target j) x (he ▸ hx),he⟩
  have hAtt(j:Fin 4):Attached hd c (Source j):=(Fat.physicalAttached (Gf.t j)).2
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
  have hStrip(j:Fin 4):Tf∩F.level.W (idx j)⊆f^[(idx j).val] ''(f ''littleFill Gn.R.L):=by
    apply Tr.fatStrip
    exact actual_relative_target_phase_outer_residue hp (by omega:0<q) ⟨u,rfl⟩ k _
  have hTG:Tf⊆filledJuliaSet d c:=Tr.fatGeom.2.2.2.2.1.trans (Gp.global i)
  have hFix:(criticalIter d c)^[p*q] F.y=F.y:=by rw[iterate_mul];exact (show IsFixedPt ((criticalIter d c)^[p]) F.y from F.per.periodic.2).iterate q
  obtain ⟨D,hD,_,D₀,RD₀,hWave⟩:=actual_fixed_target_wave_palette hd (Nat.mul_pos hu (by omega)) hnchild hc
    (finRotate n) B a Gp.anchor Gp.compact (fun i=>⟨(Gp.nontrivial i).nonempty,Gp.conn i⟩)
    Gp.full Gp.nontrivial Gp.disjoint Gp.maps hi₀ (actual_finRotate_full_cycle hn) hVo hVb
    hVs.isPathConnected.isConnected.isPreconnected hBV hBack i Bprev Gn.R F.level hFix F.phaseFixed
    Tr.fatGeom.1 Tr.fatGeom.2.1 Tr.fatGeom.2.2.1 Tr.fatGeom.2.2.2.1
    Tr.fatGeom.2.2.2.2.1 Tr.fatGeom.2.2.2.2.2 hTG Tr.fatInv
    ((Tr.retained ((p*q)*2)).1) idx hTargetGeom hStrip hMax hDy hM hWidth
  let Pf:PhysicalObstaclePalette (t:=t) hd c (W:=W) A₀ Bprev D M Dmax m (Fin 4):=
    ⟨Source,Target,hSourceGeom,fun j=>⟨(hTargetGeom j).1,(hTargetGeom j).2.1,
      (hTargetGeom j).2.2.1,(hTargetGeom j).2.2.2.1⟩,hSsub,fun j=>(hTargetGeom j).2.2.2.2,
      hAtt,hComponent,D₀,RD₀,fun j=>Classical.choice (hWave j)⟩
  exact ⟨Gf,hBaseEq,hC,hIndices,hTerm,D,Pf,hSource,hD⟩

end GeneralMultibrot.ActualALMeasuredSelection
