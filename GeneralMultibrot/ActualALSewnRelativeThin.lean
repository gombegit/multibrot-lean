/- Recovered literal relative thin source adapter, not reverified. -/
module
public import GeneralMultibrot.ActualALSewnRelativePaletteGeometry
public import GeneralMultibrot.ActualALSewnThinSourceTests
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALThinIslandSeparation
open GeneralMultibrot.ActualALSewnSimultaneousMarks
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnThinSetup
open GeneralMultibrot.ActualALSewnThinSourceTests GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnThinCoreMatching GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualALSewnRelativeThin
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
variable (B:PaletteGeometry A M s U)(w:target U.R)
variable (ρ:Fin (towerPeriod 1 T'.relative (level+1))→ℝ)(δ:ℝ)

structure RelativeThin where
  O:Fin U.P.m→Set ℂ
  oo:∀j,IsOpen (O j)
  core:∀j,(sourcePalette A M s U) j⊆O j
  thin:ThinSetup (h:=fun i=>(M.marked.B.S).h (some (phase i))) (ρ:=fun i=>ρ (phase i))
    (P:=fun i=>(M.marked.B.S).P (some (phase i))) B.D B.C (fun i j=>O (B.el ⟨i,j⟩)) w
  F:Fin U.P.m≃Disk B.D w thin.M
  exactF:∀j,F (B.el j)=thin.matchDisk j
  coreInside:∀j,(sourcePalette A M s U) j⊆openDisk B.D w thin.M (F j)
  fullBuffer:∀j,closedDisk B.D w thin.M (F j)⊆O j
  allSeed:∀j,∀z∈O j∩physicalDomain (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D (sourcePalette A M s U),
    ∃u∈S (U.S.h (some j)),U.S.P (some j) u=z∧(U.L j).T u∈S δ
  seed:∀j,∀z∈closedDisk B.D w thin.M (F j)∩physicalDomain (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D (sourcePalette A M s U),
    ∃u∈S (U.S.h (some j)),U.S.P (some j) u=z∧(U.L j).T u∈S δ
  phaseLabel:∀j,ov B.D w thin.M (F j)=ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) (U.P.index j)
  primary:∀i,F (B.el ⟨i,(B.C i).primary⟩)=dk B.D w thin.M i (thin.M.primary i)

theorem actual_relative_thin (hρ:∀i,0<ρ i)(hδ:0<δ):
    Nonempty (RelativeThin A M s U B w ρ δ):=by
  let n:=towerPeriod base T.q (j+1)
  have hCV:Disjoint (G.Y V 0) (criticalValueSet d c (n*(s*(towerPeriod 1 T'.relative (level+1))))):=M.marked.cv 0 _
  have hDis:Pairwise (Disjoint on fun i:ZMod (towerPeriod 1 T'.relative (level+1))=>(targetPalette A M) (phase i)):=fun i j hne=>
    B.targetHoles.disj _ _ ((ZMod.finEquiv (towerPeriod 1 T'.relative (level+1))).symm.injective.ne hne)
  have hX:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),physicalDomain (A.time.A 0).D (targetPalette A M)⊆((targetPalette A M) (phase i))ᶜ:=fun i z hz hq=>
    hz.2 (mem_iUnion.2 ⟨phase i,hq⟩)
  obtain ⟨O,hOo,hCore,hAllSeeds,thin,F,hF,hK,hBuf,hSeeds⟩:=
    actual_thin_source_tests B.D B.C w B.el B.pair U.S.S U.S.exhaust
      (fun j=>(U.L j).T) (fun j=>(M.marked.B.S).h (some (U.P.index j))) (fun j=>(U.L j).Tm) (fun j=>(U.L j).low)
      hd hCV (fun i=>B.targetHoles.sub (phase i)) (fun i=>B.targetHoles.compact (phase i))
      (fun i=>B.targetConn (phase i)) (fun i=>B.targetNontrivial (phase i)) hDis
      (fun i=>B.punctureCount (phase i)) B.conn B.onto hX
      (fun i=>(M.marked.B.S).ext (phase i)) (fun i=>(M.marked.B.S).Uend (phase i)) (fun i=>hρ (phase i)) hδ
  have hLabel:∀j,ov B.D w thin.M (F j)=ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) (U.P.index j):=by
    intro j
    let u:=B.el.symm j
    have he:B.el u=j:=B.el.apply_symm_apply _
    rw[←he,hF,thin.diskLabel,B.label]
    exact ((ZMod.finEquiv (towerPeriod 1 T'.relative (level+1))).apply_symm_apply u.1).symm
  exact ⟨⟨O,hOo,hCore,thin,F,hF,hK,hBuf,hAllSeeds,hSeeds,hLabel,
    fun i=>(hF ⟨i,(B.C i).primary⟩).trans (thin.primary i)⟩⟩

end GeneralMultibrot.ActualALSewnRelativeThin
