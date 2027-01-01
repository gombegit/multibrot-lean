/- The actual chosen relative return's entire original physical palette,
   regrouped by its exact target phase. The source and target end charts
   are not reconstructed, so all existing metric and mark data survive. -/
module
public import GeneralMultibrot.ActualALRelativePunctureCount
public import GeneralMultibrot.ActualALRelativePalettePrimary
public import GeneralMultibrot.ActualALSewnIslandDataFromPalette
public import GeneralMultibrot.ActualALPaletteLabelEquiv
public import GeneralMultibrot.ActualALSewnThinCoreMatching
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
open GeneralMultibrot.ActualALSewnIslandDataFromPalette GeneralMultibrot.ActualALPaletteLabelEquiv
open GeneralMultibrot.ActualALSewnThinCoreMatching GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualALSewnRelativePaletteGeometry
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]

def targetPalette:Fin (towerPeriod 1 T'.relative (level+1))→Set ℂ:=fun k=>(A.time.A 0).H '' actualFlower M.packet.Child.L (M.packet.r k)
def sourcePalette:Fin U.P.m→Set ℂ:=fun k=>(A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).H '' U.P.D k

structure PaletteGeometry where
  D:RegularData U.R
  C:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),IslandData (τ:=s) D ((targetPalette A M) (phase i))
  el:Core D C≃Fin U.P.m
  pair:∀k:Core D C,(C k.1).C k.2=(sourcePalette A M s U) (el k)
  label:∀k:Core D C,U.P.index (el k)=phase k.1
  conn:∀i j,IsPreconnected ((C i).C j)
  onto:∀i j,U.R.G '' (C i).C j=(targetPalette A M) (phase i)
  targetHoles:PhysicalHoles (A.time.A 0).D (targetPalette A M)
  targetConn:∀i,IsPreconnected ((targetPalette A M) i)
  targetNontrivial:∀i,((targetPalette A M) i).Nontrivial
  punctureSub:punctures U.R⊆⋃i,(targetPalette A M) i
  punctureCount:∀i,(punctures U.R∩(targetPalette A M) i).encard≤s
  primaryPhysical:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),
    actualFlower M.packet.Child.L (M.packet.r (phase i))⊆U.P.D (el ⟨i,(C i).primary⟩)

theorem actual_relative_palette_geometry:Nonempty (PaletteGeometry A M s U):=by
  let C₀:Fin (towerPeriod 1 T'.relative (level+1))→Set ℂ:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
  let hCK:=M.marked.coarseSub
  let hCc:=M.marked.coarse.compact
  let hCd:=M.marked.coarse.disjoint
  let n:=towerPeriod base T.q (j+1)
  have hCV:Disjoint (G.Y V 0) (criticalValueSet d c (n*(s*(towerPeriod 1 T'.relative (level+1))))):=M.marked.cv 0 _
  let D:=actual_regular_sewn_data U.R hd hCV
  obtain ⟨hOnto,hPrimary⟩:=actual_AL_relative_palette_onto_primary A M s U.P
  choose prim hIdx hPrim using hPrimary
  have hDegree:=actual_AL_relative_all_fine_fiber_degree A M s U.P
  let C:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),IslandData (τ:=s) D ((targetPalette A M) (phase i)):=islandData
    (R:=U.R) (Reg:=D) (C:=C₀) (D:=U.P.D) (idx:=U.P.index)
    (hCK:=hCK) (hDK:=U.P.sub) (hCd:=hCd)
    (hDc:=U.P.compact) (hDconn:=U.P.conn) (hDd:=U.P.disjoint)
    (hOnto:=hOnto) (hAll:=U.P.physicalUnion) (hDegree:=hDegree)
    (hd:=hd) (prim:=prim) (hIdx:=hIdx)
  let el:Core D C≃Fin U.P.m:=paletteLabelEquiv U.P.index
  obtain ⟨hPunct,hCnt⟩:=actual_AL_relative_sewn_puncture_count A M s U
  have hB:∀i,(targetPalette A M) i⊆(A.time.A 0).D:=fun i=>
    ((image_mono (hCK i)).trans (A.time.A 0).HC.le).trans (A.time.A 0).CD
  have hC:∀i,IsCompact ((targetPalette A M) i):=fun i=>(hCc i).image (A.time.A 0).H.continuous
  have hDis:Pairwise (Disjoint on (targetPalette A M)):=by
    intro i j hne
    refine disjoint_left.2 ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.1 (hCd hne) hx ((A.time.A 0).H.injective he ▸ hy)
  have hTarget:PhysicalHoles (A.time.A 0).D (targetPalette A M):=
    ⟨(by have hp:=M.pPos;omega : 2≤(towerPeriod 1 T'.relative (level+1))),(A.time.A 0).Dopen,hC,hB,fun i j hne=>hDis hne⟩
  refine ⟨⟨D,C,el,?_,?_,?_,?_,hTarget,
    fun i=>(M.marked.coarse.conn i).image _ (A.time.A 0).H.continuous.continuousOn,
    fun i=>(M.marked.coarse.nontrivial i).image (A.time.A 0).H.injective,
    hPunct,hCnt,?_⟩⟩
  · exact fun _=>rfl
  · exact fun j=>j.2.property
  · exact fun i j=>(U.P.conn j.val).image _ (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).H.continuous.continuousOn
  · intro i k
    change U.R.G '' ((A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).H '' U.P.D k.val)=(targetPalette A M) (phase i)
    have hh:=actual_sewn_palette_image U.R C₀ U.P.D U.P.index hCK U.P.sub hOnto k.val
    exact hh.trans (congrArg (targetPalette A M) k.property)
  · exact fun i=>hPrim (phase i)

end GeneralMultibrot.ActualALSewnRelativePaletteGeometry
