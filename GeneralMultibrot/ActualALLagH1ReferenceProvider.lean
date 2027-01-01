/- Retain the exact one actual H1 reference for any selected
oriented member of the SAME measured invariant family. The whole
chosen model cut system is shared. Both genuine source/physical/
model ordinary lifts and physical completions are preserved.
This packages the actual joint H1 theorem without assuming any
new geometric witness. Source-only until revalidated. -/
module
public import GeneralMultibrot.ActualALJointSourceModelH1
public import GeneralMultibrot.ActualALCanonicalPairOrientation
public import GeneralMultibrot.ActualALLagSelectedEndpointPhases

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhysicalFilledEndFamily GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "Psrc"=>(fun k=>M.marked.B.S.P (some k))
local notation "hsrc"=>(fun k=>M.marked.B.S.h (some k))
local notation "Pphys"=>(fun k=>Z.D₀.phys.P (some k))
local notation "hphys"=>(fun k=>Z.D₀.phys.h (some k))
local notation "Pmod"=>(fun k=>Z.D₀.model.P (some k))
local notation "hmod"=>(fun k=>Z.D₀.model.h (some k))
local notation "B₀"=>A.time.A 0
local notation "K₀"=>relativeCoarsePhysical A M
local notation "J₀"=>A.support.J

abbrev LagChosenModelCutCells :=
  ∀k:Fin p,CutCell hd A.support.a (M.Z i).X
    (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))
    (actualFlower (M.S (i+1)).P.L k) (lagModelHeight A)

structure LagH1SourceReference (C:LagChosenModelCutCells A M)
    (Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b) where
  D:SideDatum Psrc hsrc b
  src:pushInnerDatum D=Dsrc
  Dphy:SideDatum Pphys hphys b
  Dmod:SideDatum Pmod hmod b
  phyE:Dphy.arc.e=D.arc.e
  phyF:Dphy.arc.f=D.arc.f
  modE:Dmod.arc.e=D.arc.e
  modF:Dmod.arc.f=D.arc.f
  ζm:ProperIdealPath (hmod Dmod.arc.e) 0 (hmod Dmod.arc.e) univ Dmod.arc.J
  ζp:ProperIdealPath (hphys Dphy.arc.e) 0 (hphys Dphy.arc.e) univ Dphy.arc.J
  ζs:ProperIdealPath (M.marked.B.S.h Dsrc.arc.e) 0 (M.marked.B.S.h Dsrc.arc.e) univ Dsrc.arc.J
  ξm:C(I,ℂ)
  ξp:C(I,ℂ)
  ξs:C(I,ℂ)
  modelMem:∀r,ξm r∈lagModelDisk A 0
  geom:∀r,ξp r=(A.support.J).symm (ξm r)∧ξp r∈lagPhysicalDisk A 0∧
    ξs r=Z.D₀.emb (ξp r)∧ξs r∈(A.time.A 0).D∧(A.time.A 0).Q (ξs r)=ξp r
  model0:ξm 0∈actualFlower (M.S (i+1)).P.L D.arc.e
  model1:ξm 1∈actualFlower (M.S (i+1)).P.L D.arc.f
  phys0:ξp 0∈K₀ D.arc.e
  phys1:ξp 1∈K₀ D.arc.f
  source0:ξs 0∈(A.time.A 0).H '' K₀ D.arc.e
  source1:ξs 1∈(A.time.A 0).H '' K₀ D.arc.f
  modelTrace:∀r∈Ioo (0:I) 1,Pmod Dmod.arc.e (ζm.path r)=ξm r
  trace:∀r∈Ioo (0:I) 1,Pphys Dphy.arc.e (ζp.path r)=ξp r∧M.marked.B.S.P Dsrc.arc.e (ζs.path r)=ξs r
  x:↥(M.Z i).X
  star:∀r∈Ioo (0:I) 1,ξm r∈actualStarDisk (M.Z i).cell C x
  host0:∃k:Fin (C D.arc.e).m,((C D.arc.e).b k:ℂ)=x.1
  host1:∃k:Fin (C D.arc.f).m,((C D.arc.f).b k:ℂ)=x.1
  unique:∀y:↥(M.Z i).X,(∀r∈Ioo (0:I) 1,ξm r∈actualStarDisk (M.Z i).cell C y)→
    (∃k:Fin (C D.arc.e).m,((C D.arc.e).b k:ℂ)=y.1)→
    (∃k:Fin (C D.arc.f).m,((C D.arc.f).b k:ℂ)=y.1)→y=x

theorem actual_AL_lag_H1_source_reference_provider
    (W:LagH1ModelRegistry A M R U C₀ C₁ L₀ L₁ Z)
    (hp:3≤p){F:Finset (IntrinsicClass M.marked.B.S.P M.marked.B.S.h b)}
    (Y:LagH1InvariantFamily A M R U C₀ C₁ L₀ L₁ Z hp F)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(hb:∀l,T.q l≤b)
    (hEss:∀x∈F,InnerEssentialClass (optionMarkNum C₀.num) (optionMarkList C₀.r) x):
    ∃C:LagChosenModelCutCells A M,
      ∀Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b,
        Sum.inl (Quotient.mk _ Dsrc)∈F→Nonempty (LagH1SourceReference A M R U C₀ C₁ L₀ L₁ Z C Dsrc):=by
  obtain ⟨C,hC⟩:=actual_AL_joint_source_model_H1 A M R U C₀ C₁ L₀ L₁ Z W hp Y hE hc hb hEss
  refine ⟨C,?_⟩
  intro Dsrc hD
  obtain ⟨D,hSrc,Dphy,Dmod,hPE,hPF,hME,hMF,ζm,ξm,hMem,hM0,hM1,hMTrace,hStar,
    ζp,ζs,ξp,ξs,hGeom,hP0,hP1,hS0,hS1,hTrace⟩:=hC Dsrc hD
  obtain ⟨x,⟨hStar,hHost0,hHost1⟩,hUnique⟩:=hStar
  exact ⟨⟨D,hSrc,Dphy,Dmod,hPE,hPF,hME,hMF,ζm,ζp,ζs,ξm,ξp,ξs,hMem,hGeom,
    hM0,hM1,hP0,hP1,hS0,hS1,hMTrace,hTrace,x,hStar,hHost0,hHost1,
    fun y hy h₀ h₁=>hUnique y ⟨hy,h₀,h₁⟩⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
