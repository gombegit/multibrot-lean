/- Actual H1 for the SAME selected original analytic sewn side
datum, via its exact inner, original physical and normalized
model dictionaries. The actual unique star and its two
physical host marks are constructed by the genuine complete
normalized Stage; the returned proper source reference is
back on the requested exact oriented Arc/deck. Its continuous
physical projection has the exact two selected compact endpoints.
No global Q-injectivity and no QC width comparison. Recovered
source awaits fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALLagH1SelectedModelProvider
public import GeneralMultibrot.ActualALJointSourceModelH1Reference

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualALReflectEmbeddedIntrinsic (analyticTopologicalEndTransport)
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualPhaseAStarPathClassification (actualStarDisk)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5500000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (W:LagH1ModelRegistry A M R U C₀ C₁ L₀ L₁ Z)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {F:Finset (IntrinsicClass M.marked.B.S.P M.marked.B.S.h b)}
    (Y:LagH1InvariantFamily A M R U C₀ C₁ L₀ L₁ Z hp F)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "Psrc"=>(fun j=>M.marked.B.S.P (some j))
local notation "hsrc"=>(fun j=>M.marked.B.S.h (some j))
local notation "Pphys"=>(fun j=>Z.D₀.phys.P (some j))
local notation "hphys"=>(fun j=>Z.D₀.phys.h (some j))
local notation "Pmod"=>(fun j=>Z.D₀.model.P (some j))
local notation "hmod"=>(fun j=>Z.D₀.model.h (some j))
local notation "B₀"=>A.time.A 0
local notation "K₀"=>relativeCoarsePhysical A M
local notation "J"=>A.support.J
local notation "Hsrc"=>lagH1SourceCoarseSys A M hp
local notation "Hphys"=>lagH1PhysCoarseSys A M R U C₀ C₁ L₀ L₁ Z hp
local notation "Hmod"=>lagH1ModelCoarseSys A M R U C₀ C₁ L₀ L₁ Z hp

theorem actual_AL_lag_H1_reverse_model:
    ∃R':∀j,TopologicalEndTransport (Pmod j) (Pphys j) (A.support.J).symm (hmod j) (hphys j),
      (∀j z,z∈S (hphys j)→(R' j).T ((Z.D₀.Q j).T z)=z)∧
      (∀j z,z∈S (hmod j)→(Z.D₀.Q j).T ((R' j).T z)=z)∧
      (∀j x,(R' j).b ((Z.D₀.Q j).b x)=x)∧∀j x,(Z.D₀.Q j).b ((R' j).b x)=x:=by
  have hDisk:=actual_lag_physical_disk_geometry A 0
  have hSub:∀j,K₀ j⊆lagPhysicalDisk A 0:=fun j=>(M.marked.coarseSub j).trans hDisk.2.2.2.1
  have hKo:PhysicalHoles (lagPhysicalDisk A 0) K₀:=
    ⟨M.pPos,hDisk.1,M.marked.coarse.compact,hSub,fun i j h=>M.marked.coarse.disjoint h⟩
  have hDom:J '' lagPhysicalDisk A 0=lagModelDisk A 0:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩;exact hw
    · intro hz;exact ⟨(A.support.J).symm z,by change J ((A.support.J).symm z)∈lagModelDisk A 0;rw [(A.support.J).apply_symm_apply];exact hz,(A.support.J).apply_symm_apply _⟩
  have hK'o:PhysicalHoles (lagModelDisk A 0) (fun j=>J '' K₀ j):=by
    refine ⟨M.pPos,?_,fun j=>(M.marked.coarse.compact j).image (A.support.J).continuous,?_,?_⟩
    · rw [←hDom];exact (A.support.J).isOpenMap _ hDisk.1
    · intro i;rw [←hDom];exact image_mono (hSub i)
    · intro i j he
      rw [disjoint_left]
      rintro z ⟨x,hx,rfl⟩ ⟨w,hw,h⟩
      exact disjoint_left.1 (M.marked.coarse.disjoint he) hx ((A.support.J).injective h ▸ hw)
  exact actual_AL_lag_reverse_model_ends A L₀ K₀ (relativeCoarseMark A M R)
    (relativeModelCoarseMarks A M) M.marked.B.S Z.D₀ M.marked.coarse.compact hKo hK'o

include W Y in
theorem actual_AL_joint_source_model_H1
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(hb:∀l,T.q l≤b)
    (hEss:∀x∈F,InnerEssentialClass (optionMarkNum C₀.num) (optionMarkList C₀.r) x):
    ∃C:∀j:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample j))
      (actualFlower (M.S (i+1)).P.L j) (lagModelHeight A),
    ∀Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b,Sum.inl (Quotient.mk _ Dsrc)∈F→
      ∃D:SideDatum Psrc hsrc b,pushInnerDatum D=Dsrc∧
      ∃Dphy:SideDatum Pphys hphys b,∃Dmod:SideDatum Pmod hmod b,
      Dphy.arc.e=D.arc.e∧Dphy.arc.f=D.arc.f∧Dmod.arc.e=D.arc.e∧Dmod.arc.f=D.arc.f∧
      ∃ζm:ProperIdealPath (hmod Dmod.arc.e) 0 (hmod Dmod.arc.e) univ Dmod.arc.J,
      ∃ξm:C(I,ℂ),
        (∀t,ξm t∈lagModelDisk A 0)∧
        ξm 0∈actualFlower (M.S (i+1)).P.L D.arc.e∧ξm 1∈actualFlower (M.S (i+1)).P.L D.arc.f∧
        (∀t∈Ioo (0:I) 1,Pmod Dmod.arc.e (ζm.path t)=ξm t)∧
        (∃!x:↥(M.Z i).X,(∀t∈Ioo (0:I) 1,ξm t∈actualStarDisk (M.Z i).cell C x)∧
          (∃k:Fin (C D.arc.e).m,((C D.arc.e).b k:ℂ)=x.1)∧
          (∃k:Fin (C D.arc.f).m,((C D.arc.f).b k:ℂ)=x.1))∧
        ∃ζp:ProperIdealPath (hphys Dphy.arc.e) 0 (hphys Dphy.arc.e) univ Dphy.arc.J,
        ∃ζs:ProperIdealPath (M.marked.B.S.h Dsrc.arc.e) 0 (M.marked.B.S.h Dsrc.arc.e) univ Dsrc.arc.J,
        ∃ξp ξs:C(I,ℂ),
          (∀t,ξp t=(A.support.J).symm (ξm t)∧ξp t∈lagPhysicalDisk A 0∧
            ξs t=Z.D₀.emb (ξp t)∧ξs t∈(A.time.A 0).D∧(A.time.A 0).Q (ξs t)=ξp t)∧
          ξp 0∈K₀ D.arc.e∧ξp 1∈K₀ D.arc.f∧ξs 0∈(A.time.A 0).H '' K₀ D.arc.e∧ξs 1∈(A.time.A 0).H '' K₀ D.arc.f∧
          ∀t∈Ioo (0:I) 1,Pphys Dphy.arc.e (ζp.path t)=ξp t∧M.marked.B.S.P Dsrc.arc.e (ζs.path t)=ξs t:=by
  obtain ⟨C,hH1⟩:=actual_AL_lag_H1_selected_model_provider A M R U C₀ C₁ L₀ L₁ Z W hp Y hE hc hb
  obtain ⟨Rev,hRE,hER,hRev,hForw⟩:=actual_AL_lag_H1_reverse_model A M R U C₀ C₁ L₀ L₁ Z
  refine ⟨C,?_⟩
  intro Dsrc hDsrc
  have hEssD:InnerMarkedClass (Sum.inl (Quotient.mk _ Dsrc)):=(hEss _ hDsrc).1
  obtain ⟨D',hD',he,hf⟩:=hEssD
  have hEq:=Quotient.exact hD'
  obtain ⟨D,hD⟩:=actual_inner_datum_of_endpoints Dsrc (hEq.1 ▸ he) (hEq.2.1 ▸ hf)
  subst Dsrc
  let xsrc:IntrinsicClass Psrc hsrc b:=Sum.inl (Quotient.mk _ D)
  have hxsrc:xsrc∈Y.src:=(Y.srcAll xsrc).1 hDsrc
  let k:↥Y.src:=⟨xsrc,hxsrc⟩
  let x:=Y.pre k
  have hMapSrc:lagH1SourceImage A M R U C₀ C₁ L₀ L₁ Z hp x=Sum.inl (Quotient.mk _ D):=Y.exactSrc k
  have hMapModel:lagH1ModelImage A M R U C₀ C₁ L₀ L₁ Z hp x∈Y.model:=by rw [←Y.exactModel k];exact (Y.reindex k).property
  let Good (e f:Fin p)(ξ:C(I,ℂ)):Prop:=
    ξ 0∈actualFlower (M.S (i+1)).P.L e∧ξ 1∈actualFlower (M.S (i+1)).P.L f∧
      ∃!x:↥(M.Z i).X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk (M.Z i).cell C x)∧
        (∃k:Fin (C e).m,((C e).b k:ℂ)=x.1)∧(∃k:Fin (C f).m,((C f).b k:ℂ)=x.1)
  have hGood(Dm:SideDatum Pmod hmod b)
      (hEq:lagH1ModelImage A M R U C₀ C₁ L₀ L₁ Z hp x=Sum.inl (Quotient.mk _ Dm)):
      ∃ζ:ProperIdealPath (hmod Dm.arc.e) 0 (hmod Dm.arc.e) univ Dm.arc.J,∃ξ:C(I,ℂ),
        (∀t,ξ t∈lagModelDisk A 0)∧(∀t∈Ioo (0:I) 1,Pmod Dm.arc.e (ζ.path t)=ξ t)∧Good Dm.arc.e Dm.arc.f ξ:=by
    obtain ⟨ζ,ξ,hξD,h0,h1,hPhys,hStar⟩:=hH1 Dm (hEq ▸ hMapModel)
    exact ⟨ζ,ξ,hξD,hPhys,h0,h1,hStar⟩
  have hJV:MapsTo (A.support.J).symm (lagModelDisk A 0) (lagPhysicalDisk A 0):=by
    intro w hw
    change J ((A.support.J).symm w)∈lagModelDisk A 0
    rwa [(A.support.J).apply_symm_apply]
  have hj:ContinuousOn Z.D₀.emb (lagPhysicalDisk A 0):=by rw [←Z.D₀.source];exact Z.D₀.emb.continuousOn
  obtain ⟨Dphy,hx,DsrcEq,hDe,hDf,ζm,ξm,hξD,hξm,hGood,ζp,ζs,ξp,ξs,n,hn,hζp0,hζs0,hPhys,hTrace⟩:=
    actual_AL_joint_source_model_H1_reference Hphys Hmod Hsrc Z.D₀.Q Rev
      (fun j=>analyticTopologicalEndTransport (Z.D₀.P j))
      (fun j z hz w hw _ h=>Z.D₀.Qi j hz hw h) (fun j z hz w hw _ h=>Z.D₀.Pi j hz hw h)
      hRE hER hJV Z.D₀.rel hj D x hMapSrc Good hGood
  let Dmod:=actualSideImage Hphys Hmod Z.D₀.Q (fun j z hz w hw (_:Pphys j z=Pphys j w) h=>Z.D₀.Qi j hz hw h) Dphy
  have hDme:Dmod.arc.e=D.arc.e:=hDe
  have hDmf:Dmod.arc.f=D.arc.f:=hDf
  obtain ⟨h0,h1,hStar⟩:=hGood
  have h0':ξm 0∈actualFlower (M.S (i+1)).P.L D.arc.e:=hDe ▸ h0
  have h1':ξm 1∈actualFlower (M.S (i+1)).P.L D.arc.f:=hDf ▸ h1
  have hStar':∃!x:↥(M.Z i).X,(∀t∈Ioo (0:I) 1,ξm t∈actualStarDisk (M.Z i).cell C x)∧
      (∃k:Fin (C D.arc.e).m,((C D.arc.e).b k:ℂ)=x.1)∧(∃k:Fin (C D.arc.f).m,((C D.arc.f).b k:ℂ)=x.1):=by
    rw [←hDme,←hDmf]
    exact hStar
  have hp0:ξp 0∈K₀ D.arc.e:=by
    rw [←M.packet.Cimg] at h0'
    obtain ⟨w,hw,he⟩:=h0'
    rw [(hPhys 0).1,←he,(A.support.J).symm_apply_apply]
    exact hw
  have hp1:ξp 1∈K₀ D.arc.f:=by
    rw [←M.packet.Cimg] at h1'
    obtain ⟨w,hw,he⟩:=h1'
    rw [(hPhys 1).1,←he,(A.support.J).symm_apply_apply]
    exact hw
  have hs0:ξs 0∈(A.time.A 0).H '' K₀ D.arc.e:=by
    rw [(hPhys 0).2.2.1]
    exact (Z.D₀.compactMarks _ (M.marked.coarseSub _) _ (hPhys 0).2.1).mpr hp0
  have hs1:ξs 1∈(A.time.A 0).H '' K₀ D.arc.f:=by
    rw [(hPhys 1).2.2.1]
    exact (Z.D₀.compactMarks _ (M.marked.coarseSub _) _ (hPhys 1).2.1).mpr hp1
  have hS(t:I):ξs t∈(A.time.A 0).D:=by
    rw [(hPhys t).2.2.1]
    apply L₀.subO A
    rw [←Z.D₀.target]
    exact Z.D₀.emb.map_source (Z.D₀.source.symm ▸ (hPhys t).2.1)
  exact ⟨D,rfl,Dphy,Dmod,hDe,hDf,hDme,hDmf,ζm,ξm,hξD,h0',h1',hξm,hStar',ζp,ζs,ξp,ξs,
    fun t=>⟨(hPhys t).1,(hPhys t).2.1,(hPhys t).2.2.1,hS t,(hPhys t).2.2.2⟩,hp0,hp1,hs0,hs1,hTrace⟩

end GeneralMultibrot.ActualALMeasuredSelection
