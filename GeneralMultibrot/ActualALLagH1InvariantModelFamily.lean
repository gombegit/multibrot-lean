/- Complete actual measured invariant source set → original
small physical invariant set → SAME normalized model invariant
set, and the simultaneously chosen true analytic wide
representatives through the same compression/dictionary.
The finite label families are bijective, and each modeled
representative is the literal J-image of the projected
compressed actual analytic path. No QC width estimate.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLagH1InvariantContexts
public import GeneralMultibrot.ActualALCompleteModelRepRegistry
public import GeneralMultibrot.ActualALCompressedPhysicalInvariant
public import GeneralMultibrot.ActualALInvariantModelDictionary

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalInvariantTransport GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualALCompressedPhysicalInvariant GeneralMultibrot.ActualALInvariantModelDictionary
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALInnerSysRestriction
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLFilledPrunedTreeCover
noncomputable section
open GeneralMultibrot.ActualALReflectEmbeddedIntrinsic (analyticTopologicalEndTransport)
open GeneralMultibrot.LittleReturnGeometry (return_continuous)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 6400000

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

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "B₀"=>A.time.A 0
local notation "B₁"=>A.time.A 1
local notation "K₀"=>relativeCoarsePhysical A M
local notation "K₁"=>U.P.D
local notation "C"=>relativeCoarseUnion A M
local notation "Obst"=>relativeTimeObstacle A M 1
local notation "Cusp"=>relativeTimeCusp A M R 1
local notation "J"=>A.support.J
local notation "Psrc"=>(fun j=>M.marked.B.S.P (some j))
local notation "hsrc"=>(fun j=>M.marked.B.S.h (some j))
local notation "Pphys"=>(fun j=>Z.D₀.phys.P (some j))
local notation "hphys"=>(fun j=>Z.D₀.phys.h (some j))
local notation "Pmod"=>(fun j=>Z.D₀.model.P (some j))
local notation "hmod"=>(fun j=>Z.D₀.model.h (some j))
local notation "Qsrc"=>(fun j=>U.S.P (some j))
local notation "ksrc"=>(fun j=>U.S.h (some j))
local notation "Qphys"=>(fun j=>Z.D₁.phys.P (some j))
local notation "kphys"=>(fun j=>Z.D₁.phys.h (some j))
local notation "Qmod"=>(fun j=>Z.D₁.model.P (some j))
local notation "kmod"=>(fun j=>Z.D₁.model.h (some j))
local notation "f"=>((criticalIter d c)^[towerPeriod base T.q (j+1)*1])
local notation "g"=>criticalIter d A.support.a
local notation "l0"=>paddedLo (b:=b) C₀.num C₀.r
local notation "u0"=>paddedHi (b:=b) C₀.num C₀.r
local notation "l1"=>paddedLo (b:=d*b) C₁.num C₁.r
local notation "u1"=>paddedHi (b:=d*b) C₁.num C₁.r
local notation "lp0"=>paddedLo (b:=b) C₀.num Z.r₀p
local notation "up0"=>paddedHi (b:=b) C₀.num Z.r₀p
local notation "lm0"=>paddedLo (b:=b) C₀.num Z.r₀m
local notation "um0"=>paddedHi (b:=b) C₀.num Z.r₀m
local notation "lp1"=>paddedLo (b:=d*b) C₁.num Z.r₁p
local notation "up1"=>paddedHi (b:=d*b) C₁.num Z.r₁p
local notation "lm1"=>paddedLo (b:=d*b) C₁.num Z.r₁m
local notation "um1"=>paddedHi (b:=d*b) C₁.num Z.r₁m
local notation "Hsrc"=>lagH1SourceCoarseSys A M hp
local notation "Hphys"=>lagH1PhysCoarseSys A M R U C₀ C₁ L₀ L₁ Z hp
local notation "Hmod"=>lagH1ModelCoarseSys A M R U C₀ C₁ L₀ L₁ Z hp

def lagH1SourceImage :IntrinsicClass Pphys hphys b→IntrinsicClass Psrc hsrc b:=
  actualIntrinsicImage Hphys Hsrc (fun i=>analyticTopologicalEndTransport (Z.D₀.P i))
    (fun i z hz w hw _ he=>Z.D₀.Pi i hz hw he)

def lagH1ModelImage :IntrinsicClass Pphys hphys b→IntrinsicClass Pmod hmod b:=
  actualIntrinsicImage Hphys Hmod Z.D₀.Q (fun i z hz w hw _ he=>Z.D₀.Qi i hz hw he)

structure LagH1InvariantFamily (F:Finset (IntrinsicClass M.marked.B.S.P M.marked.B.S.h b)) where
  src:Finset (IntrinsicClass Psrc hsrc b)
  phys:Finset (IntrinsicClass Pphys hphys b)
  model:Finset (IntrinsicClass Pmod hmod b)
  srcAll:∀x,pushInnerClass x∈F↔x∈src
  physAll:(phys:Set _)=lagH1SourceImage A M R U C₀ C₁ L₀ L₁ Z hp ⁻¹'(src:Set _)
  modelAll:(model:Set _)=lagH1ModelImage A M R U C₀ C₁ L₀ L₁ Z hp '' (phys:Set _)
  pre:↥src→IntrinsicClass Pphys hphys b
  exactSrc:∀x,lagH1SourceImage A M R U C₀ C₁ L₀ L₁ Z hp (pre x)=x.val
  reindex:↥src≃↥model
  exactModel:∀x,(reindex x).val=lagH1ModelImage A M R U C₀ C₁ L₀ L₁ Z hp (pre x)
  essential:∀x∈model,EssentialMarkedPair C₀.num Z.r₀m x
  real:∀x∈model,PhysicalALRealizes (P:=Pmod) (h:=hmod) (Q:=Qmod) (k:=kmod) lm0 um0 lm1 um1
    (U:=lagModelDisk A 1) (F:=g) (show ContinuousOn g _ from by unfold criticalIter;fun_prop)
    (J '' C) (J '' Obst) (J '' Cusp) x (model:Set _)
  δ:↥model→C(I,ℂ)
  rep:∀x,actualIntrinsicPathRep lm0 um0 x.val (δ x)
  inj:∀x,InjOn (δ x) (Ioo (0:I) 1)
  ends0:∀x,δ x 0∈⋃j,J '' K₀ j
  ends1:∀x,δ x 1∈⋃j,J '' K₀ j
  disj:∀x y,Disjoint (δ x '' Ioo (0:I) 1) (δ y '' Ioo (0:I) 1)∨δ x '' Ioo (0:I) 1=δ y '' Ioo (0:I) 1

include W in
theorem actual_AL_lag_H1_invariant_model_family (hc:c∈RepellingInfinite d)
    (F:Finset (IntrinsicClass M.marked.B.S.P M.marked.B.S.h b))
    (hWide:∀x∈F,x∈ActualGlobalIntrinsicWide
      (paddedLo (optionMarkNum C₀.num) (optionMarkList C₀.r)) (paddedHi (optionMarkNum C₀.num) (optionMarkList C₀.r)))
    (hEss:∀x∈F,InnerEssentialClass (optionMarkNum C₀.num) (optionMarkList C₀.r) x)
    (hReal:∀x∈F,ActualALRealizes (P:=M.marked.B.S.P) (h:=M.marked.B.S.h) (Q:=U.S.P) (k:=U.S.h)
      (paddedLo (b:=b) (optionMarkNum C₀.num) (optionMarkList C₀.r))
      (paddedHi (b:=b) (optionMarkNum C₀.num) (optionMarkList C₀.r))
      (paddedLo (b:=d*b) (optionMarkNum C₁.num) (optionMarkList C₁.r))
      (paddedHi (b:=d*b) (optionMarkNum C₁.num) (optionMarkList C₁.r))
      B₁ B₀ (A.time.incAt 0 1 (by omega)) U.R ((A.time.A 1).H '' C) ((A.time.A 1).H '' Obst) ((A.time.A 1).H '' Cusp) x F):
    Nonempty (LagH1InvariantFamily A M R U C₀ C₁ L₀ L₁ Z hp F):=by
  classical
  have hm:=actual_AL_lag_H1_fine_many A M R U C₀ C₁ L₀ L₁ Z W hp
  let Ksrc:=lagH1SourceFineSys A M U hm
  let Kphys:=lagH1PhysFineSys A M R U C₀ C₁ L₀ L₁ Z hm
  let Kmod:=lagH1ModelFineSys A M R U C₀ C₁ L₀ L₁ Z hm
  obtain ⟨X,hX,hDict⟩:=actual_inner_finset_dictionary F (fun x hx=>(hEss x hx).1)
  have hXW:∀x∈X,x∈ActualGlobalIntrinsicWide (P:=Psrc) (h:=hsrc) l0 u0:=fun x hx=>
    actual_AL_inner_wide_reflection _ _ x (hWide _ ((hX x).mpr hx))
  have hXE:∀x∈X,EssentialMarkedPair C₀.num C₀.r x:=fun x hx=>
    (actual_inner_essential_iff (optionMarkNum C₀.num) (optionMarkList C₀.r) x).mpr (hEss _ ((hX x).mpr hx)).2
  have hXR:∀x∈X,ActualALRealizes (P:=Psrc) (h:=hsrc) (Q:=Qsrc) (k:=ksrc) l0 u0 l1 u1
      B₁ B₀ (A.time.incAt 0 1 (by omega)) U.R ((A.time.A 1).H '' C) ((A.time.A 1).H '' Obst) ((A.time.A 1).H '' Cusp) x X:=by
    intro x hx
    exact actual_AL_inner_sewn_realization B₀ B₁ (A.time.incAt 0 1 (by omega)) U.R U.S.S
      _ _ _ _ _ _ _ F X hDict (hReal _ ((hX x).mpr hx))
  have hC₀:C⊆G.K 0:=relativeCoarseUnion_sub A M
  have hC₁:C⊆G.K 1:=hC₀.trans (G.nested_caps (by omega))
  have hZ:Obst⊆G.K 1:=inter_subset_left
  have hM:Cusp⊆G.K 1:=inter_subset_left
  have hCc:IsCompact C:=relativeCoarseUnion_compact A M
  have hZc:IsCompact Obst:=relativeTimeObstacle_compact A M 1
  have hSz:(A.time.A 1).D∩U.R.G⁻¹'((A.time.A 0).H '' C)=(A.time.A 1).H '' Obst:=
    actual_filled_cap_pruned_preimage_eq B₁ B₀ U.R hC₀
  have hVo:IsOpen (lagPhysicalDisk A 0):=(actual_lag_physical_disk_geometry A 0).1
  have hUo:IsOpen (lagPhysicalDisk A 1):=(actual_lag_physical_disk_geometry A 1).1
  have hSub:=lag_physical_disk_nested A 1
  have hF:ContinuousOn f (lagPhysicalDisk A 1):=(return_continuous d c _).continuousOn
  have hFmod:ContinuousOn g (lagModelDisk A 1):=by unfold criticalIter;fun_prop
  have hMap:= (actual_lag_disk_return A 0 1).1
  have hJ₀:InjOn Z.D₀.emb (lagPhysicalDisk A 0):=by rw [←Z.D₀.source];exact Z.D₀.emb.injOn
  have hJ₁:InjOn Z.D₁.emb (lagPhysicalDisk A 1):=by rw [←Z.D₁.source];exact Z.D₁.emb.injOn
  obtain ⟨Y,hY,hYR,hYsurj⟩:=actual_reflect_compressed_invariant_family B₀ B₁
    (A.time.incAt 0 1 (by omega)) U.R hC₀ hC₁ hZ hM hCc hZc hSz L₁.comp hVo hUo hSub hF hMap
    (actual_AL_lag_H1_compressed_projection A M R U C₀ C₁ L₀ L₁ Z)
    Hphys Hsrc Kphys Ksrc Z.D₀.P Z.D₁.P (hJ₀.mono sdiff_subset) (hJ₁.mono sdiff_subset)
    Z.D₀.Pi Z.D₁.Pi lp0 up0 l0 u0 lp1 up1 l1 u1
    (fun i=>(Z.pad0 b i).1) (fun i=>(Z.pad0 b i).2.1)
    (fun i=>(Z.pad1 (d*b) i).1) (fun i=>(Z.pad1 (d*b) i).2.1) X hXR
  have hConj:∀z∈lagPhysicalDisk A 1,J (f z)=g (J z):=by
    intro z hz
    simpa only [iterate_one] using (actual_lag_disk_return A 0 1).2 z hz
  obtain ⟨Zset,hZset,_,hZR⟩:=actual_normalized_invariant_family_image
    Hphys Hmod Kphys Kmod Z.D₀.Q Z.D₁.Q (fun i z hz w hw _ he=>Z.D₀.Qi i hz hw he)
    lp0 up0 lm0 um0 lp1 up1 lm1 um1
    (fun i=>(Z.pad0 b i).2.2.1) (fun i=>(Z.pad0 b i).2.2.2)
    (fun i=>(Z.pad1 (d*b) i).2.2.1) (fun i=>(Z.pad1 (d*b) i).2.2.2)
    hF hFmod (show MapsTo J (lagPhysicalDisk A 1) (lagModelDisk A 1) from fun _ hz=>hz)
    hConj rfl rfl rfl Y hYR
  let iso₁:=lagH1SourceImage A M R U C₀ C₁ L₀ L₁ Z hp
  let iso₂:=lagH1ModelImage A M R U C₀ C₁ L₀ L₁ Z hp
  have hI₁:Injective iso₁:=actual_intrinsic_image_injective Hphys Hsrc
    (fun i=>analyticTopologicalEndTransport (Z.D₀.P i)) (fun i z hz w hw _ he=>Z.D₀.Pi i hz hw he)
  have hI₂:Injective iso₂:=actual_intrinsic_image_injective Hphys Hmod Z.D₀.Q (fun i z hz w hw _ he=>Z.D₀.Qi i hz hw he)
  have hYEss:∀x∈Y,EssentialMarkedPair C₀.num Z.r₀p x:=by
    intro x hx
    have hSrc:iso₁ x∈X:=hY.le hx
    exact (actual_AL_essential_topological_image_iff Hphys Hsrc (fun i=>analyticTopologicalEndTransport (Z.D₀.P i))
      (fun i z hz w hw _ he=>Z.D₀.Pi i hz hw he) C₀.num C₀.num Z.r₀p C₀.r
      (fun i=>(Z.pad0 b i).1) (fun i=>(Z.pad0 b i).2.1) x).mpr (hXE _ hSrc)
  have hZEss:∀x∈Zset,EssentialMarkedPair C₀.num Z.r₀m x:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=show x∈iso₂ '' (Y:Set _) from hZset ▸ hx
    exact (actual_AL_essential_topological_image_iff Hphys Hmod Z.D₀.Q
      (fun i z hz w hw _ he=>Z.D₀.Qi i hz hw he) C₀.num C₀.num Z.r₀p Z.r₀m
      (fun i=>(Z.pad0 b i).2.2.1) (fun i=>(Z.pad0 b i).2.2.2) y).mp (hYEss y hy)
  have hYB:IsBounded ((A.time.A 0).D\(A.time.A 0).H '' C):=(A.time.A 0).Dbounded.subset diff_subset
  obtain ⟨δ,hδRep,hδI,hδDis,hδ0,hδ1,hδY,hδNo⟩:=actual_simultaneous_intrinsic_wide_representatives Hsrc
    C₀.num C₀.r C₀.lt C₀.per (⟨0,by omega⟩:Fin p) hYB
    (fun j=>(M.marked.coarse.compact j).image (A.time.A 0).H.continuous) X hXW hXE
    (Bad:=∅) finite_empty
  have hEqEnd:(⋃j,(A.time.A 0).H '' K₀ j)=(A.time.A 0).H '' C:=image_iUnion.symm
  have hEnds:∀x:↥X,δ x 0∈(A.time.A 0).H '' C∧δ x 1∈(A.time.A 0).H '' C:=fun x=>⟨hEqEnd ▸ hδ0 x,hEqEnd ▸ hδ1 x⟩
  have hδmem(x:↥X)(t:I):δ x t∈(A.time.A 0).D:=by
    by_cases h:t=0
    · rw [h];exact (A.time.A 0).CD ((A.time.A 0).HC ▸ image_mono hC₀ (hEnds x).1)
    by_cases h':t=1
    · rw [h'];exact (A.time.A 0).CD ((A.time.A 0).HC ▸ image_mono hC₀ (hEnds x).2)
    exact (hδY x t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h),lt_of_le_of_ne t.2.2 h'⟩).1
  obtain ⟨pre,δ',ψ,χ,hPre,hPath,hEnd',hRep',hPhysRep,hModRep,hMod0,hMod1,hModY,hModI,hModDis⟩:=
    actual_AL_same_model_all_traces B₀ L₀.comp L₀.cap L₀.bij M.marked.coarseSub hCc
      Hphys Hsrc Hmod Z.D₀.emb hJ₀ Z.D₀.inv Z.D₀.P Z.D₀.Q Z.D₀.Pi Z.D₀.Qi
      lp0 up0 l0 u0 lm0 um0
      (fun i=>(Z.pad0 b i).1) (fun i=>(Z.pad0 b i).2.1)
      (fun i=>(Z.pad0 b i).2.2.1) (fun i=>(Z.pad0 b i).2.2.2)
      hVo (show MapsTo J (lagPhysicalDisk A 0) (lagModelDisk A 0) from fun _ hz=>hz)
      X δ hδmem hEnds (fun i t ht=>(hδY i t ht).2) hδRep hδI hδDis
  obtain ⟨e,γ,he,hγ⟩:=actual_AL_complete_model_representative_registry iso₁ iso₂ hI₁ hI₂ X Y Zset
    hY hZset pre hPre χ
  have hRep(j:↥Zset):actualIntrinsicPathRep lm0 um0 j.val (γ j):=by
    have hEq: j.val=iso₂ (pre (e.symm j)):=(congrArg Subtype.val (e.apply_symm_apply j)).symm.trans (he (e.symm j)).1
    rw [hγ,hEq]
    exact hModRep (e.symm j)
  exact ⟨⟨X,Y,Zset,hX,hY,hZset,pre,hPre,e,fun x=>(he x).1,hZEss,hZR,γ,hRep,
    fun x=>by rw[hγ];exact hModI _,fun x=>by rw[hγ];exact hMod0 _,fun x=>by rw[hγ];exact hMod1 _,
    fun x y=>by rw[hγ,hγ];exact hModDis _ _⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
