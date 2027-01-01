/- All actual inner Sys contexts of the lagged analytic/fixed
physical/normalized model invariant dictionary. Both sewn domains
are exact holes of the same physical palette, and the entire model
compact obstacle and cusp sets match the literal Stage's names.
These are not separately asserted geometric correspondences.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLagH1Compression
public import GeneralMultibrot.ActualALFineInvariantReindex
public import GeneralMultibrot.ActualALInnerSysRestriction

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALInnerSysRestriction GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
noncomputable section
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (W:LagH1ModelRegistry A M R U C₀ C₁ L₀ L₁ Z)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "K₀"=>relativeCoarsePhysical A M
local notation "K₁"=>U.P.D
local notation "B₀"=>A.time.A 0
local notation "B₁"=>A.time.A 1

include W in
theorem actual_AL_lag_H1_fine_many (hp:3≤p):3≤U.P.m:=by
  have hE:=Fintype.card_congr W.e
  simp only [Fintype.card_fin] at hE
  have hD:=Nat.mul_le_mul (show 2≤d by omega) (show 2≤p-1 by omega)
  omega

theorem actual_AL_lag_H1_source_coarse_eq:
    (A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M=
      physicalDomain (A.time.A 0).D (fun j=>(A.time.A 0).H '' K₀ j):=by
  change (A.time.A 0).D\(A.time.A 0).H '' (⋃j,K₀ j)=_
  rw [image_iUnion]
  rfl

theorem actual_AL_lag_H1_source_fine_eq:
    (A.time.A 1).D\(A.time.A 1).H ''relativeTimeObstacle A M 1=
      physicalDomain (A.time.A 1).D (fun j=>(A.time.A 1).H '' K₁ j):=by
  rw [←show (⋃l,U.P.D l)=relativeTimeObstacle A M 1 from U.P.physicalUnion,image_iUnion]
  rfl

def lagH1SourceCoarseSys (hp:3≤p):
    Sys ((A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M) (fun j=>𝓝ˢ ((A.time.A 0).H '' K₀ j))
      (fun j=>M.marked.B.S.P (some j)) (fun j=>M.marked.B.S.h (some j)):=by
  rw [actual_AL_lag_H1_source_coarse_eq A M]
  exact actual_inner_Sys hp M.marked.B.S.S

def lagH1SourceFineSys (hp:3≤U.P.m):
    Sys ((A.time.A 1).D\(A.time.A 1).H ''relativeTimeObstacle A M 1) (fun j=>𝓝ˢ ((A.time.A 1).H '' K₁ j))
      (fun j=>U.S.P (some j)) (fun j=>U.S.h (some j)):=by
  rw [actual_AL_lag_H1_source_fine_eq A M U]
  exact actual_inner_Sys hp U.S.S

def lagH1PhysCoarseSys (hp:3≤p):
    Sys (lagPhysicalDisk A 0\relativeCoarseUnion A M) (fun j=>𝓝ˢ (K₀ j))
      (fun j=>Z.D₀.phys.P (some j)) (fun j=>Z.D₀.phys.h (some j)):=
  actual_inner_Sys hp Z.D₀.phys.S

def lagH1PhysFineSys (hm:3≤U.P.m):
    Sys (lagPhysicalDisk A 1\relativeTimeObstacle A M 1) (fun j=>𝓝ˢ (K₁ j))
      (fun j=>Z.D₁.phys.P (some j)) (fun j=>Z.D₁.phys.h (some j)):=by
  rw [←show (⋃l,U.P.D l)=relativeTimeObstacle A M 1 from U.P.physicalUnion]
  exact actual_inner_Sys hm Z.D₁.phys.S

def lagH1ModelCoarseSys (hp:3≤p):
    Sys (lagModelDisk A 0\⋃j,A.support.J '' K₀ j) (fun j=>𝓝ˢ (A.support.J '' K₀ j))
      (fun j=>Z.D₀.model.P (some j)) (fun j=>Z.D₀.model.h (some j)):=
  actual_inner_Sys hp Z.D₀.model.S

def lagH1ModelFineSys (hm:3≤U.P.m):
    Sys (lagModelDisk A 1\⋃j,A.support.J '' K₁ j) (fun j=>𝓝ˢ (A.support.J '' K₁ j))
      (fun j=>Z.D₁.model.P (some j)) (fun j=>Z.D₁.model.h (some j)):=
  actual_inner_Sys hm Z.D₁.model.S

theorem actual_AL_lag_H1_stage_sets (hc:c∈RepellingInfinite d):
    A.support.J ''relativeCoarseUnion A M=stagePeriodic (M.S (i+1)).P.L∧
    A.support.J ''relativeTimeObstacle A M 1=stageFine W.St∧
    A.support.J ''relativeTimeCusp A M R 1=stageFineCusps W.St:=by
  have hC:A.support.J ''relativeCoarseUnion A M=stagePeriodic (M.S (i+1)).P.L:=by
    change A.support.J '' (⋃j,K₀ j)=⋃j,actualFlower (M.S (i+1)).P.L j
    rw [image_iUnion]
    exact iUnion_congr M.packet.Cimg
  have hZ:A.support.J ''relativeTimeObstacle A M 1=stageFine W.St:=by
    rw [←show (⋃l,U.P.D l)=relativeTimeObstacle A M 1 from U.P.physicalUnion,image_iUnion]
    change (⋃j,A.support.J '' U.P.D j)=⋃j,fineIslands W.St j
    ext z
    constructor
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      have hh:A.support.J '' U.P.D j=fineIslands W.St (W.e.symm j):=by
        rw [U.P.image,W.eqK,W.e.apply_symm_apply]
      exact mem_iUnion.2 ⟨W.e.symm j,hh ▸ hj⟩
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      exact mem_iUnion.2 ⟨W.e j,(W.eqK j |>.trans (U.P.image (W.e j)).symm) ▸ hj⟩
  have hMarks(j:Fin U.P.m):A.support.J '' relativePhysicalFineMarks A M R U.P j=relativeModelFineMarks A M U.P j:=by
    obtain ⟨_,_,_,_,_,_,he,_,_⟩:=actual_AL_relative_fine_mark_data A M R U.P hc j
    exact he
  have hMarkEq(j:Fin _):fineMarkSet W.St j=relativeModelFineMarks A M U.P (W.e j):=by
    ext z
    simp only [fineMarkSet,coarseMarkSet,relativeModelFineMarks,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_setOf_eq,W.eqK,W.phase,iterate_one]
  have hCu:A.support.J ''relativeTimeCusp A M R 1=stageFineCusps W.St:=by
    rw [←actual_AL_time_fine_cusp_union A M R U,image_iUnion]
    change (⋃j,A.support.J '' relativePhysicalFineMarks A M R U.P j)=⋃j,fineMarkSet W.St j
    simp only [hMarks,hMarkEq]
    ext z
    constructor
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      exact mem_iUnion.2 ⟨W.e.symm j,by simpa only [W.e.apply_symm_apply] using hj⟩
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      exact mem_iUnion.2 ⟨W.e j,hj⟩
  exact ⟨hC,hZ,hCu⟩

end GeneralMultibrot.ActualALMeasuredSelection
