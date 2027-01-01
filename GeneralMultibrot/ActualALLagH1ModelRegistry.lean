/- Actual calibrated normalized Stage registry on the SAME two
marked model systems chosen by the original sewn analytic atlas.
The actual time-one palette is reindexed by its proved complete
connected-component bijection. Source list numbers and all
ordinary real marks are kept; only the literal hole-index names
change. No new canonical projections or model class choices.
Recovered source pending fresh verification. -/
module
public import GeneralMultibrot.ActualALLagH1EndAtlas
public import GeneralMultibrot.ActualALStageFixedEndSplice
public import GeneralMultibrot.ActualALRelativeStageFineIndex
public import GeneralMultibrot.ActualALMarkedSystemReindex
public import GeneralMultibrot.ActualALModelStageRegistry

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALGapRegistrySelection
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALCalibratedRegistry
open GeneralMultibrot.ActualALModelStageRegistry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

theorem actual_AL_ray_marks_of_reflected_HEq {d:ℕ}{hd:2≤d}{c:ℂ}
    {M M':Set ℂ}{θ P θ' P':ℂ→ℂ}{h h':ℝ}
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' P' h')
    (hM:M=M')(hθ:θ=θ')(hP:P=P')(hh:h=h')(hR:HEq R R'):
    actualRealRayMarks hd c M R=actualRealRayMarks hd c M' R':=by
  subst M';subst θ';subst P';subst h'
  rw [eq_of_heq hR]

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G₀:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G₀.Y V 0) (G₀.K 0)}{N i:ℕ}(A:PhysicalLagContext G₀ V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)

structure LagH1ModelRegistry where
  St:StageStep hd A.support.a (lagModelHeight A) (M.S (i+1)).P.L M.New.y
    (⟨towerPeriod 1 T'.relative (i+1)-1,by have h:=M.pPos;omega⟩:Fin (towerPeriod 1 T'.relative (i+1)))
  e:Fin (1+d*(towerPeriod 1 T'.relative (i+1)-1))≃Fin U.P.m
  eqK:∀j,fineIslands St j=U.P.L (e j)
  phase:∀j,finePhase St j=U.P.index (e j)
  B:MarkedSystem {z|greenPotential d A.support.a z<lagModelHeight A} (actualFlower (M.S (i+1)).P.L)
  F:MarkedSystem {z|greenPotential d A.support.a z<lagModelHeight A/(d:ℝ)} (fineIslands St)
  BP:B.P=Z.D₀.model.P
  Bh:B.h=Z.D₀.model.h
  Bθ:B.θ=Z.D₀.model.θ
  BR:∀j,HEq (B.refl j) (Z.D₀.model.refl j)
  FP:∀j,F.P (some j)=Z.D₁.model.P (some (e j))
  Fh:∀j,F.h (some j)=Z.D₁.model.h (some (e j))
  Fθ:∀j,F.θ j=Z.D₁.model.θ (e j)
  FR:∀j,HEq (F.refl j) (Z.D₁.model.refl (e j))
  G:StagePhysicalRegistry St F B
  phaseMap:G.phaseMap=finePhase St
  num0:G.targetNum=C₀.num
  r0:G.targetR=Z.r₀m
  num1:∀j,G.num j=C₁.num (e j)
  r1:∀j,G.r j=Z.r₁m (e j)

theorem actual_AL_lag_H1_model_registry
    (hE:∀c,E.chart c=parameterPhi d hd c)(hp:3≤towerPeriod 1 T'.relative (i+1)):
    Nonempty (LagH1ModelRegistry A M R U C₀ C₁ L₀ L₁ Z):=by
  have hH:=lagModelHeight_pos A
  have hq:2≤T'.relative (i+1):=(T'.bound (i+1)).1
  obtain ⟨St⟩:=actual_AL_stage_fine_setup hd hq hp A.support.ha (M.Z (i+1)).per hH
    (M.S i).P.L (M.S (i+1)).P.L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  obtain ⟨e,hK,hPhase⟩:=actual_AL_relative_stage_fine_index A M U St
  have hBdom:lagModelDisk A 0={z|greenPotential d A.support.a z<lagModelHeight A}:=by simp [lagModelDisk]
  have hBholes:(fun j=>A.support.J '' relativeCoarsePhysical A M j)=actualFlower (M.S (i+1)).P.L:=funext M.packet.Cimg
  let B:=actualALRetargetMarkedSystem Z.D₀.model hBdom hBholes
  obtain ⟨hBP,hBh,_,hBθ,hBR⟩:=actual_AL_retarget_marked_system_exact Z.D₀.model hBdom hBholes
  have hFdom:lagModelDisk A 1={z|greenPotential d A.support.a z<lagModelHeight A/(d:ℝ)}:=by simp [lagModelDisk]
  have hFholes:(fun j=>A.support.J '' U.P.D (e j))=fineIslands St:=funext (fun j=>(U.P.image (e j)).trans (hK j).symm)
  let D:=actualALReindexMarkedSystem Z.D₁.model e
  let F:=actualALRetargetMarkedSystem D hFdom hFholes
  obtain ⟨hFP₀,hFh₀,_,hFθ₀,hFR₀⟩:=actual_AL_reindex_marked_system_exact Z.D₁.model e
  obtain ⟨hFP₁,hFh₁,_,hFθ₁,hFR₁⟩:=actual_AL_retarget_marked_system_exact D hFdom hFholes
  have hFP(j:Fin _):F.P (some j)=Z.D₁.model.P (some (e j)):=congrFun (hFP₁.trans hFP₀) (some j)
  have hFh(j:Fin _):F.h (some j)=Z.D₁.model.h (some (e j)):=congrFun (hFh₁.trans hFh₀) (some j)
  have hFθ(j:Fin _):F.θ j=Z.D₁.model.θ (e j):=congrFun (hFθ₁.trans hFθ₀) j
  have hFR(j:Fin _):HEq (F.refl j) (Z.D₁.model.refl (e j)):=(hFR₁ j).trans (hFR₀ j)
  have hFmarks(j:Fin _):fineMarkSet St j=relativeModelFineMarks A M U.P (e j):=by
    ext z
    simp only [fineMarkSet,coarseMarkSet,relativeModelFineMarks,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_setOf_eq,
      hK,hPhase,iterate_one]
  have hMarkB(j:Fin _)(x:ℝ):x∈actualRealRayMarks hd A.support.a (coarseMarkSet St j) (B.refl j)↔
      ∃k:Fin (C₀.num j),∃n:ℤ,x=Z.r₀m j k+n:=by
    rw [actual_AL_ray_marks_of_reflected_HEq (B.refl j) (Z.D₀.model.refl j) rfl
      (congrFun hBθ j) (congrFun hBP (some j)) (congrFun hBh (some j)) (hBR j)]
    exact Z.mMarks0 j x
  have hMarkF(j:Fin _)(x:ℝ):x∈actualRealRayMarks hd A.support.a (fineMarkSet St j) (F.refl j)↔
      ∃k:Fin (C₁.num (e j)),∃n:ℤ,x=Z.r₁m (e j) k+n:=by
    rw [actual_AL_ray_marks_of_reflected_HEq (F.refl j) (Z.D₁.model.refl (e j)) (hFmarks j)
      (hFθ j) (hFP j) (hFh j) (hFR j)]
    exact Z.mMarks1 (e j) x
  obtain ⟨G,hG,hGB,hGN,hGB',hGPhase⟩:=actual_AL_stage_registry A.support.ha.1 hp St F B
  let G':StagePhysicalRegistry St F B:=calibratedRegistry G (fun j=>C₁.num (e j)) (fun j=>Z.r₁m (e j))
    C₀.num Z.r₀m (fun j=>Z.mLt1 (e j)) (fun j=>Z.mPer1 (e j))
    Z.mLt0 Z.mPer0 hMarkF hMarkB
  exact ⟨⟨St,e,hK,hPhase,B,F,hBP,hBh,hBθ,hBR,hFP,hFh,hFθ,hFR,G',hGPhase,rfl,rfl,fun _=>rfl,fun _=>rfl⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
