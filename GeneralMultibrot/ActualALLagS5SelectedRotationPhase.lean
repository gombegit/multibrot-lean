/- Exact S5 physical return phase at the selected rotation time.
A fine source island containing an original coarse point has the
actual rotated return index, not a chosen independent tag.
Both literal endpoint labels are retained. Source-only. -/
module
public import GeneralMultibrot.ActualALLagS5NonneighbourWidth
public import GeneralMultibrot.ActualALCanonicalGapFineLabels
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualGlobalFlowerWidth
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAStarAlternation
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualFineIslandComponentChain
open Fin.NatCast
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J:LagH1EndAtlas A M P U Z C₁ L₀ L₁)
    (C:LagChosenModelCutCells A M)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "Pmod"=>(fun k:Fin p=>J.D₀.model.P (some k))
local notation "hmod"=>(fun k:Fin p=>J.D₀.model.h (some k))
local notation "Psrc"=>(fun k:Fin p=>M.marked.B.S.P (some k))
local notation "hsrc"=>(fun k:Fin p=>M.marked.B.S.h (some k))
local notation "Lm"=>(GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))
local notation "Hh"=>lagModelHeight A
local notation "S₀"=>(GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "K₀"=>relativeCoarsePhysical A M

/-- True physical relative coarse phase forward return. The model
conjugacy is used only on the actual compact cap and the full
periodic flower rotates by the exact calendar remainder. -/
theorem actual_AL_relative_coarse_phase_rotate (s:ℕ)(k:Fin p):
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (K₀ k)
      (K₀ ⟨(k.val+s)%p,Nat.mod_lt _ k.pos⟩):=by
  let f:=criticalIter d A.support.a
  let B:=fun k:Fin p=>actualFlower Lm k
  let k':Fin p:=⟨(k.val+s)%p,Nat.mod_lt _ k.pos⟩
  haveI:NeZero p:=⟨k.pos.ne'⟩
  have hIter:∀s:ℕ,∀k:Fin p,((finRotate p:Fin p→Fin p)^[s]) k=k+(s:Fin p):=by
    intro s
    induction s with
    | zero=>simp
    | succ s ih=>intro k;rw [iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  have hk:((finRotate p:Fin p→Fin p)^[s]) k=k':=by
    rw [hIter]
    apply Fin.ext
    change (k+(s:Fin p)).val=(k.val+s)%p
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  have hMap:∀j:Fin p,MapsTo f (B j) (B (finRotate p j)):=actual_flower_forward_rotate Lm
  have hN:=A.normalized_iterate
  intro z hz
  have hzB:A.support.J z∈B k:=(M.packet.Cimg k).le (mem_image_of_mem _ hz)
  have hF:=actual_cycle_iterate_maps (finRotate p) B hMap s k hzB
  rw [hk] at hF
  have he:A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)*s] z)=f^[s] (A.support.J z):=
    hN.2.2 0 s z (M.packet.Csub k hz)
  rw [←he] at hF
  have hJ:A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)*s] z)∈A.support.J '' K₀ k':=
    (M.packet.Cimg k').symm ▸ hF
  obtain ⟨w,hw,he'⟩:=hJ
  exact A.support.J.injective he' ▸ hw

/-- ANY actual relative depth-s fine source hole containing a true
original physical coarse point has precisely that phase's s-shift
in the SAME full palette. This does not identify all fine inverse
components with periodic primaries or use global Q-injectivity. -/
theorem actual_AL_rotation_fine_hole_index (s:ℕ)(S:RelativeFineTimeData A M s)
    (r:Fin S.P.m)(k:Fin p){z:ℂ}(hz:z∈actualSewnFineHole A M s S r)
    (hz₀:z∈(A.time.A s).H ''K₀ k):
    (S.P.index r).val=(k.val+s)%p:=by
  obtain ⟨v,hv,he⟩:=hz
  obtain ⟨w,hw,he'⟩:=hz₀
  have hEq:v=w:=(A.time.A s).H.injective (he.trans he'.symm)
  have hv₀:v∈K₀ k:=hEq.symm ▸ hw
  let k':Fin p:=⟨(k.val+s)%p,Nat.mod_lt _ k.pos⟩
  have hRet₀:((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) v∈K₀ (S.P.index r):=S.P.maps r hv
  have hRet₁:((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) v∈K₀ k':=actual_AL_relative_coarse_phase_rotate A M s k hv₀
  have hI:S.P.index r=k':=by
    by_contra hne
    exact disjoint_left.1 (M.marked.coarse.disjoint hne) hRet₀ hRet₁
  exact congrArg Fin.val hI

variable (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))

include W in
/-- The exact original (UNREVERSED) literal endpoints of any
canonical gap have the labelled model class phases. The switched
canonical orientation is undone explicitly, not a lost deck. -/
theorem actual_AL_canonical_gap_literal_phase
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (G:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect t D q γ i₀ i₁)
    (hγ:∀r,γ r∈(A.time.A t).D):
    D.P.index i₀=G.Ref.Dmod.arc.e∧D.P.index i₁=G.Ref.Dmod.arc.f:=by
  obtain ⟨_,h₀,h₁,_,_⟩:=actual_AL_canonical_gap_fine_labels A M P U Z C₁ L₀ L₁ J W C a Mrect G hγ
  rw [G.low_eq,G.near_eq] at h₀
  rw [G.high_eq,G.far_eq] at h₁
  rw [G.Ref.modE,G.Ref.modF]
  cases hrev:G.rev
  · exact ⟨by simpa [hrev] using h₀,by simpa [hrev] using h₁⟩
  · exact ⟨by simpa [hrev] using h₁,by simpa [hrev] using h₀⟩

end GeneralMultibrot.ActualALMeasuredSelection
