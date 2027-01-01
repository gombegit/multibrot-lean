/- Exact physical alignment between arbitrary-prefix GR's critical-zero flower index
and the AL/Phase A critical-value-indexed actual return bouquets.
The wrap at the last old phase uses the genuine full little-return
surjectivity; no arbitrary index shift or point-count identification. -/
module
public import GeneralMultibrot.ActualGRArbitraryPrefixWidth
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryPrefixWidth
open GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRStageZeroAnchors GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualGRPrefixPhaseAAlignment
set_option maxHeartbeats 1600000

/-- Exactly the same actual finite flower, with the +1 physical
critical-value phase. -/
theorem actual_prefix_PhaseA_flower_eq {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(k:ℕ)
    (L:LittleReturn d c (towerPeriod base T.q k*T.q k))(hL:littleFill L=sourceZero T k)(i:Fin (towerPeriod base T.q k)):
    actualFlower L i=sourceFlower T k (i.val+1):=by
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    rw [hL] at hj
    have he:j.val*towerPeriod base T.q k+i.val+1=towerPeriod base T.q k*j.val+(i.val+1):=by ring
    rw [he] at hj
    exact mem_iUnion₂.2 ⟨j.val,Finset.mem_range.2 j.isLt,hj⟩
  · intro hz
    obtain ⟨j,hj,hz⟩:=mem_iUnion₂.1 hz
    let J:Fin (T.q k):=⟨j,Finset.mem_range.1 hj⟩
    refine mem_iUnion.2 ⟨J,?_⟩
    rw [hL]
    have he:J.val*towerPeriod base T.q k+i.val+1=towerPeriod base T.q k*j+(i.val+1):=by dsimp[J];ring
    rwa [he]

/-- The complete phase wrap, not just a one-way containment, follows
from surjectivity of the actual polynomial-like return on its fill. -/
theorem actual_prefix_flower_period_wrap {d base:ℕ}(hd:2≤d){E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(k:ℕ)
    (R:MarkedReturnData d (towerPeriod base T.q k*T.q k) c)(hL:littleFill R.L=sourceZero T k):
    sourceFlower T k (towerPeriod base T.q k)=sourceFlower T k 0:=by
  let p:=towerPeriod base T.q k
  let q:=T.q k
  let f:=criticalIter d c
  let K:=sourceZero T k
  have hq:0<q:=by have:=(T.stage k).S.q_ge;omega
  have hRet:f^[p*q] '' K=K:=by
    rw [show K=littleFill R.L from hL.symm]
    exact actual_return_image_little_fill hd R.L R.component R.connected R.bounded R.zero
  ext z;constructor
  · intro hz
    obtain ⟨j,hj,hz⟩:=mem_iUnion₂.1 hz
    have hj':j<q:=Finset.mem_range.1 hj
    by_cases h:j+1<q
    · refine mem_iUnion₂.2 ⟨j+1,Finset.mem_range.2 h,?_⟩
      simpa only [Nat.mul_succ,Nat.add_zero] using hz
    · have hJ:j+1=q:=by omega
      have he:p*j+p=p*q:=by rw [←hJ,Nat.mul_succ]
      change z∈f^[p*j+p] '' K at hz
      rw [he,hRet] at hz
      exact mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hq,by simpa using hz⟩
  · intro hz
    obtain ⟨j,hj,hz⟩:=mem_iUnion₂.1 hz
    have hj':j<q:=Finset.mem_range.1 hj
    by_cases h:j=0
    · subst j
      have hzK:z∈K:=by simpa using hz
      refine mem_iUnion₂.2 ⟨q-1,Finset.mem_range.2 (by omega),?_⟩
      change z∈f^[p*(q-1)+p] '' K
      rw [←Nat.mul_succ,show (q-1).succ=q by omega,hRet]
      exact hzK
    · refine mem_iUnion₂.2 ⟨j-1,Finset.mem_range.2 (by omega),?_⟩
      change z∈f^[p*(j-1)+p] '' K
      rw [←Nat.mul_succ,show (j-1).succ=j by omega]
      simpa only [Nat.add_zero] using hz

/-- Last critical-value-indexed Phase A flower is the actual central
critical-zero GR flower. Every complement in the two conventions
is exactly the same physical subset of the plane. -/
theorem actual_prefix_PhaseA_reservoir_alignment {d base:ℕ}(hd:2≤d){E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(k:ℕ)
    (R:MarkedReturnData d (towerPeriod base T.q k*T.q k) c)(hL:littleFill R.L=sourceZero T k):
    (∃i:Fin (towerPeriod base T.q k),i.val+1=towerPeriod base T.q k∧actualFlower R.L i=sourceFlower T k 0)∧
      flowerComplement R.L 1=sourceReservoir T k:=by
  let p:=towerPeriod base T.q k
  have hp:0<p:=(T.stage k).S.xExact.1
  let i₀:Fin p:=⟨p-1,by omega⟩
  have hLast:i₀.val+1=p:=by dsimp[i₀];omega
  have hWrap:=actual_prefix_flower_period_wrap hd T k R hL
  have hI:actualFlower R.L i₀=sourceFlower T k 0:=by
    rw [actual_prefix_PhaseA_flower_eq T k R.L hL i₀,hLast,hWrap]
  refine ⟨⟨i₀,hLast,hI⟩,?_⟩
  have hUnion:(⋃i:Fin p,actualFlower R.L i)=⋃i∈Finset.range p,sourceFlower T k i:=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      rw [actual_prefix_PhaseA_flower_eq T k R.L hL i] at hi
      by_cases he:i.val+1=p
      · rw [he,hWrap] at hi
        exact mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hp,hi⟩
      · exact mem_iUnion₂.2 ⟨i.val+1,Finset.mem_range.2 (by have:=i.isLt;omega),hi⟩
    · intro hz
      obtain ⟨i,hi,hz⟩:=mem_iUnion₂.1 hz
      have hi':i<p:=Finset.mem_range.1 hi
      by_cases he:i=0
      · subst i
        exact mem_iUnion.2 ⟨i₀,hI.symm ▸ hz⟩
      · let j:Fin p:=⟨i-1,by omega⟩
        have hj:j.val+1=i:=by dsimp[j];omega
        exact mem_iUnion.2 ⟨j,by rw [actual_prefix_PhaseA_flower_eq T k R.L hL j,hj];exact hz⟩
  unfold flowerComplement sourceReservoir
  rw [hUnion]
  ext z
  simp [outer,not_le,p]
end GeneralMultibrot.ActualGRPrefixPhaseAAlignment
