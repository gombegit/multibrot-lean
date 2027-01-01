/- Physical paired satellite towers after arbitrary fixed starting
centers: genuine record selection plus actual narrow-copy diameter
bounds forces equality of the two parameters. No wake-wide ordinary
bound or fiber-to-narrow-copy inclusion is assumed. -/
module
public import GeneralMultibrot.ActualUnboundedTailTowerRigidity
public import GeneralMultibrot.ActualTailRecordTripleCopyReduction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualTailDelay UnboundedActualDelayChain ActualSatelliteCopyStage
open ActualPairedPhysicalStageTower ActualSatelliteRecordSubsequence ActualNarrowCopyPairRigidity
open ActualDynamicalBoettcher ParameterRaysCore ActualParamRayExterior
variable [Deg:CuspDegree]
set_option maxHeartbeats 2500000

/-- Every physical paired tower with unbounded relative periods is
rigid once the actual ordinary narrow-copy estimate holds for its
fixed initial physical center. Hard records, all marks, copy
connectedness, and arbitrarily late record extraction are proved. -/
theorem actual_unbounded_physical_tower_eq_of_triple_ordinary
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {a b:ℂ}{base:ℕ}(T:PhysicalTower Deg.d Deg.hd E a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j)
    {bExp θ β C₀:ℝ}(hθ:0<θ)(hθ1:θ<1)(hb:θ<bExp)(hβ:0<β)(hC₀:0<C₀)
    {Qord:ℕ}(hOrd:OrdinaryTailRecordTripleCopyEstimate E base (T.stage 0).parent bExp θ β C₀ Qord):a=b:=by
  let n:=towerPeriod base T.q
  let c:ℕ→ℂ:=fun i=>match i with
    | 0 => (T.stage 0).parent
    | j+1 => (T.stage j).S.center
  have hN:∀ j,n (j+1)=n j*T.q j:=fun _=>rfl
  have hcBase:IsCenter Deg.d (c 0) (n 0):=(T.stage 0).link.ha
  have hL:∀j,Link Deg.d (n j) (T.q j) (c j) (c (j+1)):=by
    intro j
    cases j with
    |zero=>exact (T.stage 0).link
    |succ j=>exact (T.actual_adjacent hE j).1
  obtain ⟨C,hC,Qmin,growth,hGrowth,hSize⟩:=actual_all_tail_record_triple_copies_of_ordinary hcBase E hE hΦ hθ hθ1 hb hβ hC₀ hOrd
  apply pair_eq_of_actual_narrow_copy_rate Deg.hd E hC hGrowth
  intro q₀
  obtain ⟨j,hj,hQ,hRec,hTail,hPrev,hNext⟩:=actual_unbounded_tail_record_links n T.q c hcBase hN hL hU (max q₀ Qmin) 2
  let Q:=T.q (j+1)
  let P:Stage Deg.hd E a (n j) (T.q j):=(T.stage j).S
  let S:Stage Deg.hd E a (n j*T.q j) Q:=(T.stage (j+1)).S
  have hQ₀:q₀≤Q:=(le_max_left _ _).trans hQ
  have hQmin:Qmin≤Q:=(le_max_right _ _).trans hQ
  have hk:T.q j≤Q:=(hRec j (by omega)).le
  let i:=j-1
  have hi:i+1=j:=by dsimp [i];omega
  let Older:Stage Deg.hd E a (n i) (T.q i):=(T.stage i).S
  have hOldPer:n j=n i*T.q i:=by rw [←hi,hN i]
  have hOldQ:T.q i≤Q:=(hRec i (by omega)).le
  have hOldTail:Tail Deg.d Q (n 0) (c 0) (n i) (c i):=
    actual_tail_prefix n T.q c hcBase hN hL Q i (fun l hl=>(hRec l (by omega)).le)
  have hOldLink:Link Deg.d (n i) (T.q i) (c i) (c j):=by rw [←hi];exact hL i
  have hOldCenter:Older.center=c j:=by rw [←hi] <;> rfl
  obtain ⟨A,hDiam⟩:=hSize Q (n j) (T.q j) hQmin hk (c j) (c (j+1)) (c (j+2)) a
    hTail hPrev hNext (n i) (T.q i) (c i) hOldPer hOldQ hOldTail hOldLink Older P S hOldCenter rfl rfl
  have hqPos:0<Q:=by have:=S.q_ge;omega
  exact ⟨Q,n j*T.q j,(n j*T.q j)*Q,c (j+1),A,S.A,S.B,S.r,hQ₀,hqPos,
    T.member_left (j+1),T.member_right (j+1),hDiam⟩
end GeneralMultibrot.ActualSibling21
