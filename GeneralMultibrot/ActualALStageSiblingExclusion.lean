/-
Private general-degree Multibrot. The genuine older little fill
misses every actual deeper phase of distinct old residue (not just
the immediate child). The proof uses true nested physical Stage
zero-fills and the exact immediate sibling theorem; moving an
arbitrary exponent to its true child residue uses invariance of the
whole child fill. The AL3.0 level-j sibling bush union is therefore
compact and misses the entire old little fill.
-/
module
public import GeneralMultibrot.ActualGRArbitraryPrefixGeometry
public import GeneralMultibrot.ActualGRSiblingBouquetExclusion

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore 
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRSiblingBouquetExclusion GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualALStageSiblingExclusion
set_option maxHeartbeats 1900000

lemma actual_tower_period_dvd (base:ℕ)(q:ℕ→ℕ){i j:ℕ}(h:i≤j):
    towerPeriod base q i∣towerPeriod base q j:=by
  induction j with
  | zero =>
    have he:i=0:=by omega
    subst i;exact dvd_rfl
  | succ j ih =>
    by_cases he:i=j+1
    · rw [he]
    · have hi:i≤j:=by omega
      change towerPeriod base q i∣towerPeriod base q j*q j
      exact (ih hi).trans (dvd_mul_right _ _)

theorem actual_older_stage_excludes_deeper_flower {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)
    {j k i:ℕ}(hj:j+1≤k)(hi:i%towerPeriod base T.q (j+1)≠0):
    Disjoint (sourceZero T j) (sourceFlower T k i):=by
  let f:=criticalIter d c
  let n:=towerPeriod base T.q (j+1)
  let m:=towerPeriod base T.q (j+2)
  have hmPos:0<m:=(T.stage (j+1)).S.pos
  have hn:n∣towerPeriod base T.q k:=actual_tower_period_dvd base T.q hj
  have hnm:n∣m:=actual_tower_period_dvd base T.q (by omega)
  obtain ⟨L,_,_,_,_,_,_,hFill⟩:=actual_stage_zero_survivor_is_littleFill hd E hE
    (T.stage (j+1)).S (T.stage (j+1)).S.aInCopy (T.stage (j+1)).S.a_ne_root
  have hSub:sourceZero T k⊆sourceZero T (j+1):=(actual_arbitrary_base_zero_nested hE T) hj
  have hL:sourceZero T (j+1)=littleFill L:=hFill
  have hInv:MapsTo (f^[m]) (sourceZero T (j+1)) (sourceZero T (j+1)):=by
    rw [hL];exact fun _ hz=>littleFill_return_invariant L hz
  apply disjoint_left.2
  intro z hz hzF
  obtain ⟨a,ha,w,hw,hew⟩:=mem_iUnion₂.1 hzF
  let R:=towerPeriod base T.q k*a+i
  have hModEq:R%m%n=i%n:=by
    rw [Nat.mod_mod_of_dvd _ hnm]
    dsimp [R]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hn,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod]
  have hr:R%m<m:=Nat.mod_lt _ hmPos
  have hrN:R%m%n≠0:=hModEq ▸ hi
  have hz':z∈f^[R%m] '' sourceZero T (j+1):=by
    refine ⟨(f^[m])^[R/m] w,(hInv.iterate (R/m)) (hSub hw),?_⟩
    change (f^[R%m]) ((f^[m])^[R/m] w)=z
    rw [←iterate_mul,←iterate_add_apply,Nat.mod_add_div]
    exact hew
  exact disjoint_left.1 (actual_older_fill_excludes_sibling_younger_phase hd E hE
    (T.stage j).S (T.stage (j+1)).S (T.stage (j+1)).S.aInCopy (T.stage (j+1)).S.a_ne_root hr hrN) hz hz'

/-- Genuine level-j reservoir: its other periodic bushes form a
compact closed subset which is disjoint from the entire selected
old little fill, not merely from the distinguished central bush. -/
theorem actual_AL_stage_other_bouquets_compact {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)(j:ℕ):
    let n:=towerPeriod base T.q (j+1)
    let B:=sourceFlower T (j+1) 0
    let Z:=⋃i∈Finset.range n,sourceFlower T (j+1) i
    B⊆sourceZero T j∧B⊆Z∧IsCompact (Z\B)∧Disjoint (sourceZero T j) (Z\B):=by
  let f:=criticalIter d c
  let n:=towerPeriod base T.q (j+1)
  let B:=sourceFlower T (j+1) 0
  let Z:=⋃i∈Finset.range n,sourceFlower T (j+1) i
  let Bad:=⋃i∈(Finset.range n).filter (fun j=>j≠0),sourceFlower T (j+1) i
  have hn:0<n:=(T.stage j).S.pos
  obtain ⟨L,_,_,_,_,_,_,hFill⟩:=actual_stage_zero_survivor_is_littleFill hd E hE
    (T.stage j).S (T.stage j).S.aInCopy (T.stage j).S.a_ne_root
  have hL:sourceZero T j=littleFill L:=hFill
  have hInv:MapsTo (f^[n]) (sourceZero T j) (sourceZero T j):=by
    rw [hL];exact fun _ hz=>littleFill_return_invariant L hz
  have hSub:sourceZero T (j+1)⊆sourceZero T j:=(actual_arbitrary_base_zero_nested hE T) (by omega)
  have hB:B⊆sourceZero T j:=by
    intro z hz
    obtain ⟨a,ha,w,hw,hew⟩:=mem_iUnion₂.1 hz
    have hIter:(f^[n])^[a] w∈sourceZero T j:=(hInv.iterate a) (hSub hw)
    rw [←iterate_mul] at hIter
    rw [show towerPeriod base T.q (j+1)*a+0=n*a by simp[n]] at hew
    rwa [hew] at hIter
  have hBZ:B⊆Z:=fun z hz=>mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hn,hz⟩
  have hDis:Disjoint (sourceZero T j) Bad:=by
    apply disjoint_left.2
    intro z hz hBad
    obtain ⟨i,hi,hiZ⟩:=mem_iUnion₂.1 hBad
    obtain ⟨hIn,hNe⟩:=Finset.mem_filter.1 hi
    have hLt:=Finset.mem_range.1 hIn
    have hMod:i%n≠0:=by rw [Nat.mod_eq_of_lt hLt];exact hNe
    exact disjoint_left.1 (actual_older_stage_excludes_deeper_flower T hE le_rfl hMod) hz hiZ
  have hEq:Z\B=Bad:=by
    apply subset_antisymm
    · rintro z ⟨hz,hzB⟩
      obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hz
      refine mem_iUnion₂.2 ⟨i,Finset.mem_filter.2 ⟨hi,?_⟩,hzi⟩
      intro he;subst i;exact hzB hzi
    · intro z hz
      obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hz
      exact ⟨mem_iUnion₂.2 ⟨i,(Finset.mem_filter.1 hi).1,hzi⟩,fun he=>disjoint_left.1 hDis (hB he) hz⟩
  obtain ⟨L',_,_,_,_,_,_,hFill'⟩:=actual_stage_zero_survivor_is_littleFill hd E hE
    (T.stage (j+1)).S (T.stage (j+1)).S.aInCopy (T.stage (j+1)).S.a_ne_root
  have hL':sourceZero T (j+1)=littleFill L':=hFill'
  have hComp:∀i,IsCompact (sourceFlower T (j+1) i):=by
    intro i
    unfold sourceFlower
    apply Finset.isCompact_biUnion
    intro a ha
    rw [hL']
    exact (littleFill_isCompact L').image (return_continuous d c _)
  change B⊆sourceZero T j∧B⊆Z∧IsCompact (Z\B)∧Disjoint (sourceZero T j) (Z\B)
  rw [hEq]
  exact ⟨hB,hBZ,((Finset.range n).filter (fun j=>j≠0)).isCompact_biUnion
    (fun i _=>hComp i),hDis⟩

end GeneralMultibrot.ActualALStageSiblingExclusion
