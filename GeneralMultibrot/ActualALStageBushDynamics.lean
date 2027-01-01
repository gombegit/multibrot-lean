/-
Private general-degree Multibrot AL1.1/3.0. Genuine relative whole
bush dynamics of the actual physical tower. Every periodic flower
is forward invariant under the old full return, including the
wrap at its last child phase. The distinguished central flower
contains the actual critical point. Every other earlier flower
remains in the other-bush union, by exact physical stage exclusion,
not by assuming distinct labels imply disjoint physical sets.
-/
module
public import GeneralMultibrot.ActualALStageSiblingExclusion

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualALStageSiblingExclusion
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualALStageBushDynamics
set_option maxHeartbeats 1900000

/-- Every actual flower in a stage is mapped into itself by the
true period return of that stage's parent. -/
theorem actual_stage_flower_return_invariant {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)(k i:ℕ):
    MapsTo ((criticalIter d c)^[towerPeriod base T.q k]) (sourceFlower T k i) (sourceFlower T k i):=by
  let n:=towerPeriod base T.q k
  let q:=T.q k
  let f:=criticalIter d c
  have hq:0<q:=by have:=(T.stage k).S.q_ge;omega
  obtain ⟨L,_,_,_,_,_,_,hFill⟩:=actual_stage_zero_survivor_is_littleFill hd E hE
    (T.stage k).S (T.stage k).S.aInCopy (T.stage k).S.a_ne_root
  have hL:sourceZero T k=littleFill L:=hFill
  have hInv:MapsTo (f^[n*q]) (sourceZero T k) (sourceZero T k):=by
    rw [hL];exact fun _ hz=>littleFill_return_invariant L hz
  intro z hz
  obtain ⟨a,ha,w,hw,rfl⟩:=mem_iUnion₂.1 hz
  have ha':a<q:=Finset.mem_range.1 ha
  have he:n+(n*a+i)=n*(a+1)+i:=by ring
  change (f^[n]) (f^[n*a+i] w)∈sourceFlower T k i
  rw [←iterate_add_apply,he]
  by_cases haS:a+1<q
  · exact mem_iUnion₂.2 ⟨a+1,Finset.mem_range.2 haS,mem_image_of_mem _ hw⟩
  · have haQ:a+1=q:=by omega
    rw [haQ,show n*q+i=i+n*q by omega,iterate_add_apply]
    refine mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hq,?_⟩
    exact ⟨f^[n*q] w,hInv hw,by simp[n,f]⟩

/-- Actual distinguished old-stage central bush, its whole earlier
periodic union, and the full forward invariance of all other
bushes, for a true physical tail with any base period. -/
theorem actual_AL_stage_central_bush_dynamics {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)(j:ℕ):
    let n:=towerPeriod base T.q (j+1)
    let B:=sourceFlower T (j+1) 0
    let Z:=⋃i∈Finset.range n,sourceFlower T (j+1) i
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    (0:ℂ)∈B∧B⊆sourceZero T j∧B⊆Z∧IsCompact B∧IsCompact (Z\B)∧
      Disjoint (sourceZero T j) (Z\B)∧MapsTo F B B∧MapsTo F (Z\B) (Z\B):=by
  let n:=towerPeriod base T.q (j+1)
  let B:=sourceFlower T (j+1) 0
  let Z:=⋃i∈Finset.range n,sourceFlower T (j+1) i
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  obtain ⟨hB,hBZ,hBad,hDis⟩:=actual_AL_stage_other_bouquets_compact T hE j
  obtain ⟨L,_,_,_,_,_,h0,hFill⟩:=actual_stage_zero_survivor_is_littleFill hd E hE
    (T.stage (j+1)).S (T.stage (j+1)).S.aInCopy (T.stage (j+1)).S.a_ne_root
  have hL:sourceZero T (j+1)=littleFill L:=hFill
  have hq:0<T.q (j+1):=by have:=(T.stage (j+1)).S.q_ge;omega
  have h0B:(0:ℂ)∈B:=by
    refine mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hq,?_⟩
    simpa [hL] using h0
  have hBc:IsCompact B:=by
    change IsCompact (⋃a∈Finset.range (T.q (j+1)),(criticalIter d c)^[n*a+0] '' sourceZero T (j+1))
    apply Finset.isCompact_biUnion
    intro a ha
    rw [hL]
    exact (littleFill_isCompact L).image (return_continuous d c _)
  refine ⟨h0B,hB,hBZ,hBc,hBad,hDis,actual_stage_flower_return_invariant T hE (j+1) 0,?_⟩
  intro z hz
  obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.1 hz.1
  have hiNe:i≠0:=fun he=>hz.2 (he ▸ hzi)
  have hiLt:=Finset.mem_range.1 hi
  have hiMod:i%n≠0:=by rw [Nat.mod_eq_of_lt hiLt];exact hiNe
  have hf: F z∈sourceFlower T (j+1) i:=actual_stage_flower_return_invariant T hE (j+1) i hzi
  exact ⟨mem_iUnion₂.2 ⟨i,hi,hf⟩,fun he=>disjoint_left.1
    (actual_older_stage_excludes_deeper_flower T hE le_rfl hiMod) (hB he) hf⟩

end GeneralMultibrot.ActualALStageBushDynamics
