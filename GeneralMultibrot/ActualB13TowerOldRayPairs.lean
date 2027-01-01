/- The complete old-star dictionary of an actual bounded
Phase-A tower is finite, nonempty and has at least two true
rays at each marked vertex. This is derived from the actual
CellSystem old-period, full contact and dividing fields,
and gives exactly the literal old-cut union for the terminal
cell lemma. No independent phase-index set is chosen. -/
module
public import GeneralMultibrot.ActualB13ModelTowerOldCellSlit
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_tower_complete_old_ray_pairs {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ):
    let X:=marks d c T.p₀ T.q T.y T.X₀ n
    let I:=actualRayLandingPairs hd c X
    I.Finite∧I.Nonempty∧(∀u∈I,∃v∈I,u.1≠v.1∧u.2=v.2)∧
      Prod.fst '' I=⋃x∈X,phases d hd c x:=by
  intro X I
  let S:=T.cell n
  have hF:∀x∈X,(phases d hd c x).Finite:=by
    intro x hx
    obtain ⟨p,_,hPer⟩:=S.oldPeriods x hx
    exact (full_phases_finite_nonempty hd hc.1 hPer (hc.2.1 _ _ hPer.periodic)).1
  have hI:I.Finite:=actual_ray_landing_pairs_finite hd S.oldFinite hF
  have hTwo(u:ℂ × ℂ)(hu:u∈I):∃v∈I,u.1≠v.1∧u.2=v.2:=by
    obtain ⟨A,B,hA,hB,hNe⟩:=S.oldDividing u.2 hu.2.1
    by_cases e:u.1=phaseAngle A
    · exact ⟨(phaseAngle B,u.2),⟨norm_phaseAngle _,hu.2.1,hB⟩,e.symm ▸ hNe,rfl⟩
    · exact ⟨(phaseAngle A,u.2),⟨norm_phaseAngle _,hu.2.1,hA⟩,e,rfl⟩
  let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
  have hy:S.y∈X:=by
    have H:(criticalIter d c)^[i₀.val] S.y∈{(criticalIter d c)^[i₀.val] S.y}:=mem_singleton _
    have H':(criticalIter d c)^[i₀.val] S.y∈X∩((criticalIter d c)^[i₀.val+1] '' littleFill (T.L n)):=
      (S.contact i₀).symm ▸ H
    simpa[i₀] using H'.1
  obtain ⟨a,b,ha,hb,hNe⟩:=S.oldDividing S.y hy
  have hN:I.Nonempty:=⟨(phaseAngle a,S.y),⟨norm_phaseAngle a,hy,ha⟩⟩
  refine ⟨hI,hN,hTwo,?_⟩
  ext u
  constructor
  · rintro ⟨⟨w,z⟩,hz,rfl⟩
    exact mem_iUnion₂.2 ⟨z,hz.2.1,⟨hz.1,hz.2.2⟩⟩
  · intro hu
    obtain ⟨z,hz,hL⟩:=mem_iUnion₂.1 hu
    exact ⟨(u,z),⟨hL.1,hz,hL.2⟩,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
