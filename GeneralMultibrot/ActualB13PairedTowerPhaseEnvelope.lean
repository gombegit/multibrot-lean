/- The actual common periodic portrait at a single marked ray
extends to the entire portrait by finite-cut rational lamination.
For two coherent paired towers, common physical divider labels
therefore imply exact equality of the complete old-phase unions,
including all degrees and all orbit shifts. -/
module
public import GeneralMultibrot.ActualB13TowerFiniteRayEnvelope
public import GeneralMultibrot.ActualFiniteCutRationalLamination
public import GeneralMultibrot.CanonicalActualOldCutPaths
public import GeneralMultibrot.ActualB13ShiftedRayOrbitCoverage
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualFiniteCutPeriodicLamination (ActualColand)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_periodic_portrait_eq_from_common_label {d Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hA:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 Q)
    (hB:actualLandedPhases d hd b y⊆eventualPhaseSet d 0 Q)
    {u:ℂ}(huA:u∈actualLandedPhases d hd a x)(huB:u∈actualLandedPhases d hd b y):
    actualLandedPhases d hd a x=actualLandedPhases d hd b y:=by
  apply subset_antisymm
  · intro v hv
    have hRel:ActualColand d hd a u v:=⟨x,huA.2,hv.2⟩
    obtain ⟨z,hzu,hzv⟩:=(actual_eventual_lamination_of_indistinguishable hd hQ (hA huA) (hA hv) ha hb hCut).1 hRel
    have he:z=y:=tendsto_nhds_unique hzu huB.2
    exact ⟨hv.1,he ▸ hzv⟩
  · intro v hv
    have hRel:ActualColand d hd b u v:=⟨y,huB.2,hv.2⟩
    obtain ⟨z,hzu,hzv⟩:=(actual_eventual_lamination_of_indistinguishable hd hQ (hB huB) (hB hv) ha hb hCut).2 hRel
    have he:z=x:=tendsto_nhds_unique hzu huA.2
    exact ⟨hv.1,he ▸ hzv⟩

theorem actual_paired_tower_old_phase_union_eq_from_shifted_labels {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{W W':ℝ}
    (T:Tower hd a bound W)(T':Tower hd b bound W')
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hPeriod:∀n,T.p n=T'.p n)
    (hBase:oldPhaseUnion hd a T.X₀=oldPhaseUnion hd b T'.X₀)
    (hPair:∀n,∃i<T.p n,∃j<T'.p n,∃θ:ℝ,
      θ∈landingAngles d hd a ((criticalIter d a)^[i] (T.y n))∧
      θ∈landingAngles d hd b ((criticalIter d b)^[j] (T'.y n))):
    ∀n,oldPhaseUnion hd a (marks d a T.p₀ T.q T.y T.X₀ n)=
      oldPhaseUnion hd b (marks d b T'.p₀ T'.q T'.y T'.X₀ n):=by
  have hEq(n:ℕ)(i:Fin (T.p n))(j:Fin (T'.p n)){θ:ℝ}
      (hθ:θ∈landingAngles d hd a ((criticalIter d a)^[i.val] (T.y n)))
      (hθ':θ∈landingAngles d hd b ((criticalIter d b)^[j.val] (T'.y n))):
      actualLandedPhases d hd a ((criticalIter d a)^[i.val] (T.y n))=
      actualLandedPhases d hd b ((criticalIter d b)^[j.val] (T'.y n)):=by
    let x:ℂ:=(criticalIter d a)^[i.val] (T.y n)
    let y:ℂ:=(criticalIter d b)^[j.val] (T'.y n)
    have hx:x∈marks d a T.p₀ T.q T.y T.X₀ (n+1):=Or.inr (mem_range_self i)
    have hy:y∈marks d b T'.p₀ T'.q T'.y T'.X₀ (n+1):=Or.inr (mem_range_self j)
    have hMarkA:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 (T.p (n+1)):=
      fun z hz=>(actual_tower_old_phase_envelope T (n+1) x hx hz).1
    have hMarkB:actualLandedPhases d hd b y⊆eventualPhaseSet d 0 (T.p (n+1)):=by
      rw[hPeriod]
      exact fun z hz=>(actual_tower_old_phase_envelope T' (n+1) y hy hz).1
    exact actual_periodic_portrait_eq_from_common_label hd (T.p_pos (n+1)) ha hb hCut hMarkA hMarkB
      ⟨norm_phaseAngle _,hθ⟩ ⟨norm_phaseAngle _,hθ'⟩
  have hCov(n:ℕ)(i:Fin (T.p n)):
      ∃j:Fin (T'.p n),actualLandedPhases d hd a ((criticalIter d a)^[i.val] (T.y n))=
      actualLandedPhases d hd b ((criticalIter d b)^[j.val] (T'.y n)):=by
    obtain ⟨i₀,hi₀,j₀,hj₀,θ,hθ,hθ'⟩:=hPair n
    obtain ⟨j,hj,t,ht,ht'⟩:=actual_shifted_shared_ray_coverage hd ha.1 hb.1 (T.p_pos n) (T'.p_pos n)
      (T.yPeriod n).periodic.2 (T'.yPeriod n).periodic.2 hi₀ hj₀ hθ hθ' i.val i.isLt
    exact ⟨⟨j,hj⟩,hEq n i ⟨j,hj⟩ ht ht'⟩
  have hCov'(n:ℕ)(j:Fin (T'.p n)):
      ∃i:Fin (T.p n),actualLandedPhases d hd a ((criticalIter d a)^[i.val] (T.y n))=
      actualLandedPhases d hd b ((criticalIter d b)^[j.val] (T'.y n)):=by
    obtain ⟨i₀,hi₀,j₀,hj₀,θ,hθ,hθ'⟩:=hPair n
    obtain ⟨i,hi,t,ht',ht⟩:=actual_shifted_shared_ray_coverage hd hb.1 ha.1 (T'.p_pos n) (T.p_pos n)
      (T'.yPeriod n).periodic.2 (T.yPeriod n).periodic.2 hj₀ hi₀ hθ' hθ j.val j.isLt
    exact ⟨⟨i,hi⟩,hEq n ⟨i,hi⟩ j ht ht'⟩
  intro n
  induction n with
  | zero=>exact hBase
  | succ n ih=>
    ext u
    constructor
    · rintro hz
      obtain ⟨x,hx,hxl⟩:=mem_iUnion₂.1 hz
      rcases hx with hx|⟨i,rfl⟩
      · have H:u∈oldPhaseUnion hd a (marks d a T.p₀ T.q T.y T.X₀ n):=mem_iUnion₂.2 ⟨x,hx,hxl⟩
        rw[ih] at H
        obtain ⟨y,hy,hyl⟩:=mem_iUnion₂.1 H
        exact mem_iUnion₂.2 ⟨y,Or.inl hy,hyl⟩
      · obtain ⟨j,he⟩:=hCov n i
        exact mem_iUnion₂.2 ⟨_,Or.inr (mem_range_self j),(Set.ext_iff.mp he u).mp hxl⟩
    · rintro hz
      obtain ⟨y,hy,hyl⟩:=mem_iUnion₂.1 hz
      rcases hy with hy|⟨j,rfl⟩
      · have H:u∈oldPhaseUnion hd b (marks d b T'.p₀ T'.q T'.y T'.X₀ n):=mem_iUnion₂.2 ⟨y,hy,hyl⟩
        rw[←ih] at H
        obtain ⟨x,hx,hxl⟩:=mem_iUnion₂.1 H
        exact mem_iUnion₂.2 ⟨x,Or.inl hx,hxl⟩
      · obtain ⟨i,he⟩:=hCov' n j
        exact mem_iUnion₂.2 ⟨_,Or.inr (mem_range_self i),(Set.ext_iff.mp he u).mpr hyl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
