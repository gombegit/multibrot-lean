/-  Restrict a complete actual marked match to a literal original
periodic anchor and its true model image. Paired portraits follow
from a common actual fixed ray and indistinguishability, not
a Q chosen to fit a previously selected seed. -/
module
public import GeneralMultibrot.ActualB13PairedRelativeStageOldMarkPacket
public import GeneralMultibrot.ActualB13PairedTowerPhaseEnvelope
public import GeneralMultibrot.ActualB13FixedPairedSeedBeforeQ
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualSatellitePortraitCard (actualLandedPhases)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_singleton_global_match_of_actual_member {d:ℕ}(hd:2≤d)
    {a a₀ x z:ℂ}{J:ℂ→ℂ}{X Y:Set ℂ}
    (hJ:InjOn J X)(hx:x∈X)(hz:z∈Y)(he:J x=z)
    (h:TrueGlobalMarkMatch hd a a₀ J X Y):
    TrueGlobalMarkMatch hd a a₀ J {x} {z}:=by
  constructor
  · rintro ⟨u,v⟩ ⟨hu,hv,hL⟩
    have hV:v=x:=mem_singleton_iff.1 hv
    subst v
    obtain ⟨w,hw,hwJ,hwLim⟩:=h.1 (u,x) ⟨hu,hx,hL⟩
    refine ⟨w,⟨hw.1,?_,hw.2.2⟩,hwJ,hwLim⟩
    exact mem_singleton_iff.2 (hwJ.trans he)
  · rintro ⟨u,v⟩ ⟨hu,hv,hL⟩
    have hV:v=z:=mem_singleton_iff.1 hv
    subst v
    obtain ⟨w,hw,hwJ,hwLim⟩:=h.2 (u,z) ⟨hu,hz,hL⟩
    refine ⟨w,⟨hw.1,?_,hw.2.2⟩,hwJ,hwLim⟩
    exact mem_singleton_iff.2 (hJ hw.2.1 hx (hwJ.symm.trans he.symm))

theorem actual_anchor_portrait_from_fixed_common_phase {d p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hFix:(phaseAngle A)^(d^Q)=phaseAngle A):
    actualLandedPhases d hd a x=actualLandedPhases d hd b y:=by
  have hAllA:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 Q:=by
    intro u hu
    have hμ:cycleMultiplier d a x p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hx.periodic)).ne')
    have hP:=periodic_anchor_forces_every_landing_phase hd ha.1 hx hμ hQ (norm_phaseAngle A) hu.1 hA hu.2 hFix
    exact ⟨hu.1,by simpa only[pow_zero,pow_one] using hP⟩
  have hAllB:actualLandedPhases d hd b y⊆eventualPhaseSet d 0 Q:=by
    intro u hu
    have hμ:cycleMultiplier d b y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 _ _ hy.periodic)).ne')
    have hP:=periodic_anchor_forces_every_landing_phase hd hb.1 hy hμ hQ (norm_phaseAngle A) hu.1 hB hu.2 hFix
    exact ⟨hu.1,by simpa only[pow_zero,pow_one] using hP⟩
  exact actual_periodic_portrait_eq_from_common_label hd hQ ha hb hCut hAllA hAllB
    ⟨norm_phaseAngle A,hA⟩ ⟨norm_phaseAngle A,hB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
