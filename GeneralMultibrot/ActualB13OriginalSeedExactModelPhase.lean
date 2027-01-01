/- Choose the original forward seed to realize the ALREADY selected
model ray at the actual deepest anchor. The seed's vertex and period
are unchanged. Only its genuine original ray label is chosen from
the actual full hybrid mark match, before Q and the master grid. -/
module
public import GeneralMultibrot.ActualB13ActualFiniteStageGrid
public import GeneralMultibrot.ActualB13OriginalRawFiberFullMatch
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFiniteLandingPortrait (periodic_anchor_forces_every_landing_phase)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualSatellitePortraitCard (actualLandedPhases)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_original_seed_exact_chosen_model_phase
    {d N p:ℕ}(hd:2≤d)(hN:0<N){a b c:ℂ}
    (ha:a∈RepellingInfinite d){K:LittleReturn d a N}
    (S:OriginalForwardRankSeed hd a K)(hExact:ExactPeriodicPoint d a S.x p)
    {J:ℂ→ℂ}{z y:ℂ}(hX:J S.x=z)
    (hMatch:TrueGlobalMarkMatch hd a c J {S.x} {z})
    (hPortrait:actualLandedPhases d hd a S.x=actualLandedPhases d hd b y)
    {A:ℝ}(hA:A∈landingAngles d hd c z):
    ∃S':OriginalForwardRankSeed hd a K,
      S'.q=S.q∧S'.x=S.x∧S'.A∈landingAngles d hd b y∧
      Tendsto (fun t:ℝ=>globalPhi d hd c
        (J (rayPt (fun w=>globalChi d hd w.1 w.2) a (phaseAngle S'.A) t)))
        (𝓝[>]0) (𝓝 (phaseAngle A)):=by
  obtain ⟨u,hu,he,hLim⟩:=hMatch.2 (phaseAngle A,z)
    ⟨norm_phaseAngle _,mem_singleton z,hA⟩
  have huX:u.2=S.x:=mem_singleton_iff.1 hu.2.1
  have huLand:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a u.1)
      (𝓝[>]0) (𝓝 S.x):=huX ▸ hu.2.2
  obtain ⟨α,hα⟩:=exists_real_angle hu.1
  have hLand:α∈landingAngles d hd a S.x:=by
    change Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a (phaseAngle α)) _ _
    rwa[hα]
  have hLand':α∈landingAngles d hd b y:=by
    have hL:phaseAngle α∈actualLandedPhases d hd b y:=
      hPortrait ▸ (show phaseAngle α∈actualLandedPhases d hd a S.x from ⟨norm_phaseAngle _,hLand⟩)
    exact hL.2
  have hμ:cycleMultiplier d a S.x p≠0:=
    norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hExact.periodic)).ne')
  have hFix:(phaseAngle α)^(d^(N*S.q))=phaseAngle α:=
    periodic_anchor_forces_every_landing_phase hd ha.1 hExact hμ (Nat.mul_pos hN S.hq)
      (norm_phaseAngle _) (norm_phaseAngle _) S.hA hLand S.hFix
  let S':OriginalForwardRankSeed hd a K:=
    ⟨S.q,S.hq,S.x,α,S.hx,hLand,S.hTwo,hFix⟩
  refine ⟨S',rfl,rfl,hLand',?_⟩
  change Tendsto (fun t:ℝ=>globalPhi d hd c
      (J (rayPt (fun w=>globalChi d hd w.1 w.2) a (phaseAngle α) t))) _ _
  rwa[hα]

end GeneralMultibrot.ActualNormalizedFilledEnd
