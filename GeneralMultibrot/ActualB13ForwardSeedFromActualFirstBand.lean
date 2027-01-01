/- The E seed is the true old divider at the FIRST relative
value residue of the terminal actual paired Stage. It is
the actual reserved rank of the SAME physical raw band,
so its base-fill membership on both sides is not a new
assumption. Its two genuine shifted characteristic rays
remain distinct by true periodic power injectivity. -/
module
public import GeneralMultibrot.ActualB13OriginalPairedStageBands
public import GeneralMultibrot.ActualBornShortPhaseSelection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualBornShortPhaseSelection
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualShortestPortraitSector (phase_lands_iterate)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_forward_rank_seed_from_first_band {d N:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {K:LittleReturn d a N}{K':LittleReturn d b N}
    (B:OriginalRawRankBand hd a K){M:ℕ}(C:OriginalRankBandMate K' B M)
    (ht:C.t=N-1)(hRa:∃j:Fin d,B.R.x j=(criticalIter d a)^[N-1] B.y)
    (hRb:∃j:Fin d,C.R.x j=(criticalIter d b)^[N-1] C.y):
    ∃S:OriginalForwardRankSeed hd a K,
      S.q=B.n∧S.x=(criticalIter d a)^[N-1] B.y∧S.A=(d:ℝ)^(N-1)*B.A∧
      let y:=(criticalIter d b)^[N-1] C.y
      y∈littleFill K'∧S.A∈landingAngles d hd b y:=by
  let x:ℂ:=(criticalIter d a)^[N-1] B.y
  let y:ℂ:=(criticalIter d b)^[N-1] C.y
  let A:ℝ:=(d:ℝ)^(N-1)*B.A
  let A':ℝ:=(d:ℝ)^(N-1)*B.B
  have hx:x∈littleFill K:=by
    obtain ⟨i,hi⟩:=hRa
    exact B.hSub ⟨i,hi⟩
  have hy:y∈littleFill K':=by
    obtain ⟨i,hi⟩:=hRb
    exact C.hSub ⟨i,hi⟩
  have hA:A∈landingAngles d hd a x:=phase_lands_iterate hd ha.1 B.hA (N-1)
  have hB:A'∈landingAngles d hd a x:=phase_lands_iterate hd ha.1 B.hB (N-1)
  have hA':A∈landingAngles d hd b y:=phase_lands_iterate hd hb.1 C.hA (N-1)
  have hμ:cycleMultiplier d a B.y B.p≠0:=norm_ne_zero_iff.1
    ((zero_lt_one.trans (ha.2.1 _ _ B.hy.periodic)).ne')
  have hBP:(phaseAngle B.B)^(d^(N*B.n))=phaseAngle B.B:=
    periodic_anchor_forces_every_landing_phase hd ha.1 B.hy hμ (Nat.mul_pos hN B.hn)
      (norm_phaseAngle B.A) (norm_phaseAngle B.B) B.hA B.hB B.hFix
  have hPow:phaseAngle A=(phaseAngle B.A)^(d^(N-1)):=by
    rw[show A=(d^(N-1):ℕ)*B.A by dsimp[A];norm_cast,phaseAngle_pow]
  have hPow':phaseAngle A'=(phaseAngle B.B)^(d^(N-1)):=by
    rw[show A'=(d^(N-1):ℕ)*B.B by dsimp[A'];norm_cast,phaseAngle_pow]
  have hi:N-1<N*B.n:=by
    have he:N≤N*B.n:=Nat.le_mul_of_pos_right _ B.hn
    omega
  have hNe:phaseAngle A≠phaseAngle A':=by
    intro eq
    rw[hPow,hPow'] at eq
    exact B.hNe (periodic_phase_power_injective B.hFix hBP hi eq)
  have hPer:(phaseAngle A)^(d^(N*B.n))=phaseAngle A:=by
    rw[hPow]
    exact phase_power_preserves_short B.hFix
  let S:OriginalForwardRankSeed hd a K:=
    ⟨B.n,B.hn,x,A,hx,hA,⟨phaseAngle A,⟨norm_phaseAngle _,hA⟩,
       phaseAngle A',⟨norm_phaseAngle _,hB⟩,hNe⟩,hPer⟩
  exact ⟨S,rfl,rfl,rfl,hy,hA'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
