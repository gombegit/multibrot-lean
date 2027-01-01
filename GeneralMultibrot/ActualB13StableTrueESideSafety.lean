/-  The true E member of Side uses the fixed stable terminal
connector, not a reselected connector at each comparison depth.
The same real angle is used in the two parameter models; phase
equality alone is only used to transfer landing, not to identify
unwrapped high access paths. -/
module
public import GeneralMultibrot.ActualB13LiteralEauxRegistryAtAllHorizons
public import GeneralMultibrot.ActualB13AllDepthFixedEComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

def actualStableTrueE
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}
    (S:StableRankTerminalFamily V)(δ:ℝ)(A:ℕ→ℝ)(n k:ℕ):ℝ→ℂ:=
  forwardAccess d c (join (highPhysicalArm hd c (T.cell (n+2)).y δ 0 (A n)) (S.terminal n).base.g) (k+1)

theorem actual_stable_true_E_safety
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(S:StableRankTerminalFamily V)
    {δ:ℝ}(hδ:0<δ)(A:ℕ→ℝ)(hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y):
    (∀n k,k<T.p (n+1)→LandedPath (finitePostcritical d c (T.p (n+1)))ᶜ
      (actualSideStart hd c δ k) (actualSideMark d c k) (actualStableTrueE S δ A n k))∧
    ∀n k,k+1<T.p (n+1)→actualStableTrueE S δ A n (k+1)=criticalIter d c∘actualStableTrueE S δ A n k:=by
  have hall(n:ℕ):let E:=forwardAccess d c (join (highPhysicalArm hd c (T.cell (n+2)).y δ 0 (A n)) (S.terminal n).base.g)
      (∀j∈Icc (1:ℕ) (T.p (n+1)),LandedPath (finitePostcritical d c (T.p (n+1)))ᶜ
        (directPhysicalStrip hd c ((d:ℝ)^(j-1)*δ,0)) (criticalOrbit d c j) (E j))∧
      ∀j,1≤j→j<T.p (n+1)→E (j+1)=criticalIter d c∘E j:=by
    intro E
    obtain ⟨hPer,_⟩:=actual_next_state_anchor hd (T.qBound (n+1)).1 (T.yPeriod (n+1))
      (T.L (n+1)) (T.L (n+2)) (T.cell (n+1)) (T.cell (n+2))
    have hp:(criticalIter d c)^[T.p (n+1)] ((criticalIter d c)^[0] (T.cell (n+2)).y)=
        (criticalIter d c)^[0] (T.cell (n+2)).y:=hPer.periodic.2
    obtain ⟨hP,hStep,_⟩:=actual_high_arm_forward_family hd hc (T.p_pos (n+1)) hp hδ (A₀:=0) (hA n) (S.terminal n).base.proper
    exact ⟨by simpa only[mul_zero] using! hP,hStep⟩
  refine ⟨?_,?_⟩
  · intro n k hk
    have h:= (hall n).1 (k+1) ⟨by omega,by omega⟩
    simpa only[actualStableTrueE,actualSideStart,actualSideMark,Nat.add_sub_cancel] using h
  · intro n k hk
    exact (hall n).2 (k+1) (by omega) hk

theorem actual_stable_true_E_common_angle
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    {δ:ℝ}(hδ:0<δ)(hp:∀n,Ta.p n=Tb.p n)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n)):
    ∀n k,k<Ta.p (n+1)→
      LandedPath (finitePostcritical d a (Ta.p (n+1)))ᶜ
        (actualSideStart hd a δ k) (actualSideMark d a k) (actualStableTrueE Sa δ Sa.seedAngle n k)∧
      LandedPath (finitePostcritical d b (Ta.p (n+1)))ᶜ
        (actualSideStart hd b δ k) (actualSideMark d b k) (actualStableTrueE Sb δ Sa.seedAngle n k):=by
  have hB:∀n,Sa.seedAngle n∈landingAngles d hd b (Tb.cell (n+2)).y:=by
    intro n
    change Tendsto (GeneralMultibrot.DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Sa.seedAngle n))) _ _
    rw[hPhase]
    exact Sb.seedLand n
  have hA:=actual_stable_true_E_safety Sa hδ Sa.seedAngle Sa.seedLand
  have hB':=actual_stable_true_E_safety Sb hδ Sa.seedAngle hB
  intro n k hk
  exact ⟨hA.1 n k hk,by rw[hp]; exact hB'.1 n k (by rwa[←hp])⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
