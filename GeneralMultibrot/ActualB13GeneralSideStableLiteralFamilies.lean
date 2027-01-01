/- Complete Side with the true stable E and the separate
literal Eaux. Their safety is independent of any finite
paired comparison F; the only metric class input is the
actual hLast just established from the retained native
fine/coarse blocks and stable terminal. -/
module
public import GeneralMultibrot.ActualB13LiteralCoarseSideLastActual
public import GeneralMultibrot.ActualB13LiteralEauxIndependentSafety
public import GeneralMultibrot.ActualB13StableTrueESideSafety
public import GeneralMultibrot.ActualB13CommonSideBounds
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_general_side_from_stable_literal_families
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (St:StableRankTerminalFamily V)
    (RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (St.seedAngle n))
    {l:ℕ}{r Λ Rsize Csize δ:ℝ}(BC:ActualSideCombinatorics T.p l b δ)
    (M:ActualSideMetrics hd c T.p l r Λ Rsize Csize δ)
    (hr:1<r)(hΛ:r≤Λ)
    (Ω:ℕ→ℝ→ℂ)
    (hΩ:∀i<T.p 0,FullPath ({z:ℂ|∀v<T.p 0,1≤‖M.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ i) ((M.χ 0 i).symm 1) (Ω i))
    (hShare:∀j k,k<T.p (l*(j+1)+1)→M.τ j k=M.τ j (k%T.p (l*(j+1))))
    (init:ℕ→ℝ→ℂ)
    (hInit:∀k<T.p 1,FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T 0 ⟨k%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩) (init k))
    (Atrue:ℕ→ℝ)(hAtrue:∀n,Atrue n∈landingAngles d hd c (T.cell (n+2)).y)
    (hLast:∀j k,k<T.p (l*j+1)→Lnd (finitePostcritical d c (T.p (l*j+1)))ᶜ
      (join (actualSideRecursiveOmega M Ω j k)
        (join (physicalChartRadial (M.χ j (k%T.p (l*j))) Λ)
          (join (M.σ j k) (fun t=>actualSideMark d c k+(((1-t)*M.ρ j k:ℝ):ℂ)))))
      (actualLiteralAllAccessEaux (δ:=δ) St R RT init (l*j) k)):
    ∃U:ActualGeneralSide hd c T.p l r Λ Rsize Csize δ,
      U.toActualSideMetrics=M∧
      U.E=(fun j k=>actualStableTrueE St δ Atrue (l*j) k)∧
      U.Eaux=(fun j k=>actualLiteralAllAccessEaux (δ:=δ) St R RT init (l*j) k)∧
      U.ω=actualSideRecursiveOmega M Ω∧ActualSharedTau U∧ActualRootSharedLow U:=by
  have hE:=actual_stable_true_E_safety St BC.δpos Atrue hAtrue
  have hAux:=actual_literal_Eaux_independent_safety St R RT BC.δpos init hInit
  exact actual_general_side_from_actual_metric_and_last BC M hc.1 hr hΛ Ω hΩ hShare
    (fun j k=>actualStableTrueE St δ Atrue (l*j) k)
    (fun j k=>actualLiteralAllAccessEaux (δ:=δ) St R RT init (l*j) k)
    (fun j k hk=>hE.2 (l*j) k hk) (fun j k hk=>hE.1 (l*j) k hk)
    (fun j k hk=>hAux (l*j) k hk) hLast

end GeneralMultibrot.ActualNormalizedFilledEnd
