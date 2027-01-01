/- The chosen actual next-child access may be prescribed, rather
than following whichever outer ring label a prechosen ray happens
to yield. Lift its genuine physical landing angle to the actual
zero-phase divider; no injectivity of the full polynomial needed. -/
module
public import GeneralMultibrot.ActualB13CrossNativeGermBoundPrescribedLabel
public import GeneralMultibrot.ActualNarrowPhysicalChain
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualLandingLiftSurjective
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_choose_angle_for_native_child_label
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)
    (i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1))):
    ∃ϑ:ℝ,ϑ∈landingAngles d hd c (T.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^((T.child n i j).val)*ϑ)=
      phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u):=by
  let M:=(V.full (n+1) (T.child n i j)).data.outer
  let e:=(T.child n i j).val
  let a:=(T.cell (n+2)).y
  have hLand:=M.hΘ u
  obtain ⟨v,hv,hvp,hvLand⟩:=actual_landing_lift_surjective hd hc.1
    (norm_phaseAngle (M.Θ u)) hLand
    (show (criticalIter d c)^[e] a=(criticalIter d c)^[e] a from rfl)
  obtain ⟨ϑ,hϑ⟩:=exists_real_angle hv
  refine ⟨ϑ,?_,?_⟩
  · change Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ϑ)) (𝓝[>]0) (𝓝 a)
    rw[hϑ];exact hvLand
  · change phaseAngle ((d:ℝ)^e*ϑ)=phaseAngle (M.Θ u)
    rw[show (d:ℝ)^e=(d^e:ℕ) by norm_cast,phaseAngle_pow,hϑ]
    exact hvp


theorem actual_retained_angle_matches_prescribed_native_label
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}
    {X:RetainedB8Cross V Hlink C' Cx}{n:ℕ}{ϑ Emax:ℝ}
    (R:RetainedActualB10PinTuple X n ϑ Emax)
    (i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1)))
    (hTarget:phaseAngle ((d:ℝ)^((T.child n i j).val)*ϑ)=
      phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u)):
    phaseAngle ((d:ℝ)^((T.child n i j).val)*R.α)=
      phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u):=by
  let e:=(T.child n i j).val
  rw[show (d:ℝ)^((T.child n i j).val)=(d^e:ℕ) by norm_cast,phaseAngle_pow,R.phase]
  rw[←phaseAngle_pow,show ((d^e:ℕ):ℝ)=(d:ℝ)^((T.child n i j).val) by norm_cast]
  exact hTarget

end GeneralMultibrot.ActualNormalizedFilledEnd
