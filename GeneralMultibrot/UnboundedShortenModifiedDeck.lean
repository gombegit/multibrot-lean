/- Actual residue-corrected inverse return with its opposite deck,
including the exact cancellation at every disk point. -/
module
public import GeneralMultibrot.UnboundedShortenSixPiece
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1800000

/-- For any integer residue, the physical inverse return modified
by that deck has the matching opposite deck on the previous level.
Its fixed point is the physical marked phase at a/(d-1). -/
theorem actual_modified_deck_return {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){i:ℕ}(hi:i<n)
    {Q A R:ℂ→ℂ}(hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H)(hAm:∀y∈H,‖A y‖<1)
    (hAe:∀y∈H,Q (A y)=G.H i (exp (-y)))
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hRe:∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u)
    (hRA:∀y∈H,R (A y)=A (y/(d:ℂ))) (a:ℤ):
    ∃ F V:ℂ→ℂ,DifferentiableOn ℂ F (ball 0 1)∧ MapsTo F (ball 0 1) (ball 0 1)∧
      DifferentiableOn ℂ V (ball 0 1)∧MapsTo V (ball 0 1) (ball 0 1)∧
      (∀u∈ball (0:ℂ) 1,Q (V u)=Q u)∧
      (∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (F u))=Q u)∧
      (∀u∈ball (0:ℂ) 1,F (V u)=R u)∧
      (∀y∈H,V (A y)=A (y+angleLog (-(a:ℝ))))∧
      let v:=A (angleLog ((a:ℝ)/((d-1:ℕ):ℝ)))
      F v=v ∧ ‖deriv F v‖<1:=by
  obtain ⟨T,hTd,hTm,hTe,_,hTA⟩:=actual_internal_deck G hQ hAc hAm hAe a
  obtain ⟨V,hVd,hVm,hVe,_,hVA⟩:=actual_internal_deck G hQ hAc hAm hAe (-a)
  have hVangle:∀y∈H,V (A y)=A (y+angleLog (-(a:ℝ))):=by
    intro y hy
    simpa using hVA y hy
  let F:=R∘T
  have hFd:DifferentiableOn ℂ F (ball 0 1):=hRd.comp hTd hTm
  have hFm:MapsTo F (ball 0 1) (ball 0 1):=hRm.comp hTm
  have h0:T (V (A 0))=A 0:=by
    have hL:0+angleLog (-(a:ℝ))∈H:=by simpa using angleLog_H (-(a:ℝ))
    rw [hVangle _ wire_zero,hTA _ hL]
    congr 1
    rw [zero_add,←angleLog_add,neg_add_cancel]
    simp [angleLog]
  have hTV:∀u∈ball (0:ℂ) 1,T (V u)=u:=by
    exact lift_eq (convex_ball (0:ℂ) 1).isPreconnected
      (hTd.continuousOn.comp hVd.continuousOn hVm) continuousOn_id
      (fun u hu=>hQ.inj_near (mem_ball_zero_iff.1 (hTm (hVm hu))))
      (fun u hu=>by
        change Q (T (V u))=Q u
        rw [hTe _ (mem_ball_zero_iff.1 (hVm hu)),hVe _ (mem_ball_zero_iff.1 hu)])
      (mem_ball_zero_iff.2 (hAm _ wire_zero)) h0
  have hFProj:∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (F u))=Q u:=by
    intro u hu
    change (criticalIter d c)^[n] (Q (R (T u)))=Q u
    rw [hRe _ (hTm hu),hTe _ (mem_ball_zero_iff.1 hu)]
  let α:ℝ:=(a:ℝ)/((d-1:ℕ):ℝ)
  let v:=A (angleLog α)
  have hv:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hAm _ (angleLog_H α))
  have hD:((d-1:ℕ):ℝ)≠0:=by exact_mod_cast (show d-1≠0 by omega)
  have hD':(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
  have hα:(d:ℝ)*α=α+a:=by
    dsimp [α]
    have he:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp [hD]
    rw [he]
    ring
  have hDiv:(angleLog α+angleLog (a:ℝ))/(d:ℂ)=angleLog α:=by
    rw [div_eq_iff hD',←angleLog_add,←hα,angleLog_nat_mul]
    ring
  have hSum:angleLog α+angleLog (a:ℝ)∈H:=by rw [←angleLog_add];exact angleLog_H _
  have hvFix:F v=v:=by
    change R (T (A (angleLog α)))=A (angleLog α)
    rw [hTA _ (angleLog_H α),hRA _ hSum,hDiv]
  have hEq:Q v=G.H i (GeneralMultibrot.ActualDynamicalRayOrder.phaseAngle α):=by
    dsimp [v];rw [hAe _ (angleLog_H _),exp_angleLog]
  have hJulia:Q v∈frontier (filledJuliaSet d c):=by
    rw [hEq]
    exact actual_phase_boundary_julia hd hc G hi (GeneralMultibrot.ActualDynamicalRayOrder.norm_phaseAngle _)
  exact ⟨F,V,hFd,hFm,hVd,hVm,fun u hu=>hVe _ (mem_ball_zero_iff.1 hu),hFProj,
    fun u hu=>by change R (T (V u))=R u;rw [hTV _ hu],hVangle,hvFix,
    actual_inverse_fixed_attracting hd hc hQ hFd hFm hFProj hv hvFix hJulia⟩

end GeneralMultibrot.UnboundedShorten
