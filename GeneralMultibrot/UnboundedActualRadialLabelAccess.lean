/- Every exact integer periodic-circle label has a genuine
continuous physical repelling branch on the actual radial path,
including its center. -/
module
public import GeneralMultibrot.UnboundedActualRadialNormalizedFamily
public import GeneralMultibrot.UnboundedActualFamilyAccessContinuity
public import GeneralMultibrot.UnboundedSiblingCircleTracking
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedSiblingMovingAccess UnboundedSiblingCircleTracking UnboundedSiblingCircleLift
open ActualDynamicalRayOrder
set_option maxHeartbeats 2000000

theorem Family.radial_label_access {k p q:ℕ} (hk:0<k) (hp:0<p) (hq:0<q)
    {H:Set ℂ}(F:Family (k+1) p H)
    (C:Ico (0:ℝ) 1→H) (hC:Continuous C) (θ:ℝ)
    (hμ:∀ s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (F.a (C s)) p=(s:ℝ)*phaseAngle θ):
    ∃ (η:Ico (0:ℝ) 1→ℂ) (T:Ico (0:ℝ) 1→Ico (0:ℝ) 1),
      Continuous η ∧ (∀ s,‖η s‖=1) ∧ (∀ s:Ico (0:ℝ) 1,0<(s:ℝ)→η s=F.u (C s)/‖F.u (C s)‖) ∧ Continuous T ∧ (∀ s,(T s:ℝ)=‖F.u (C s)‖) ∧
      (∀ s:Ico (0:ℝ) 1,∀ z∈closedBall (0:ℂ) 1,F.returnMap (C s) (η s*z)=η s*phaseAngle θ*
        UnboundedComplexTransfer.complexReturn (k+1) (‖F.u (C s)‖:ℂ) z) ∧
      ∀ j:ℤ,∃ D:Ico (0:ℝ) 1→Access,
        Continuous (fun s=>(D s).z) ∧
        ∀ s,(D s).b=η s*phaseAngle (markLift (d:=k+1) (q:=q) (by omega) hq θ (T s) j) ∧
          (D s).G=(F.returnMap (C s))^[q] ∧ (D s).ψ=(F.G (C s)).ψ ∧
          (D s).physical=(criticalIter (k+1) (C s:ℂ))^[p*q] ∧
          (D s).physical (D s).z=(D s).z ∧
          1<‖cycleMultiplier (k+1) (C s:ℂ) (D s).z (p*q)‖ ∧
          deriv (D s).G (D s).b=((D s).β:ℂ) ∧
          (D s).z∈closure (FatouComponentCover.fatouComponent (k+1) (C s) (C s)) ∧
          (D s).z∉FatouComponentCover.fatouComponent (k+1) (C s) (C s) := by
  have hd:2≤k+1:=by omega
  obtain ⟨η,hηC,hηN,hηEq,hNorm⟩:=F.radial_normalized_family hk C hC θ hμ
  let T:Ico (0:ℝ) 1→Ico (0:ℝ) 1:=fun s=>⟨‖F.u (C s)‖,norm_nonneg _, (F.data (C s)).1⟩
  have hT:Continuous T:=((F.u_continuous hd).comp hC).norm.subtype_mk _
  refine ⟨η,T,hηC,hηN,hηEq,hT,fun s=>rfl,hNorm,?_⟩
  intro j
  let x : Ico (0:ℝ) 1→ℝ:=fun s=>markLift hd hq θ (T s) j
  let b : Ico (0:ℝ) 1→ℂ:=fun s=>η s*phaseAngle (x s)
  have hXC:Continuous x:=(markLift_continuous hd hq θ j).comp hT
  have hPhaseC:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hbC:Continuous b:=hηC.mul (hPhaseC.comp hXC)
  have hbN(s:Ico (0:ℝ) 1):‖b s‖=1:=by dsimp [b];rw [norm_mul,hηN,norm_phaseAngle,mul_one]
  have hSingle(s:Ico (0:ℝ) 1)(y:ℝ):
      F.returnMap (C s) (η s*phaseAngle y)=η s*phaseAngle (liftReturn (k+1) θ (T s) y):=by
    rw [hNorm _ _ (mem_closedBall_zero_iff.2 (norm_phaseAngle y).le),
      liftReturn_phase θ (T s).2.1 (T s).2.2 (by omega)]
    dsimp [T]
    ring
  have hIter(s:Ico (0:ℝ) 1)(n:ℕ)(y:ℝ):
      (F.returnMap (C s))^[n] (η s*phaseAngle y)=η s*phaseAngle ((liftReturn (k+1) θ (T s))^[n] y):=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [iterate_succ_apply',ih,iterate_succ_apply',hSingle]
  have hFix(s:Ico (0:ℝ) 1):(F.returnMap (C s))^[q] (b s)=b s:=by
    have he:(liftReturn (k+1) θ (T s))^[q] (x s)=x s+j:=by
      have h:=markLift_eq hd hq θ (T s) j
      change (liftReturn (k+1) θ (T s))^[q] (x s)-x s=j at h
      linarith
    change (F.returnMap (C s))^[q] (η s*phaseAngle (x s))=_
    rw [hIter,he,phaseAngle_add_int]
  exact F.actual_continuous_internal_mark hd hp hq C hC b hbC hbN hFix

end GeneralMultibrot.CriticalValueBlaschkeMotion
