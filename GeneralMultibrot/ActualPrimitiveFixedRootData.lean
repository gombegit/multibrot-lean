/- Actual marked normalized principal straightening data with one
fixed exterior root. Independent of hyperbolic convergence and
of boundary Julia area. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedRootStraightening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveFixedRootStraightening
open GeneralMultibrot.ActualPrimitiveMovingExitInvariantFull
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.QCPowerInvariantHolomorphy
namespace GeneralMultibrot.ActualPrimitiveHyperbolicStraighteningContinuity
set_option maxHeartbeats 5000000
/-- The marked straightening witness provided by the exact same
fixed-root principal construction, with no independent label. -/
structure Data (d:ℕ)(H:ℂ≃ₜℂ)(A:Set ℂ)(ρ k:ℝ)(«λ» α:ℂ) where
  E : ℂ ≃ₜ ℂ
  S : ℂ ≃ₜ ℂ
  b:BeltramiCoeff
  c:ℂ
  princ:IsPrincipalSolution b E
  norm:b.normInf≤k
  bounded:∀z,‖b.μ z‖≤k
  tower:Tower (qcPower d H) A (exitRotation (qcPower d H))
    (exitInitial (qcPower d H) {z|ρ<‖z‖} k) b.μ
  support:∀z,ρ<‖z‖→b.μ z=0
  form:∀z,S z=α*(E z-E (H.symm 0))
  conjugate:∀z,S (qcPower d H z)=criticalIter d c (S z)
  parameter:c=α*(E 0-E (H.symm 0))
  preaffine:∀z,E (qcPower d H z)=«λ»*(E z-E (H.symm 0))^d+E 0

theorem actual_data_exists {d:ℕ}(hd:2≤d){H:ℂ≃ₜℂ}{bH:BeltramiCoeff}
    (hH:IsQCAnalytic H bH){A:Set ℂ}(hA:MeasurableSet A)
    {ρ k:ℝ}{«λ» α:ℂ}(hLam:«λ»≠0)(hAin:A⊆ball (0:ℂ) ρ)
    (hExit:∀z∉A,ρ<‖qcPower d H z‖)
    (hHol:∀z∈A,DifferentiableAt ℂ (qcPower d H) z)
    (hOut:∀z,ρ≤‖z‖→qcPower d H z=«λ»*z^d)
    (hk:0≤k)(hk1:k<1)(hBound:bH.normInf≤k)
    (hPow:α^(d-1)=«λ»)(hα:α≠0):Nonempty (Data d H A ρ k «λ» α):=by
  obtain ⟨E,S,b,c,_,hP,hN,hB,hT,_,hSupp,hForm,_,_,hConj,_,hC,hPre⟩:=
    actual_principal_straightening_fixed_root hd hH hA hLam hAin hExit hHol hOut
      hk hk1 hBound hPow hα
  exact ⟨⟨E,S,b,c,hP,hN,hB,hT,hSupp,hForm,hConj,hC,hPre⟩⟩

theorem actual_data_hybrid {d:ℕ}{H:ℂ≃ₜℂ}{A:Set ℂ}{ρ k:ℝ}{«λ» α:ℂ}
    (D:Data d H A ρ k «λ» α)(hα:α≠0):
    ∃β:BeltramiCoeff,IsQCAnalytic D.S β∧
      ∀ᵐ z:ℂ,(∀i:ℕ,(qcPower d H)^[i] z∈A)→DifferentiableAt ℂ D.S z:=by
  obtain ⟨γ,hγ⟩:=qc_affine hα (-α*D.E (H.symm 0))
  obtain ⟨β,hβ,hβB⟩:=actual_qc_comp_bound hγ D.princ.isQCAnalytic
  have hEq:(⇑D.S:ℂ→ℂ)=(fun w:ℂ=>α*w+(-α*D.E (H.symm 0)))∘D.E:=by
    funext z
    rw[D.form]
    simp only [Function.comp_apply]
    ring
  refine ⟨β,?_,?_⟩
  · rw[hEq]
    exact hβ
  filter_upwards[D.princ.isQCAnalytic.ae_differentiableAt,D.princ.isQCAnalytic.2.2] with z hz hwir hK
  have hE: DifferentiableAt ℂ D.E z:=by
    apply differentiableAt_complex_of_dzbar_zero hz
    change NoWanderingDomains.dzbar D.E z = 0
    rw[hwir,D.tower.stay _ hK,zero_mul]
  have hF:DifferentiableAt ℂ (fun w:ℂ=>α*(D.E w-D.E (H.symm 0))) z:=
    (hE.sub (differentiableAt_const (D.E (H.symm 0)))).const_mul α
  exact hF.congr_of_eventuallyEq (Eventually.of_forall D.form)

end GeneralMultibrot.ActualPrimitiveHyperbolicStraighteningContinuity
