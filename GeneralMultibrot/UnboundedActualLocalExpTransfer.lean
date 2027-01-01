/- Actual local parent-child transfer with explicit exponential branch
identity. No assumption on prior denominator magnitude and no global
inverse-chart swallowing claim. -/
module
public import GeneralMultibrot.UnboundedParentChildStrip
public import GeneralMultibrot.UnboundedMovingSuccessorLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedMovingSuccessorLog
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.UnboundedGlobalCollar
open GeneralMultibrot.UnboundedParentLocalInverse GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedSatelliteChildChart
namespace GeneralMultibrot.UnboundedActualLocalExpTransfer
set_option maxHeartbeats 1800000
theorem actual_uniform_satellite_local_exp_transfer {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) :
    ∃ e D s η C : ℝ,0<e ∧ 0<D ∧ 0<s ∧ 0<η ∧ 0<C ∧
      ∀ p k : ℕ,2≤k →∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k) →
      ∀ (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild),
      ∀ (FPar FChild : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn FChild (closedBall (0:ℂ) 1) → EqOn FChild AChild.ψ (ball 0 1) →
      ∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ∃ Ψ P I Z : ℂ→ℂ,Ψ ζ=FPar ζ ∧ P 1=FChild 1 ∧
        AnalyticOnNhd ℂ Ψ (ball 0 (1+e))∧EqOn Ψ APar.ψ (ball 0 1)∧
        (∀ w∈ball (0:ℂ) (1+e),‖Ψ w-APar.ψ 0‖≤D*‖deriv APar.ψ 0‖)∧
        AnalyticOnNhd ℂ P (ball 1 η)∧
        EqOn (fun w:ℂ=>P (w^(d-1))) AChild.ψ (ball 1 s∩ball 0 1)∧
        AnalyticOnNhd ℂ Z (ball 1 η) ∧ Z 1=0 ∧ deriv Z 1= -1 ∧
        (∀ μ∈ball (1:ℂ) η,
          Ψ (I (P μ))=P μ ∧
          Z μ=((d-1:ℕ):ℂ)*(k:ℂ)^2*Complex.log (I (P μ)/ζ) ∧
          ‖Z μ‖≤C*‖μ-1‖ ∧
          (Z μ).re=((d-1:ℕ):ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖ ∧
          Complex.exp (Z μ/(((d-1:ℕ):ℂ)*(k:ℂ)^2))=I (P μ)/ζ) :=by
  have hm : 0<d-1 := by omega
  obtain ⟨ε,D,hε,hD,hGlobal⟩ := actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd hAnn
  let N := max 1 (4*D/ε)
  obtain ⟨δ,l0,hδ,hl0,hInv⟩ := uniform_attachment_local_inverse hm hε (le_max_left 1 (4*D/ε))
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let s := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs : 0<s := by dsimp [s];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  obtain ⟨η,C,hη,hC,hηt,hTransfer⟩ := uniform_parent_log_transfer_exp hm hδ hl hM ht
  refine ⟨ε,D,s,η,C,hε,hD,hs,hη,hC,?_⟩
  intro p k hk cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ζ hζ hξ hAttach
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    have hv := hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hv)
  obtain ⟨z,hz,hmz,_⟩ := boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hξ1
  have hμ : IsPrimitiveRoot (cycleMultiplier d (FPar ζ) z p) k := hmz.symm ▸ hξ
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨDer,hΨDiam,hΨZero⟩ := hGlobal p cPar hcPar APar
  have hΨζ : ζ∈ball (0:ℂ) (1+ε) := mem_ball_zero_iff.2 (hζ.trans_lt (by linarith))
  have hΨA := hΨ ζ hΨζ
  have hΨD0eq : deriv Ψ 0=deriv APar.ψ 0 := by
    have he : Ψ=ᶠ[𝓝 (0:ℂ)] APar.ψ := (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono hΨEq
    exact he.deriv_eq
  have hΨD0 : deriv Ψ 0≠0 := by rw [hΨD0eq];exact APar.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDb : ∀ w∈closedBall (0:ℂ) (1+ε/2),‖deriv Ψ w‖≤N*‖deriv Ψ 0‖ := by
    intro w hw
    rw [hΨD0eq]
    exact (hΨDer w (mem_closedBall_zero_iff.1 hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨hLow,I,hI,hI0,hIback,hIleft⟩ :=
    hInv Ψ hΨ hΨD0 hDb hΨZero k hk ζ hζ hξ
  have hΨdn : deriv Ψ ζ≠0 := fun h=>
    hξ1 (hΨZero ζ hΨζ h).1
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p k hk (FPar ζ) z hz hμ
    cChild hcChild AChild FChild hFChild hEqChild hAttach
  have hP1A := hP 1 (mem_ball_self hR)
  obtain ⟨hΨ0,hPRoot,hSat⟩ := actual_satellite_chart_deriv_relation hd hk hcPar hcChild APar AChild
    hFPar hEqPar hFChild hEqChild hζ hξ hAttach hΨA hε hs
    (hΨEq.mono inter_subset_right) hP1A hPEq
  let S := ‖deriv AChild.ψ 0‖
  have hS : 0<S := norm_pos_iff.2 (AChild.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hP_t : AnalyticOnNhd ℂ P (ball (1:ℂ) t) := hP.mono (ball_subset_ball (by linarith))
  have hLip : ∀ μ∈closedBall (1:ℂ) t,‖P μ-P 1‖≤M*S*‖μ-1‖ := fun μ hμ=>
    (hPSec μ hμ 1 (mem_closedBall_self ht.le)).2
  have hL : l*S≤‖deriv P 1‖ := (hPDer 1 (by simp;positivity)).1
  obtain ⟨Z,hZ,hZ0,hZd,hZB⟩ := hTransfer k hk ζ hζ Ψ P I S hS hΨA hΨdn
    (hP0.trans hΨ0.symm) hP_t hLip hL hSat hI hI0
    (fun a ha=>⟨(hIback a ha).1,(hIback a ha).2.2⟩) hIleft
  exact ⟨Ψ,P,I,Z,hΨ0,hPRoot,hΨ,hΨEq,hΨB,hP_t.mono (ball_subset_ball hηt),hPEq,hZ,hZ0,hZd,hZB⟩

end GeneralMultibrot.UnboundedActualLocalExpTransfer
