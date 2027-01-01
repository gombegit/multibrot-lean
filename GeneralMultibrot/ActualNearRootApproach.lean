/- Actual near-root arm estimates through any approved degree.
The number of steps is logarithmic in the reciprocal analytic collar,
so the bound is polynomial in the parameter-dependent visit count. -/
module
public import GeneralMultibrot.ActualApproachLengthGrid
public import GeneralMultibrot.ActualNearRootArmStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedActualL41
open scoped Real unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

theorem actual_near_root_approach :
    ∃ K:ℝ,1≤K∧∃ E:ℕ,∀ {d N:ℕ}(hd:2≤d)(hN:0<N){Ψ:ℂ→ℂ}{ε h:ℝ}{ζ:ℂ}{r₀:ℝ}
      (F:ℝ→unitInterval→ℂ),0<ε → ε≤1/2 → 1/2≤r₀ → r₀≤1 →
      NearRootArm d hd Ψ ε N h ζ r₀ F→∀ℓ:ℝ,0≤ℓ→
      (NearRootArm.shortAt d N Ψ F r₀ ℓ→NearRootArm.shortAt d N Ψ F 1 (K*(1/ε)^E*(1+ℓ)))∧
      (NearRootArm.shortAt d N Ψ F 1 ℓ→NearRootArm.shortAt d N Ψ F r₀ (K*(1/ε)^E*(1+ℓ))):=by
  obtain ⟨C,hC,hStep⟩:=actual_near_root_arm_step
  obtain ⟨K,hK,E,hPoly⟩:=actual_approach_polynomial C hC
  refine ⟨K,hK,E,?_⟩
  intro d N hd hN Ψ ε h ζ r₀ F hε hε1 hr₀ hr₁ A ℓ hℓ
  exact hPoly ε r₀ hε hε1 hr₀ hr₁ (NearRootArm.shortAt d N Ψ F)
    (fun a l l' h hP=>hP.mono h) (hStep hd hN F hε hr₀ A) ℓ hℓ

/-- Actual uniform L4.1 removes the orbit-collision and escape hypotheses
in NearRootArm: only the physical continuous moving path remains.
The polynomial exponent and coefficient depend on d, never on period n. -/
theorem actual_L41_rotated_approach {d:ℕ}(hd:2≤d):
    ∃ K:ℝ,1≤K∧∃ E:ℕ,∀ (n:ℕ)(c:ℂ),c∈attractingPeriodLocus d n→
      ∀ (A:HyperbolicMultiplierChart d n c),
      ∃ Ψ:ℂ→ℂ,EqOn Ψ A.ψ (ball 0 1)∧ContinuousOn Ψ (closedBall 0 1)∧
      ∀ (ξ:ℂ),‖ξ‖=1→∀ (J N:ℕ),2≤J→0<N→N≤J*n→
      ∀ ζ:ℂ,(d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^N<ζ.re→
      ∀ r₀:ℝ,1/2≤r₀ → r₀≤1 → ∀ F:ℝ→unitInterval→ℂ,
        ContinuousOn (fun p:ℝ × unitInterval=>F p.1 p.2) (Icc r₀ 1 ×ˢ univ)→
        (∀ a∈Icc r₀ 1,F a 0=orbitPoint d (Ψ ((a:ℂ)*ξ)) 0 N)→
        (∀ a∈Icc r₀ 1,F a 1=logRay d hd (Ψ ((a:ℂ)*ξ)) ζ)→
        (∀ a∈Icc r₀ 1,∀t,F a t∉criticalPrefixSet d (Ψ ((a:ℂ)*ξ)) N)→
      ∀ℓ:ℝ,0≤ℓ→
        let φ:=fun μ:ℂ=>Ψ (μ*ξ)
        (NearRootArm.shortAt d N φ F r₀ ℓ→NearRootArm.shortAt d N φ F 1 (K*(J:ℝ)^E*(1+ℓ)))∧
        (NearRootArm.shortAt d N φ F 1 ℓ→NearRootArm.shortAt d N φ F r₀ (K*(J:ℝ)^E*(1+ℓ))):=by
  obtain ⟨ε,C,sigma,hε,hC,hsigma,hsigmaε,hL41⟩:=actual_uniform_l41 hd
  obtain ⟨K,hK,E,hApproach⟩:=actual_near_root_approach
  let sigma0:=min sigma (1/2)
  have hsigma0:0<sigma0:=lt_min hsigma (by norm_num)
  have hsigma01:sigma0≤1/2:=min_le_right _ _
  let B:=K*(1/sigma0)^E
  have hB:1≤B:=one_le_mul_of_one_le_of_one_le hK
    (one_le_pow₀ ((le_div_iff₀ hsigma0).2 (by linarith)))
  refine ⟨B,hB,2*E,?_⟩
  intro n c hc A
  obtain ⟨Ψ,hΨ,hEq,hSize,hDer,hGreen⟩:=hL41 n c hc A
  have hΨC : ContinuousOn Ψ (closedBall (0:ℂ) 1) := hΨ.continuousOn.mono (closedBall_subset_ball (by linarith [hε]))
  refine ⟨Ψ,hEq,hΨC,?_⟩
  intro ξ hξ J N hJ hN hNJ ζ hζ r₀ hr₀ hr₁ F hCont hStart hEnd hAvoid ℓ hℓ
  let η:=sigma0/(J:ℝ)^2
  have hJ0:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have hJ1:1≤(J:ℝ)^2:=by nlinarith [show (2:ℝ)≤J by exact_mod_cast hJ]
  have hη:0<η:=by positivity
  have hη1:η≤1/2:=(div_le_self hsigma0.le hJ1).trans hsigma01
  have hηsigma:η≤sigma/(J:ℝ)^2:=div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hηε:η≤ε:=(hηsigma.trans (div_le_self hsigma.le hJ1)).trans hsigmaε
  let φ:=fun μ:ℂ=>Ψ (μ*ξ)
  let h:ℝ:=(d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^N
  have hφ:DifferentiableOn ℂ φ (ball 0 (1+η)):=hΨ.differentiableOn.comp (by fun_prop)
    (fun μ hμ=>by rw [mem_ball_zero_iff,norm_mul,hξ,mul_one];exact (mem_ball_zero_iff.1 hμ).trans_le (by linarith))
  have hx (μ:ℂ)(hμ:μ≠0)(hμB:‖μ‖<1+η):
      ‖μ*ξ‖<1+sigma/(J:ℝ)^2 ∧ μ*ξ≠0:=by
    refine ⟨?_,mul_ne_zero hμ (norm_pos_iff.1 (by rw [hξ];norm_num))⟩
    rw [norm_mul,hξ,mul_one];exact hμB.trans_le (by linarith)
  have hArm:NearRootArm d hd φ η N h ζ r₀ F:=by
    refine ⟨hφ,?_,?_,hζ,hCont,hStart,hEnd,hAvoid⟩
    · intro μ hμ hμB
      exact ((hGreen J hJ _ (hx μ hμ hμB).1).2 (hx μ hμ hμB).2).mono (Iic_subset_Iic.2 hNJ)
    · intro μ hμ hμB
      dsimp [φ,h]
      rw [mul_div_cancel_right₀ _ (by positivity)]
      exact (hGreen J hJ _ (hx μ hμ hμB).1).1
  have hA:=hApproach hd hN F hη hη1 hr₀ hr₁ hArm ℓ hℓ
  have hNum:K*(1/η)^E*(1+ℓ)=B*(J:ℝ)^(2*E)*(1+ℓ):=by
    have h1:1/η=(1/sigma0)*(J:ℝ)^2:=by dsimp [η];field_simp
    rw [h1,mul_pow,pow_mul];dsimp [B];ring
  rwa [hNum] at hA

end GeneralMultibrot.ActualMotionQuasisymmetry
