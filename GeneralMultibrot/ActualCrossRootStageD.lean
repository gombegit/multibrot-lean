/- True degree-general passage through a satellite root.
The analytic side is fully furnished by L4.1, actual marked motions,
and the logarithmic approach subdivision; only the actual geometric
moving path family is required in the statement. -/
module
public import GeneralMultibrot.ActualNearRootApproach
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualLogRayDepth
open scoped Real unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1700000

structure PhysicalRootArm (d:ℕ)(hd:2≤d)(Ψ:ℂ→ℂ)(ξ:ℂ)(N:ℕ)(ζ:ℂ)(r₀:ℝ)
    (F:ℝ→unitInterval→ℂ):Prop where
  joint:ContinuousOn (fun p:ℝ × unitInterval=>F p.1 p.2) (Icc r₀ 1 ×ˢ univ)
  start:∀ a∈Icc r₀ 1,F a 0=orbitPoint d (Ψ ((a:ℂ)*ξ)) 0 N
  finish:∀ a∈Icc r₀ 1,F a 1=logRay d hd (Ψ ((a:ℂ)*ξ)) ζ
  avoid:∀ a∈Icc r₀ 1,∀ t,F a t∉criticalPrefixSet d (Ψ ((a:ℂ)*ξ)) N

theorem actual_cross_root_stage_D {d:ℕ}(hd:2≤d):
    ∃ K:ℝ,1≤K∧∃ E:ℕ,∀ n n':ℕ,∀ c c':ℂ,
      c∈attractingPeriodLocus d n→c'∈attractingPeriodLocus d n'→
      ∀ (A:HyperbolicMultiplierChart d n c)(A':HyperbolicMultiplierChart d n' c'),
      ∃ Ψ Ψ':ℂ→ℂ,EqOn Ψ A.ψ (ball 0 1)∧EqOn Ψ' A'.ψ (ball 0 1)∧
      ContinuousOn Ψ (closedBall 0 1)∧ContinuousOn Ψ' (closedBall 0 1)∧
      ∀ ξ ξ':ℂ,‖ξ‖=1→‖ξ'‖=1→Ψ ξ=Ψ' ξ'→
      ∀ J N:ℕ,2≤J→0<N→N≤J*n→N≤J*n'→
      ∀ ζ:ℂ,(d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^N<ζ.re→
              (d:ℝ)^(-((J*n':ℕ):ℝ))*(d:ℝ)^N<ζ.re→
      ∀ r₀ r₁:ℝ,1/2≤r₀ → r₀≤1 → 1/2≤r₁ → r₁≤1 →
      ∀ (F G:ℝ→unitInterval→ℂ),PhysicalRootArm d hd Ψ ξ N ζ r₀ F→
        PhysicalRootArm d hd Ψ' ξ' N ζ r₁ G→F 1=G 1→
        ∀ ℓ:ℝ,0≤ℓ→
        NearRootArm.shortAt d N (fun μ=>Ψ (μ*ξ)) F r₀ ℓ→
        NearRootArm.shortAt d N (fun μ=>Ψ' (μ*ξ')) G r₁ (K*(J:ℝ)^E*(1+ℓ)):=by
  obtain ⟨K,hK,E,hA⟩:=actual_L41_rotated_approach hd
  refine ⟨2*K^2,by nlinarith,2*E,?_⟩
  intro n n' c c' hc hc' A A'
  obtain ⟨Ψ,hΨ,hΨC,hP⟩:=hA n c hc A
  obtain ⟨Ψ',hΨ',hΨC',hP'⟩:=hA n' c' hc' A'
  refine ⟨Ψ,Ψ',hΨ,hΨ',hΨC,hΨC',?_⟩
  intro ξ ξ' hξ hξ' hRoot J N hJ hN hNJ hNJ' ζ hζ hζ' r₀ r₁ hr₀ hr₀1 hr₁ hr₁1 F G B D hFG ℓ hℓ hStart
  let T:=K*(J:ℝ)^E
  have hJ1:1≤(J:ℝ):=by exact_mod_cast (show 1≤J by omega)
  have hT:1≤T:=one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hJ1)
  have hLen:T*(1+ℓ)≥0:=by positivity
  have h1:NearRootArm.shortAt d N (fun μ=>Ψ (μ*ξ)) F 1 (T*(1+ℓ)):=
    (hP ξ hξ J N hJ hN hNJ ζ hζ r₀ hr₀ hr₀1 F B.joint B.start B.finish B.avoid ℓ hℓ).1 hStart
  have h2:NearRootArm.shortAt d N (fun μ=>Ψ' (μ*ξ')) G 1 (T*(1+ℓ)):=by
    unfold NearRootArm.shortAt at h1 ⊢
    simp only [Complex.ofReal_one,one_mul] at h1 ⊢
    rwa [hRoot,hFG] at h1
  have h3:= (hP' ξ' hξ' J N hJ hN hNJ' ζ hζ' r₁ hr₁ hr₁1 G D.joint D.start D.finish D.avoid _ hLen).2 h2
  have hNum:T*(1+T*(1+ℓ))≤(2*K^2)*(J:ℝ)^(2*E)*(1+ℓ):=by
    have hEq:(2*K^2)*(J:ℝ)^(2*E)*(1+ℓ)=2*T^2*(1+ℓ):=by rw [pow_mul];dsimp [T];ring
    rw [hEq]
    nlinarith [mul_nonneg (show 0≤T by linarith) (show 0≤T*(1+ℓ)-1 by nlinarith)]
  exact h3.mono hNum

end GeneralMultibrot.ActualMotionQuasisymmetry
