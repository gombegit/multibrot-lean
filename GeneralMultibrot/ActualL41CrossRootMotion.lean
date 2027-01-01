/- Actual cross-root parameter disk motion from the genuine uniform
L4.1 collar. Every finite critical puncture and every high actual
external ray are moved by one genuine Słodkowski motion. -/
module
public import GeneralMultibrot.ActualOrbitHighRayMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.UnboundedActualL41
namespace GeneralMultibrot.ActualOrbitHighRayMotion
set_option maxHeartbeats 1500000

/-- A genuine degree-d parameter disk of radius proportional to 1/J²
around each actual boundary multiplier coordinate. No collision or
Green bound is postulated: the uniform actual collar furnishes both. -/
theorem actual_L41_cross_root_motion {d:ℕ}(hd:2≤d):
    ∃ ε σ:ℝ,0<ε∧0<σ∧σ≤ε∧∀ n:ℕ,∀ c:ℂ,c∈attractingPeriodLocus d n→
      ∀ A:HyperbolicMultiplierChart d n c,
      ∃ Ψ:ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε))∧EqOn Ψ A.ψ (ball 0 1)∧
      ∀(J N:ℕ),2≤J→N≤J*n→∀ w:ℂ,‖w‖=1→
      ∃ M:GeneralMultibrot.Slod.Motion,
        let R:ℝ:=min (σ/(2*(J:ℝ)^2)) (1/4)
        let h:ℝ:=(d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^N
        (∀ μ∈ball (0:ℂ) 1,∀ i≤N,
          M.H μ (orbitPoint d (Ψ w) 0 i)=orbitPoint d (Ψ (w+R*μ)) 0 i)∧
        ∀ μ∈ball (0:ℂ) 1,∀ ζ:ℂ,h<ζ.re→
          M.H μ (logRay d hd (Ψ w) ζ)=logRay d hd (Ψ (w+R*μ)) ζ:=by
  obtain ⟨ε,C,σ,hε,hC,hσ,hσε,h41⟩:=actual_uniform_l41 hd
  refine ⟨ε,σ,hε,hσ,hσε,?_⟩
  intro n c hc A
  obtain ⟨Ψ,hΨ,hEq,_,_,hGreen⟩:=h41 n c hc A
  refine ⟨Ψ,hΨ,hEq,?_⟩
  intro J N hJ hN w hw
  let R:ℝ:=min (σ/(2*(J:ℝ)^2)) (1/4)
  let h:ℝ:=(d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^N
  have hJ0:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have hR0:0<R:=lt_min (by positivity) (by norm_num)
  have hR1:R≤1/4:=min_le_right _ _
  have hR2:R≤σ/(2*(J:ℝ)^2):=min_le_left _ _
  have hR3:R≤σ/(J:ℝ)^2:=hR2.trans (by
    have hP:0<(J:ℝ)^2:=by positivity
    apply (div_le_div_iff₀ (by positivity) hP).2
    nlinarith)
  have hParam:∀ μ∈ball (0:ℂ) 1,‖w+(R:ℂ)*μ‖<1+σ/(J:ℝ)^2:=by
    intro μ hμ
    have hμ':‖μ‖<1:=mem_ball_zero_iff.1 hμ
    refine (norm_add_le _ _).trans_lt ?_
    rw [hw,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR0.le]
    have hh:=mul_lt_of_lt_one_right hR0 hμ'
    linarith
  have hNonzero:∀μ∈ball (0:ℂ) 1,w+(R:ℂ)*μ≠0:=by
    intro μ hμ he
    have hh:‖(R:ℂ)*μ‖=1:=by
      have hh:w= -((R:ℂ)*μ):=by linear_combination he
      rw [←norm_neg,←hh,hw]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR0.le] at hh
    have hμ':‖μ‖<1:=mem_ball_zero_iff.1 hμ
    nlinarith
  have hIn:MapsTo (fun μ:ℂ=>w+(R:ℂ)*μ) (ball 0 1) (ball 0 (1+ε)):=by
    intro μ hμ
    have hJ2:1≤(J:ℝ)^2:=by nlinarith [show (2:ℝ)≤J by exact_mod_cast hJ]
    have hε':σ/(J:ℝ)^2≤ε:=(div_le_self hσ.le hJ2).trans hσε
    exact mem_ball_zero_iff.2 ((hParam μ hμ).trans_le (by linarith))
  have hc':DifferentiableOn ℂ (fun μ:ℂ=>Ψ (w+(R:ℂ)*μ)) (ball 0 1):=
    hΨ.differentiableOn.comp (by fun_prop) hIn
  have hDist:∀μ∈ball (0:ℂ) 1,InjOn (fun i:ℕ=>orbitPoint d (Ψ (w+(R:ℂ)*μ)) 0 i) (Iic N):=by
    intro μ hμ
    exact ((hGreen J hJ _ (hParam μ hμ)).2 (hNonzero μ hμ)).mono (Iic_subset_Iic.2 hN)
  have hBelow:∀μ∈ball (0:ℂ) 1,greenPotential d (Ψ (w+(R:ℂ)*μ)) 0<h/(d:ℝ)^N:=by
    intro μ hμ
    dsimp [h]
    rw [mul_div_cancel_right₀ _ (by positivity)]
    exact (hGreen J hJ _ (hParam μ hμ)).1
  obtain ⟨M,hM,hRay⟩:=actual_orbit_high_ray_motion hd hc' N h hDist hBelow
  refine ⟨M,?_⟩
  dsimp
  simpa [R,h] using And.intro hM hRay

end GeneralMultibrot.ActualOrbitHighRayMotion
