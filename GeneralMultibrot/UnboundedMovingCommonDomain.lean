/- Common conformal punctured collar: actual marked multiplier
regularity and L4.1 are matched to the very same physical chart. -/
module
public import GeneralMultibrot.UnboundedMovingGoodMark
public import GeneralMultibrot.UnboundedMovingNavigation
public import GeneralMultibrot.UnboundedActualL41
public import GeneralMultibrot.UnboundedMovingActualSatFunction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedMovingNavigation
open GeneralMultibrot.UnboundedMovingActualSatFunction GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedActualL41 GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedMarkedMultiplierCover
namespace GeneralMultibrot.UnboundedMovingCommonDomain
set_option maxHeartbeats 1200000

theorem actual_uniform_moving_domain {d:ℕ}(hd:2≤d){e:ℝ}(he:0<e):
    ∃ e' σ:ℝ,∃ U:Set ℂ,0<e'∧e'≤e∧0<σ∧e'≤σ/4∧(1:ℂ)∉U∧
      MapsTo (fun w:ℂ=>w^(d-1)) (Om (d-1) e') U∧
      (∀n:ℕ,0<n→∀v∈exactMarkedLocus d n U,∀γ:ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1→
        (∀ᶠ t in 𝓝 v.1,orbitPoint d t (γ t) n=γ t)→deriv (fun t=>cycleMultiplier d t (γ t) n) v.1≠0)∧
      ∀n:ℕ,∀c:ℂ,c∈attractingPeriodLocus d n→∀(A:HyperbolicMultiplierChart d n c)(Ψ:ℂ→ℂ),
      AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+e))→EqOn Ψ A.ψ (ball 0 1)→
      ∀j:ℕ,2≤j→∀w∈ball (0:ℂ) (1+e'),‖w‖<1+σ/(j:ℝ)^2→
        greenPotential d (Ψ w) 0<(d:ℝ)^(-((j*n:ℕ):ℝ))∧
        (w≠0→InjOn (fun l:ℕ=>criticalOrbit d (Ψ w) l) (Iic (j*n))):=by
  obtain ⟨a,ha,hRegular⟩:=actual_uniform_full_multiplier_regular hd
  obtain ⟨ε,C,σ,hε,hC,hσ,hσε,hL41⟩:=actual_uniform_l41 hd
  let m:=d-1
  have hm:0<m:=by unfold m;omega
  have hCont:ContinuousAt (fun t:ℝ=>t^m) 1:=by fun_prop
  have hEvt:∀ᶠ t in 𝓝 (1:ℝ),t^m<1+a:=hCont.tendsto.eventually (Iio_mem_nhds (by simp;linarith : (1:ℝ)^m<1+a))
  obtain ⟨r,hr,hPow⟩:=Metric.mem_nhds_iff.1 hEvt
  let e':=min e (min (σ/4) r)
  have he':0<e':=by unfold e';positivity
  have he'e:e'≤e:=min_le_left _ _
  have he'σ:e'≤σ/4:=(min_le_right _ _).trans (min_le_left _ _)
  have he'r:e'≤r:=(min_le_right _ _).trans (min_le_right _ _)
  let U:Set ℂ:={μ|‖μ‖<1+a∧μ≠0∧μ≠1}
  refine ⟨e',σ,U,he',he'e,hσ,he'σ,by simp [U],?_,hRegular,?_⟩
  · intro w hw
    have hwN:‖w‖<1+e':=hw.1
    refine ⟨?_,pow_ne_zero _ hw.2.1,hw.2.2⟩
    rw [norm_pow]
    by_cases h:‖w‖≤1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans_lt (by linarith)
    · have ht:‖w‖∈ball (1:ℝ) r:=by
        rw [mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]
        linarith
      exact hPow ht
  · intro n c hc A Ψ hΨ hEq j hj w hw hwN
    obtain ⟨Ψ0,hΨ0,hEq0,_,_,h41⟩:=hL41 n c hc A
    have hEps:e'≤ε:=by linarith
    have hdom:ball (0:ℂ) (1+e')⊆ball 0 (1+ε):=ball_subset_ball (by linarith)
    have hdom':ball (0:ℂ) (1+e')⊆ball 0 (1+e):=ball_subset_ball (by linarith)
    have hLocal:Ψ=ᶠ[𝓝 (0:ℂ)] Ψ0:=(isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono
      (fun w hw=>(hEq hw).trans (hEq0 hw).symm)
    have hEqAll:EqOn Ψ Ψ0 (ball 0 (1+e')):=(hΨ.mono hdom').eqOn_of_preconnected_of_eventuallyEq
      (hΨ0.mono hdom) isPreconnected_ball (mem_ball_self (by linarith)) hLocal
    rw [hEqAll hw]
    exact h41 j hj w hwN

/-- Actual inverse old multiplier control on the same normalized chart,
with degree-only constant and no dependence on periods. -/
lemma actual_old_inverse_log_bound {d p k:ℕ}{e C:ℝ}{ζ:ℂ}{Ψ Z B:ℂ→ℂ}
    (hζ:‖ζ‖=1)(hk:0<k)(hM:MarkLog d p k e C ζ Ψ Z B)
    (hLarge:((d-1:ℕ):ℝ)*C≤(k:ℝ)^2){w:ℂ}(hw:w∈ball (0:ℂ) (1+e)):
    ‖(cycleMultiplier d (Ψ w) (B w) p)⁻¹-(ζ^(d-1))⁻¹‖≤(2*((d-1:ℕ):ℝ)*C)/(k:ℝ)^2:=by
  let X:ℂ:=((d-1:ℕ):ℂ)*Z w/(k:ℂ)^2
  have hX:‖X‖≤((d-1:ℕ):ℝ)*C/(k:ℝ)^2:=by
    unfold X;rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM.bound _ hw) (Nat.cast_nonneg (α:=ℝ) (d-1))) (by positivity)
  have hk0:0<(k:ℝ):=Nat.cast_pos.2 hk
  have hX1:‖-X‖≤1:=by rw [norm_neg];exact hX.trans ((div_le_one (sq_pos_of_pos hk0)).2 hLarge)
  have hEq: (cycleMultiplier d (Ψ w) (B w) p)⁻¹-(ζ^(d-1))⁻¹=
      (ζ^(d-1))⁻¹*(Complex.exp (-X)-1):=by
    rw [hM.multiplier _ hw]
    change (ζ^(d-1)*Complex.exp X)⁻¹-(ζ^(d-1))⁻¹=(ζ^(d-1))⁻¹*(Complex.exp (-X)-1)
    rw [mul_inv_rev,Complex.exp_neg];ring
  rw [hEq,norm_mul,norm_inv,norm_pow,hζ,one_pow,inv_one,one_mul]
  exact (Complex.norm_exp_sub_one_le hX1).trans (calc
    2*‖-X‖ = 2*‖X‖ := by rw [norm_neg]
    _ ≤ 2*(((d-1:ℕ):ℝ)*C/(k:ℝ)^2) := mul_le_mul_of_nonneg_left hX (by norm_num)
    _ = 2*((d-1:ℕ):ℝ)*C/(k:ℝ)^2 := by ring)

end GeneralMultibrot.UnboundedMovingCommonDomain
