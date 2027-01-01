/- Genuine marked local multiplier chart for the sibling. The degree d>2
central ramification is kept: the chart outside the marked root cap uses
a selected (d-1)-st root in the global normalized conformal collar. -/
module
public import GeneralMultibrot.UnboundedActualL41
public import GeneralMultibrot.UnboundedRootUnconditional
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSibling21
set_option maxHeartbeats 1800000

theorem actual_physical_sibling_chart {d:ℕ}(hd:2≤d):
    ∃ ε η B:ℝ,0<ε∧0<η∧η≤1/2∧0<B∧
      ∀ p q:ℕ,2≤q→∀ c0 z:ℂ,ExactPeriodicPoint d c0 z p→
      IsPrimitiveRoot (cycleMultiplier d c0 z p) q→
      ∀ c:ℂ,c∈attractingPeriodLocus d (p*q)→
      ∀ A:HyperbolicMultiplierChart d (p*q) c,∀ F:ℂ→ℂ,
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→F 1=c0→
      ∃ ψ:ℂ→ℂ,AnalyticOnNhd ℂ ψ (ball 1 η)∧ψ 0=A.ψ 0∧ψ 1=c0∧
        (∀ μ∈ball (0:ℂ) (1+ε),‖ψ μ-c0‖≤B*‖deriv A.ψ 0‖)∧
        (∀ μ∈ball (1:ℂ) η, μ≠1→∃ z':ℂ,ExactPeriodicPoint d (ψ μ) z' (p*q)∧
          cycleMultiplier d (ψ μ) z' (p*q)=μ)∧
        (∃ s:ℝ,0<s∧EqOn (fun w:ℂ=>ψ (w^(d-1))) A.ψ (ball 1 s∩ball 0 1)) := by
  classical
  obtain ⟨ε,C,σ,hε,hC,hσ,hσε,hGlobal⟩:=UnboundedActualL41.actual_uniform_l41 hd
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩:=UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let η:=min t (1/2:ℝ)
  let B:=max (M*η) (2*C)
  have hη:0<η:=lt_min ht (by norm_num)
  have hηt:η≤t:=min_le_left _ _
  have hηh:η≤1/2:=min_le_right _ _
  have hηR:η≤R:=by linarith
  have hB:0<B:=(mul_pos (by norm_num) hC).trans_le (le_max_right _ _)
  have hm:0<d-1:=by omega
  have hm0:((d-1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.2 hm.ne'
  refine ⟨ε,η,B,hε,hη,hηh,hB,?_⟩
  intro p q hq c0 z hz hPrim c hc A F hF hFE hF1
  obtain ⟨P,hP,hP1,hPEq,hMarks,hDer,hSec,hInj⟩:=hRoot p q hq c0 z hz hPrim c hc A F hF hFE hF1
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨDer,hΨOther⟩:=hGlobal _ _ hc A
  have hΨF:=UnboundedActualL41.chart_eq_closed_disk A hε hΨ hΨEq hF hFE
  have hΨroot:Ψ 1=c0:=(hΨF (mem_closedBall_zero_iff.2 (by simp))).trans hF1
  let ψ:=fun μ:ℂ=>if μ∈ball (1:ℂ) η then P μ else Ψ (μ^(((d-1:ℕ):ℂ)⁻¹))
  have hEq:EqOn ψ P (ball (1:ℂ) η):=by intro μ hμ; exact if_pos hμ
  have h0: (0:ℂ)∉ball (1:ℂ) η:=by
    intro h;have hN:=mem_ball_iff_norm.1 h;norm_num at hN;linarith
  have hw0:(0:ℂ)^(((d-1:ℕ):ℂ)⁻¹)=0:=Complex.zero_cpow (inv_ne_zero hm0)
  have hB1:‖Ψ 1-A.ψ 0‖≤C*‖deriv A.ψ 0‖:=hΨB 1 (mem_ball_zero_iff.2 (by simp;linarith))
  refine ⟨ψ,?_,?_,(hEq (mem_ball_self hη)).trans hP1,?_,?_,?_⟩
  · exact (hP.mono (ball_subset_ball hηR)).congr isOpen_ball hEq.symm
  · simp only [ψ,if_neg h0,hw0]
    exact hΨEq (mem_ball_self one_pos)
  · intro μ hμ
    by_cases hCap:μ∈ball (1:ℂ) η
    · have h1:μ∈closedBall (1:ℂ) t:=ball_subset_closedBall (ball_subset_ball hηt hCap)
      have h2:(1:ℂ)∈closedBall (1:ℂ) t:=mem_closedBall_self ht.le
      have hSec':= (hSec μ h1 1 h2).2
      rw [hP1] at hSec'
      rw [hEq hCap]
      have hv:‖μ-1‖≤η:=(mem_ball_iff_norm.1 hCap).le
      calc
        _≤M*‖deriv A.ψ 0‖*‖μ-1‖:=hSec'
        _≤M*η*‖deriv A.ψ 0‖:=by
          rw [mul_right_comm];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hM.le) (norm_nonneg _)
        _≤B*‖deriv A.ψ 0‖:=mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · let w:=μ^(((d-1:ℕ):ℂ)⁻¹)
      have hwp:w^(d-1)=μ:=Complex.cpow_nat_inv_pow μ hm.ne'
      have hwn:‖w‖<1+ε:=by
        by_contra! hbad
        have hOne:1≤‖w‖:=by linarith
        have hPow:‖w‖≤‖w‖^(d-1):=by
          calc
            ‖w‖=‖w‖^1:=by simp
            _≤‖w‖^(d-1):=pow_le_pow_right₀ hOne (by omega)
        rw [←norm_pow,hwp] at hPow
        exact (not_lt_of_ge (hbad.trans hPow)) (mem_ball_zero_iff.1 hμ)
      have hBw:=hΨB w (mem_ball_zero_iff.2 hwn)
      have hDiff:=norm_sub_le (Ψ w-A.ψ 0) (Ψ 1-A.ψ 0)
      rw [show Ψ w-A.ψ 0-(Ψ 1-A.ψ 0)=Ψ w-Ψ 1 by ring,hΨroot] at hDiff
      rw [show ψ μ=Ψ w from if_neg hCap]
      rw [hΨroot] at hB1
      exact (show ‖Ψ w-c0‖≤(2*C)*‖deriv A.ψ 0‖ by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro μ hμ hne
    rw [hEq hμ]
    exact hMarks μ (ball_subset_ball hηR hμ) hne
  · have hcont:ContinuousAt (fun w:ℂ=>w^(d-1)) 1:=by fun_prop
    have hEv:∀ᶠ w in 𝓝 (1:ℂ),w^(d-1)∈ball (1:ℂ) η:=by
      apply hcont.tendsto.eventually
      have hh : ∀ᶠ y in 𝓝 (1:ℂ), y ∈ ball (1:ℂ) η := ball_mem_nhds _ hη
      simpa only [one_pow] using hh
    obtain ⟨s₀,hs₀,hSmall⟩:=Metric.mem_nhds_iff.1 hEv
    let s:=min s₀ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))
    have hmR:0<((d-1:ℕ):ℝ):=Nat.cast_pos.2 hm
    have hs:0<s:=lt_min hs₀ (lt_min (by norm_num) (div_pos hR (by positivity)))
    refine ⟨s,hs,?_⟩
    intro w hw
    change ψ (w^(d-1))=A.ψ w
    rw [hEq (hSmall (ball_subset_ball (min_le_left _ _) hw.1))]
    exact hPEq ⟨ball_subset_ball (min_le_right _ _) hw.1,hw.2⟩

end GeneralMultibrot.ActualSibling21
