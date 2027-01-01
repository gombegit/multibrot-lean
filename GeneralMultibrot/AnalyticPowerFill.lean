module

public import GeneralMultibrot.NonrecurrentRamification
public import GeneralMultibrot.UnboundedMarkedMultiplierCover

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.NonrecurrentRamification

namespace GeneralMultibrot.AnalyticPowerFill

set_option maxHeartbeats 1000000

/-- A true punctured power chart of an actual polynomial iterate fills
holomorphically across its missing root. Injectivity, the exact power
equation and the genuine local ramification bound follow.
The sole geometric input is the actual punctured chart; removable
singularity, nonzero derivative and local degree are not assumed. -/
theorem fill_actual_punctured_power {d n k : ℕ} (hd : 2 ≤ d) (hk : 0<k)
    {c a : ℂ} {R : ℝ} (hR : 0<R) {h : ℂ  →  ℂ}
    (hc : ContinuousOn h (ball (0:ℂ) 1 \ {0}))
    (hi : InjOn h (ball (0:ℂ) 1 \ {0}))
    (hexact : ∀ z ∈ ball (0:ℂ) 1 \ {0},orbitPoint d c (h z) n=a+(R:ℂ)*z^k)
    (havoid : ball a R \ {a} ⊆ (criticalValueSet d c n)ᶜ)
    (h0 : ∀ p : ℕ,0 < p  →  orbitPoint d c 0 p≠0) :
    ∃ H : ℂ  →  ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ InjOn H (ball 0 1) ∧
      EqOn H h (ball (0:ℂ) 1 \ {0}) ∧
      (∀ z ∈ ball (0:ℂ) 1,orbitPoint d c (H z) n=a+(R:ℂ)*z^k) ∧
      k ≤ d := by
  let U := ball (0:ℂ) 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have htarget : ∀ z ∈ U,a+(R:ℂ)*z^k ∈ ball a R \ {a} := by
    intro z hz
    have hnorm : ‖z‖<1 := mem_ball_zero_iff.1 hz.1
    have hz0 : z≠0 := hz.2
    have hnorm' : ‖z^k‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnorm hk.ne'
    refine ⟨?_ ,?_⟩
    · rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le]
      simpa using mul_lt_mul_of_pos_left hnorm' hR
    · intro he
      have heq : a+(R:ℂ)*z^k=a := he
      have he' : (R:ℂ)*z^k=0 := by linear_combination heq
      exact mul_ne_zero (by exact_mod_cast hR.ne') (pow_ne_zero _ hz0) he'
  have hdif : DifferentiableOn ℂ h U := by
    intro z hz
    have hF := hasDerivAt_orbitPoint d c (h z) n
    have hF' : cycleMultiplier d c (h z) n≠0 := by
      rw [← deriv_iterate_eq_cycleMultiplier]
      apply iterate_deriv_ne_zero hd c n
      change orbitPoint d c (h z) n ∉ criticalValueSet d c n
      rw [hexact z hz]
      exact havoid (htarget z hz)
    have hTar : HasDerivAt (fun w : ℂ=>a+(R:ℂ)*w^k) ((R:ℂ)*(k:ℂ)*z^(k-1)) z := by
      simpa [mul_assoc,add_comm] using (((hasDerivAt_pow k z).const_mul (R:ℂ)).const_add a)
    have he : (fun w=>orbitPoint d c (h w) n)=ᶠ[𝓝 z] (fun w=>a+(R:ℂ)*w^k) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hexact
    exact (HasDerivAt.of_comp_left (hc.continuousAt (hU.mem_nhds hz)) hF
      (hTar.congr_of_eventuallyEq he) hF' (Eventually.of_forall fun _=>rfl)).differentiableAt.differentiableWithinAt
  let M := max (2+‖c‖) (‖a‖+R)
  have hbd : BddAbove (norm ∘ h '' U) := by
    refine ⟨M,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change ‖h z‖≤M
    apply backward_bound hd (c:=c) (N:=n) (le_max_left _ _)
    change ‖orbitPoint d c (h z) n‖ ≤ M
    rw [hexact z hz]
    have he := mem_ball_iff_norm.1 (htarget z hz).1
    exact (norm_le_norm_sub_add _ a).trans (by dsimp [M]; linarith [le_max_right (2+‖c‖) (‖a‖+R)])
  let H := update h 0 (limUnder (𝓝[≠] (0:ℂ)) h)
  have hHol : DifferentiableOn ℂ H (ball 0 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ one_pos) hdif hbd
  have hHh : EqOn H h U := by
    intro z hz
    exact update_of_ne hz.2 _ _
  have hF0 : orbitPoint d c (H 0) n=a := by
    have hcomp : ContinuousAt (fun w=>orbitPoint d c (H w) n) (0:ℂ) :=
      (differentiable_iterate d c n _).continuousAt.comp (hHol.continuousOn.continuousAt (ball_mem_nhds _ one_pos))
    have hTar : Continuous (fun w : ℂ=>a+(R:ℂ)*w^k) := by fun_prop
    have he : (fun w=>orbitPoint d c (H w) n)=ᶠ[𝓝[≠] (0:ℂ)] (fun w=>a+(R:ℂ)*w^k) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos),self_mem_nhdsWithin] with z hz hzne
      rw [hHh ⟨hz,hzne⟩,hexact z ⟨hz,hzne⟩]
    have heq := tendsto_nhds_unique_of_eventuallyEq
      (hcomp.tendsto.mono_left nhdsWithin_le_nhds) (hTar.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
    simpa [zero_pow hk.ne'] using heq
  have hproj : ∀ z ∈ ball (0:ℂ) 1,orbitPoint d c (H z) n=a+(R:ℂ)*z^k := by
    intro z hz
    by_cases hz0 : z=0
    · simpa [hz0,zero_pow hk.ne'] using hF0
    · rw [hHh ⟨hz,hz0⟩]; exact hexact z ⟨hz,hz0⟩
  have hHinj : InjOn H (ball (0:ℂ) 1) := by
    intro z hz w hw he
    by_cases hz0 : z=0
    · subst z
      have h := hproj w hw
      rw [← he,hF0] at h
      have heq : (R:ℂ)*w^k=0 := by linear_combination -h
      exact (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hR.ne'))).symm
    · by_cases hw0 : w=0
      · subst w
        have h := hproj z hz
        rw [he,hF0] at h
        have heq : (R:ℂ)*z^k=0 := by linear_combination -h
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hR.ne'))
      · apply hi ⟨hz,hz0⟩ ⟨hw,hw0⟩
        simpa [hHh ⟨hz,hz0⟩,hHh ⟨hw,hw0⟩] using he
  have hder : deriv H 0≠0 :=
    GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hHol hHinj (mem_ball_self one_pos)
  have hHa := hHol.analyticAt (ball_mem_nhds (0:ℂ) one_pos)
  let F : ℂ  →  ℂ := fun w=>orbitPoint d c w n-a
  have hFa : AnalyticAt ℂ F (H 0) := ((differentiable_iterate d c n).analyticAt _).sub analyticAt_const
  have hOrd := hFa.analyticOrderAt_comp hHa
  rw [hHa.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hder,mul_one] at hOrd
  have hEqOrder : analyticOrderAt (F∘H) 0=(k:ℕ∞) := by
    have he : (F∘H)=ᶠ[𝓝 (0:ℂ)] (fun z:ℂ=>(R:ℂ)*z^k) := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
      dsimp [F]
      rw [hproj z hz,add_sub_cancel_left]
    rw [analyticOrderAt_congr he]
    change analyticOrderAt (fun z : ℂ=>(R:ℂ)*((id:ℂ → ℂ)^k) z) 0=(k:ℕ∞)
    rw [analyticOrderAt_fun_const_mul ((analyticAt_id (𝕜:=ℂ)).pow k) (R:ℂ),if_neg (by exact_mod_cast hR.ne')]
    change analyticOrderAt ((id:ℂ  →  ℂ)^k) 0=_
    simp [analyticOrderAt_pow analyticAt_id]
  have hFOrd : analyticOrderAt F (H 0)=(k:ℕ∞) := hOrd.symm.trans hEqOrder
  have hactual := actual_iterate_order_of_nonrecurrent_critical hd h0 (H 0) n
  rw [hF0] at hactual
  change analyticOrderAt F (H 0)=_ at hactual
  rw [hFOrd] at hactual
  have hkD : k ≤ d := by
    split at hactual
    · have he : k=d := by exact_mod_cast hactual
      omega
    · have he : k=1 := by exact_mod_cast hactual
      omega
  exact ⟨H,hHol,hHinj,hHh,hproj,hkD⟩

end GeneralMultibrot.AnalyticPowerFill
