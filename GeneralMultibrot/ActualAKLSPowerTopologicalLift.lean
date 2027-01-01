/- Actual global lift of a homeomorphism across z↦z^d, uniquely
normalized on a true inner disk. The lift comes from the genuine
continuous logarithm of H(z)/z, not from a covering hypothesis
on H. -/
module
public import GeneralMultibrot.InvariantAccessLogOrbit
public import GeneralMultibrot.TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualAKLSPowerTopologicalLift
set_option maxHeartbeats 3000000

theorem actual_power_homeomorph_lift {d:ℕ}(hd:0 < d)
    {H:ℂ→ℂ}(hH:IsHomeomorph H){r:ℝ}(hr:0 < r)
    (hId:∀z∈ball (0:ℂ) r,H z=z):
    ∃J:ℂ→ℂ,IsHomeomorph J∧(∀w:ℂ,(J w)^d=H (w^d))∧
      (∀w:ℂ,‖w‖^d < r→J w=w)∧
      (∀w ζ:ℂ,ζ^d=1→J (w*ζ)=J w*ζ):=by
  let Q:ℂ→ℂ:=fun z=>if z=0 then 1 else H z/z
  have hH0:H 0=0:=hId 0 (mem_ball_self hr)
  have hQ1(z:ℂ)(hz:z∈ball (0:ℂ) r):Q z=1:=by
    by_cases hz0:z=0
    · simp [Q,hz0]
    · simp [Q,hz0,hId z hz]
  have hQ0:Q 0=1:=hQ1 0 (mem_ball_self hr)
  have hQne(z:ℂ):Q z ≠ 0:=by
    by_cases hz:z=0
    · simp [Q,hz]
    · have hHz:H z ≠ 0:=fun h=>hz (hH.injective (h.trans hH0.symm))
      simpa [Q,hz] using div_ne_zero hHz hz
  have hQc:Continuous Q:=by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz:z=0
    · subst z
      exact continuousAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ball_mem_nhds 0 hr) (fun w hw=>hQ1 w hw))
    · have hNear:Q=ᶠ[𝓝 z] (fun w=>H w/w):=by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show z∈({0}:Set ℂ)ᶜ from hz)] with w hw
        exact if_neg hw
      exact (hH.continuous.continuousAt.div continuousAt_id hz).congr_of_eventuallyEq hNear
  have hsc:IsSimplyConnected (univ:Set ℂ):=
    (convex_univ (𝕜:=ℝ) (E:=ℂ)).isSimplyConnected ⟨0,mem_univ _⟩
  obtain ⟨L,hLd,hExp⟩:=Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hQc.continuousOn
    (by rintro ⟨z,_,he⟩;exact hQne z he)
  have hL:Continuous L:=continuousOn_univ.mp hLd
  have hExp'(z:ℂ):exp (L z)=Q z:=hExp (mem_univ z)
  let l:ℂ→ℂ:=fun z=>L z-L 0
  have hl:Continuous l:=hL.sub continuous_const
  have hlExp(z:ℂ):exp (l z)=Q z:=by
    rw [show l z=L z-L 0 from rfl,exp_sub,hExp',hExp',hQ0,div_one]
  have hl0:l 0=0:=by simp [l]
  have hlId(z:ℂ)(hz:z∈ball (0:ℂ) r):l z=0:=by
    have hOne(w:ℂ)(hw:w∈ball (0:ℂ) r):exp (l w)=1:=(hlExp w).trans (hQ1 w hw)
    exact (exp_fiber_const (convex_ball _ _).isPreconnected hl.continuousOn hOne hz (mem_ball_self hr)).trans hl0
  let J:ℂ→ℂ:=fun w=>w*exp (l (w^d)/(d:ℂ))
  have hJc:Continuous J:=continuous_id.mul
    (continuous_exp.comp ((hl.comp (continuous_id.pow d)).div_const (d:ℂ)))
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  have hJ0:J 0=0:=by simp [J]
  have hPow(w:ℂ):(J w)^d=H (w^d):=by
    change (w*exp (l (w^d)/(d:ℂ)))^d=_
    rw [mul_pow,←exp_nat_mul,show (d:ℂ)*(l (w^d)/(d:ℂ))=l (w^d) by field_simp,hlExp]
    by_cases hw:w=0
    · rw [hw,zero_pow hd.ne',hH0,zero_mul]
    · have hw':w^d ≠ 0:=pow_ne_zero d hw
      rw [show Q (w^d)=H (w^d)/w^d from if_neg hw',mul_div_cancel₀ _ hw']
  have hJId(w:ℂ)(hw:‖w‖^d < r):J w=w:=by
    have hw':w^d∈ball (0:ℂ) r:=by rw [mem_ball_zero_iff,norm_pow];exact hw
    simp [J,hlId _ hw']
  have hEquiv(w ζ:ℂ)(hζ:ζ^d=1):J (w*ζ)=J w*ζ:=by
    dsimp [J];rw [mul_pow,hζ,mul_one];ring
  have hJi:Injective J:=by
    intro w v heq
    have hE:w^d=v^d:=hH.injective ((hPow w).symm.trans ((congrArg (fun z:ℂ=>z^d) heq).trans (hPow v)))
    change w*exp (l (w^d)/(d:ℂ))=v*exp (l (v^d)/(d:ℂ)) at heq
    rw [hE] at heq
    exact mul_right_cancel₀ (exp_ne_zero _) heq
  have hJs:Surjective J:=by
    intro v
    by_cases hv:v=0
    · subst v
      exact ⟨0,hJ0⟩
    · obtain ⟨y,hy⟩:=hH.surjective (v^d)
      obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq y hd
      have hRoot:(J w)^d=v^d:=by rw [hPow,hw,hy]
      have hJw:J w ≠ 0:=by
        intro h
        rw [h,zero_pow hd.ne'] at hRoot
        exact pow_ne_zero d hv hRoot.symm
      let ζ:=v/J w
      have hζ:ζ^d=1:=by dsimp [ζ];rw [div_pow,hRoot,div_self (pow_ne_zero d hv)]
      refine ⟨w*ζ,?_⟩
      rw [hEquiv w ζ hζ]
      change J w*(v/J w)=v
      exact mul_div_cancel₀ _ hJw
  have hJo:IsOpenMap J:=fun U hU=>hU.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ) hJc.continuousOn hJi.injOn rfl
  exact ⟨J,⟨hJc,hJo,hJi,hJs⟩,hPow,hJId,hEquiv⟩

end GeneralMultibrot.ActualAKLSPowerTopologicalLift
