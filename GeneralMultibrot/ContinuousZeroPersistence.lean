module

public import GeneralMultibrot.MovingOrbitInverse
public import GeneralMultibrot.TauCeti.Analysis.Complex.ContinuousLog.Basic

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.ContinuousZeroPersistence

set_option maxHeartbeats 1000000

/-- A continuous perturbation of a nonzero power on a circle has a zero
in the larger disk. This is proved by a genuine continuous logarithm
obstruction, and does not assume that the perturbation is holomorphic. -/
theorem close_to_power_has_zero {G : ℂ→ℂ} {R r : ℝ} {k : ℕ}
    (hr : 0<r) (hrR : r<R) (hk : 0<k)
    (hG : ContinuousOn G (ball 0 R))
    (hclose : ∀ z∈sphere 0 r,‖G z-z^k‖<r^k) :
    ∃ z∈ball 0 R,G z=0 := by
  by_contra! hzero
  have hR : 0<R := hr.trans hrR
  let : ContractibleSpace (ball (0:ℂ) R) := (convex_ball 0 R).contractibleSpace ⟨0,mem_ball_self hR⟩
  have hsc : IsSimplyConnected (ball (0:ℂ) R) := inferInstanceAs (SimplyConnectedSpace (ball (0:ℂ) R))
  obtain ⟨L,hL,hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hG
    (show (0:ℂ)∉G '' ball 0 R from fun ⟨z,hz,he⟩=>hzero z hz he)
  let γ : ℝ→ℂ := fun t=>(r:ℂ)*Complex.exp ((t:ℂ)*(2*Real.pi*I))
  have hγc : Continuous γ := by fun_prop
  have hγr : ∀ t,‖γ t‖=r := by
    intro t
    dsimp [γ]
    rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le,norm_exp]
    simp
  have hγs : ∀ t,γ t∈sphere 0 r := by
    intro t
    rw [mem_sphere_zero_iff_norm]
    exact hγr t
  have hγB : ∀ t,γ t∈ball 0 R := fun t=>sphere_subset_ball hrR (hγs t)
  have hγ0 : ∀ t,γ t≠0 := fun t=>norm_pos_iff.1 (by rw [hγr]; exact hr)
  have hγ01 : γ 1=γ 0 := by dsimp [γ]; simp [Complex.exp_two_pi_mul_I]
  let U : ℝ→ℂ := fun t=>G (γ t)/(γ t)^k
  have hUc : Continuous U := (continuousOn_univ.mp
    ((hG.comp hγc.continuousOn (fun t _=>hγB t)).div
      (hγc.pow k).continuousOn (fun t _=>pow_ne_zero _ (hγ0 t))))
  have hUclose : ∀ t,‖U t-1‖<1 := by
    intro t
    have hv : (γ t)^k≠0 := pow_ne_zero _ (hγ0 t)
    dsimp [U]
    rw [div_sub_one hv,norm_div,norm_pow,hγr]
    exact (div_lt_one (pow_pos hr _)).2 (hclose (γ t) (hγs t))
  have hUre : ∀ t,0<(U t).re := by
    intro t
    have h := abs_re_le_norm (U t-1)
    rw [sub_re,one_re] at h
    linarith [neg_le_abs ((U t).re-1),hUclose t]
  have hUslit : ∀ t,U t∈slitPlane := fun t=>Or.inl (hUre t)
  have hLogU : Continuous (fun t=>Complex.log (U t)) :=
    continuousOn_univ.mp (hUc.continuousOn.clog fun t _=>hUslit t)
  let D : ℝ→ℂ := fun t=>L (γ t)-Complex.log (U t)-
    (k:ℂ)*((Real.log r:ℂ)+(t:ℂ)*(2*Real.pi*I))
  have hDc : Continuous D := (continuousOn_univ.mp (hL.comp hγc.continuousOn (fun t _=>hγB t))).sub hLogU |>.sub (by fun_prop)
  have hDexp : ∀ t,Complex.exp (D t)=1 := by
    intro t
    have hU0 : U t≠0 := slitPlane_ne_zero (hUslit t)
    dsimp [D]
    rw [exp_sub,exp_sub,show Complex.exp (L (γ t))=G (γ t) from hLe (hγB t),exp_log hU0,
      exp_nat_mul,exp_add,← ofReal_exp,Real.exp_log hr]
    change G (γ t)/U t/(γ t)^k=1
    dsimp [U]
    have hGp := hzero (γ t) (hγB t)
    have hγk : (γ t)^k≠0 := pow_ne_zero _ (hγ0 t)
    field_simp [hGp,hγk]
  have hpre : IsPreconnected (range D) := isPreconnected_range hDc
  have he := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpre
    (by rintro _ ⟨t,rfl⟩; exact hDexp t)
    (mem_range_self (f:=D) (0:ℝ)) (mem_range_self (f:=D) (1:ℝ))
  have hU01 : U 1=U 0 := by dsimp [U]; rw [hγ01]
  dsimp [D] at he
  rw [hγ01,hU01] at he
  have him := congrArg Complex.im he
  simp at him
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  nlinarith [Real.pi_pos,mul_pos hkR Real.pi_pos]

end GeneralMultibrot.ContinuousZeroPersistence
