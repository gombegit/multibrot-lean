/- Actual logarithmic Böttcher motion normalized by the true critical
return quotient. The only dynamical estimate input is the explicitly
quantified L4.1 bound, not a parameter or Julia diameter estimate. -/
module
public import GeneralMultibrot.UnboundedCenterVRadius
public import GeneralMultibrot.UnboundedDelaySchottky
public import GeneralMultibrot.ActualLogRayAnalytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCenterVRadius GeneralMultibrot.UnboundedDelaySchottky
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.UnboundedDelayMotionCompare
set_option maxHeartbeats 2200000

/-- The removable quotient is nowhere zero on the L4.1 collar.
At its central value this is the true radius identity, not a
nonvanishing hypothesis. -/
lemma actual_V_nonzero {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈attractingPeriodLocus d n)
    (A:HyperbolicMultiplierChart d n c) {ψ:ℂ→ℂ} (hEq:EqOn ψ A.ψ (ball (0:ℂ) 1))
    {σ:ℝ} (hσ:0<σ) (h41:∀ w:ℂ,‖w‖<1+σ/4→w≠0→
      InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (2*n))):
    ∀ w∈ball (0:ℂ) (1+σ/4),V d n ψ w≠0:=by
  have hψ0:ψ 0=A.center:=(hEq (mem_ball_self one_pos)).trans A.ψ_zero
  have hc0:IsCenter d (ψ 0) n:=by rw [hψ0];exact A.center_exact
  intro w hw
  by_cases h:w=0
  · subst w
    have e:V d n ψ 0=V d n A.ψ 0:=by
      simp only [V,dslope_same]
      have he:(fun z:ℂ=>criticalOrbit d (ψ z) n)=ᶠ[𝓝 (0:ℂ)] (fun z:ℂ=>criticalOrbit d (A.ψ z) n):=
        (isOpen_ball.eventually_mem (mem_ball_self (x:=(0:ℂ)) one_pos)).mono
          (fun z hz=>congrArg (fun c=>criticalOrbit d c n) (hEq hz))
      exact he.deriv_eq
    obtain ⟨G⟩:=actual_marked_phase_family hd A.center_exact
    have hScale:=actual_center_V_radius_power hd hc A G
    obtain ⟨C,hC⟩:=G.chart 0 (Nat.zero_le n)
    have hne:deriv (G.H 0) 0≠0:=by
      rw [hC]
      exact ProperExterior.deriv_ne_zero_of_injOn isOpen_ball C.holo C.bijInner.injOn (mem_ball_self one_pos)
    rw [e]
    intro h
    rw [h,norm_zero,zero_pow (by omega:d-1≠0),mul_zero] at hScale
    exact (pow_ne_zero _ (norm_ne_zero_iff.2 hne)) hScale.symm
  · rw [V_of_ne hc0 h]
    refine div_ne_zero ?_ h
    intro hz
    have hi:=h41 w (mem_ball_zero_iff.1 hw) h
    have hn:0<n:=A.center_exact.1
    have hN:n≤2*n:=by omega
    have he:n=0:=hi (show n∈Iic (2*n) from hN) (show (0:ℕ)∈Iic (2*n) from Nat.zero_le _) hz
    exact hn.ne' he

/-- The log-size comparison along the actual fixed Böttcher-height
motion, including the lower central scale. The factor is a uniform
polynomial of the visit count j. -/
theorem actual_motion_normalized_compare {d:ℕ} (hd:2≤d) {σ:ℝ} (hσ:0<σ) (hσ1:σ≤1/2):
    ∃ C:ℝ,∃ E:ℕ,1≤C∧
    ∀ (n:ℕ) (c:ℂ),c∈attractingPeriodLocus d n→∀ A:HyperbolicMultiplierChart d n c,
    ∀ ψ:ℂ→ℂ,AnalyticOnNhd ℂ ψ (ball (0:ℂ) (1+σ))→EqOn ψ A.ψ (ball 0 1)→
    (∀ j:ℕ,2≤j→∀ w:ℂ,‖w‖<1+σ/(j:ℝ)^2→
      greenPotential d (ψ w) 0<(d:ℝ)^(-((j*n:ℕ):ℝ))∧
      (w≠0→InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (j*n))))→
    ∀ j:ℕ,2≤j→∀ s:ℂ,(d:ℝ)^(-(((j-1)*n:ℕ):ℝ))≤s.re→
      let g:ℂ→ℂ:=fun ζ=>logRay d hd (ψ ζ) s/V d n ψ ζ
      1≤C*‖g 0‖∧∀ ζ:ℂ,‖ζ‖=1→
      U (g ζ)≤C*(j:ℝ)^E*U (g 0)∧U (g 0)≤C*(j:ℝ)^E*U (g ζ):=by
  obtain ⟨C,E,hC,hCmp⟩:=omitted_identity_collar
  have hσinv:1≤1/σ:=(one_le_div hσ).2 (by linarith)
  have hSf:1≤(1/σ)^E:=one_le_pow₀ hσinv
  refine ⟨C*(1/σ)^E,2*E,by nlinarith [mul_le_mul hC hSf zero_le_one (by linarith)],?_⟩
  intro n c hc A ψ hψ hEq h41 j hj s hs
  let δ:=σ/(j:ℝ)^2
  have hjR:(2:ℝ)≤j:=by exact_mod_cast hj
  have hδ:0<δ:=by dsimp [δ];positivity
  have hδ4:δ≤σ/4:=by dsimp [δ];gcongr;nlinarith
  have hδ8:δ≤1/8:=by linarith
  let Uδ:=ball (0:ℂ) (1+δ)
  let g:ℂ→ℂ:=fun ζ=>logRay d hd (ψ ζ) s/V d n ψ ζ
  have hψ0:ψ 0=A.center:=(hEq (mem_ball_self one_pos)).trans A.ψ_zero
  have hc0:IsCenter d (ψ 0) n:=by rw [hψ0];exact A.center_exact
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdn:1≤(d:ℝ)^n:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hG:∀ w∈Uδ,greenPotential d (ψ w) 0<s.re ∧ (d:ℝ)^n*greenPotential d (ψ w) 0<s.re:=by
    intro w hw
    have h:=h41 j hj w (mem_ball_zero_iff.1 hw)
    have he:(d:ℝ)^n*(d:ℝ)^(-((j*n:ℕ):ℝ))=(d:ℝ)^(-(((j-1)*n:ℕ):ℝ)):=by
      rw [←Real.rpow_natCast,←Real.rpow_add hdR]
      congr 1
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:1≤j)]
      push_cast;ring
    have hh:=(mul_lt_mul_of_pos_left h.1 (by positivity:(0:ℝ)<(d:ℝ)^n))
    rw [he] at hh
    exact ⟨(le_mul_of_one_le_left (greenPotential_nonneg d hd (ψ w) 0) hdn).trans_lt (hh.trans_le hs),hh.trans_le hs⟩
  have hV:∀ w∈Uδ,V d n ψ w≠0:=fun w hw=>actual_V_nonzero hd hc A hEq hσ
    (fun w hw hn=>(h41 2 (by norm_num) w (by norm_num at hw ⊢;exact hw)).2 hn) w
    (ball_subset_ball (by linarith) hw)
  have hsub:Uδ⊆ball (0:ℂ) (1+σ):=ball_subset_ball (by linarith)
  have hgd:DifferentiableOn ℂ g Uδ:=
    (logRay_differentiableOn hd isOpen_ball (hψ.differentiableOn.mono hsub) (differentiableOn_const _) (fun w hw=>(hG w hw).1)).div
      ((V_analytic hψ).differentiableOn.mono hsub) hV
  have hO:∀ w∈Uδ,g w≠0∧g w≠w:=by
    intro w hw
    have hGreen:=logRay_potential hd (hG w hw).1
    have h0:logRay d hd (ψ w) s≠0:=fun he=>by
      rw [he] at hGreen
      exact (hG w hw).1.ne hGreen
    refine ⟨div_ne_zero h0 (hV w hw),?_⟩
    intro he
    by_cases hw0:w=0
    · subst w;exact div_ne_zero h0 (hV 0 hw) he
    have hY:logRay d hd (ψ w) s=criticalOrbit d (ψ w) n:=by
      change logRay d hd (ψ w) s/V d n ψ w=w at he
      rw [div_eq_iff (hV w hw),V_of_ne hc0 hw0] at he
      exact he.trans (by field_simp [hw0])
    rw [hY,criticalOrbit,greenPotential_iterate d hd] at hGreen
    exact (hG w hw).2.ne hGreen
  have ⟨h0,h⟩:=hCmp δ hδ hδ8 g hgd hO
  have hFactor:(1/δ)^E=(1/σ)^E*(j:ℝ)^(2*E):=by
    dsimp [δ];rw [one_div_div,div_pow,pow_mul,one_div,inv_pow];ring
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSf (by linarith:0≤C)) (norm_nonneg _)),?_⟩
  intro ζ hζ
  obtain ⟨h1,h2⟩:=h ζ hζ
  rw [hFactor] at h1 h2
  exact ⟨h1.trans_eq (by ring),h2.trans_eq (by ring)⟩

end GeneralMultibrot.UnboundedDelayMotionCompare
