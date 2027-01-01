module
public import GeneralMultibrot.ActualInvariantInternalAccess
public import GeneralMultibrot.CenterInternalFixedMarks

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ArcOrder GeneralMultibrot.ActualInvariantInternalAccess
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterUniformExpansion
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod

namespace GeneralMultibrot.CenterFixedMarkRayPeriod

set_option maxHeartbeats 2000000

/-- Every periodic physical boundary fixed point of an actual center
phase has an invariant radial access from its genuine marked chart. -/
theorem actual_center_fixed_mark_invariant_access {d p : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : IsCenter d c p) (j : ℕ) (hj : j<p)
    (hx : x∈phaseBoundaryFixed d p c j) :
    ∃ P : ℝ→ℂ, Continuous P ∧ (∀ s,P s≠x) ∧
      (∀ s,P s∈filledJuliaSet d c) ∧ Tendsto P atBot (𝓝 x) ∧
      ∀ s,orbitPoint d c (P s) p=P (s+Real.log d) := by
  obtain ⟨G⟩ := actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩ := G.chart j hj.le
  let U := phaseFatou d c j
  have hUo : IsOpen U := fatouComponent_isOpen d c _
  have hI : BijOn (G.H j) (ball 0 1) U := hC.symm ▸ C.bijInner
  have hD : BijOn (G.H j) (closedBall 0 1) (closure U) := hC.symm ▸ C.bijClosed
  obtain ⟨u,hu,hex⟩ := hD.surjOn hx.1.1
  have hu1 : ‖u‖=1 := by
    apply le_antisymm (mem_closedBall_zero_iff.1 hu)
    by_contra! h
    exact hx.1.2 (hUo.interior_eq.symm ▸ hex ▸ hI.mapsTo (mem_ball_zero_iff.2 h))
  have hud : u^d=u := by
    have hu' : u^d∈closedBall (0:ℂ) 1 := by rw [mem_closedBall_zero_iff,norm_pow,hu1,one_pow]
    have hR := actual_marked_phase_return hc.periodic.1 G j hj u hu
    have hxfix : (criticalIter d c)^[p] x=x := hx.2
    have he : G.H j (u^d)=G.H j u := by rw [←hR,hex,hxfix]
    exact hD.injOn hu' hu he
  let v : ℝ→ℂ := fun s=>(Real.exp (-Real.exp s):ℂ)*u
  have hvnorm (s : ℝ) : ‖v s‖=Real.exp (-Real.exp s) := by
    change ‖(Real.exp (-Real.exp s):ℂ)*u‖=_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hu1,mul_one]
  have hv (s : ℝ) : v s∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,hvnorm,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (Real.exp_pos _)
  have hvc : Continuous v := by dsimp [v]; fun_prop
  have hvEnd : Tendsto v atBot (𝓝 u) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp Real.tendsto_exp_atBot.neg)
    have h₁ : Tendsto (fun s : ℝ=>Real.exp (-Real.exp s)) atBot (𝓝 1) := by simpa only [Function.comp_def,neg_zero,Real.exp_zero] using h
    have h₂ := (Complex.continuous_ofReal.tendsto _).comp h₁
    simpa [v] using h₂.mul_const u
  let P := G.H j ∘ v
  have hCcont : ContinuousOn (G.H j) (closedBall 0 1) := hC.symm ▸ C.cont
  refine ⟨P,continuousOn_univ.1 (hCcont.comp hvc.continuousOn fun s _=>ball_subset_closedBall (hv s)),?_,?_,?_,?_⟩
  · intro s he
    have hh : v s=u := hD.injOn (ball_subset_closedBall (hv s)) hu (he.trans hex.symm)
    exact not_lt_of_ge (show 1≤‖u‖ by rw [hu1]) (hh ▸ mem_ball_zero_iff.1 (hv s))
  · intro s
    exact interior_subset (connectedComponentIn_subset _ _ (hI.mapsTo (hv s)))
  · have hEnd' : Tendsto v atBot (𝓝[closedBall (0:ℂ) 1] u) :=
      tendsto_nhdsWithin_iff.2 ⟨hvEnd,Eventually.of_forall fun s=>ball_subset_closedBall (hv s)⟩
    rw [←hex]
    exact Filter.Tendsto.comp (show Tendsto (G.H j) (𝓝[closedBall (0:ℂ) 1] u) (𝓝 (G.H j u)) from hCcont u hu) hEnd'
  · intro s
    change (criticalIter d c)^[p] (G.H j (v s))=G.H j (v (s+Real.log d))
    rw [actual_marked_phase_return hc.periodic.1 G j hj _ (ball_subset_closedBall (hv s))]
    congr 1
    simp only [v,mul_pow,hud,←Complex.ofReal_pow,←Real.exp_nat_mul,Real.exp_add,Real.exp_log (by positivity : 0<(d:ℝ))]
    congr 3
    ring

/-- At a genuine phase-fixed mark, every periodic external ray phase
is fixed by the full center period return, independently of a global
parameter local-connectivity assumption. -/
theorem actual_center_fixed_mark_ray_return {d p : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : IsCenter d c p) (j : ℕ) (hj : j<p)
    (hx : x∈phaseBoundaryFixed d p c j) {θ : ℝ}
    (hθ : θ∈landingAngles d hd c x) {r : ℕ} (hr : 0<r)
    (hperiod : IsPeriodicPt (fun u : ℂ=>u^(d^p)) r (phaseAngle θ)) :
    phaseAngle θ^(d^p)=phaseAngle θ := by
  obtain ⟨hFin,hPO,hMc⟩ := center_finite_interiority hd hc
  have hJ := landing_mem_boundary hd (globalChart d hd) hMc (norm_phaseAngle θ) hθ
  have hm : cycleMultiplier d c x p≠0 := by
    intro h
    obtain ⟨i,hi,hzero⟩ := (cycleMultiplier_eq_zero_iff hd c x p).1 h
    have hJ' : orbitPoint d c x i∈frontier (filledJuliaSet d c) := by
      change x∈(criticalIter d c)^[i] ⁻¹' frontier (filledJuliaSet d c)
      rwa [iterate_preimage_frontier hd c]
    rw [hzero] at hJ'
    exact hJ'.2 (hPO 0)
  obtain ⟨P,hP,hPx,hPK,hPend,hPinv⟩ := actual_center_fixed_mark_invariant_access hd hc j hj hx
  exact actual_internal_access_fixes_periodic_ray hd hMc hx.2 hm hP hPx hPK hPend hPinv hθ hr hperiod

end GeneralMultibrot.CenterFixedMarkRayPeriod
