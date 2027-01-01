/- Actual external ray fan for the general-degree polynomial, with
true analytic logarithmic order and actual return multiplier. -/
module
public import GeneralMultibrot.UnboundedPLYRayFan
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.LittleCycleDynamics

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnboundedPLYRayFan
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.UnboundedPLYActualRays
set_option maxHeartbeats 1200000

/-- Ordered real lifts of a p-ray portrait, periodic modulo one. -/
structure Angles (d N p:ℕ) (a:ℤ) (θ:ℤ→ℝ) : Prop where
  period : ∀ j,θ (j+p)=θ j+1
  mono : StrictMono θ
  dynamics : ∀ j,phaseAngle ((d:ℝ)^N*θ j)=phaseAngle (θ (j+a))

lemma Angles.period_int {d N p:ℕ} {a:ℤ} {θ:ℤ→ℝ} (h:Angles d N p a θ)
    (j k:ℤ):θ (j+(p:ℤ)*k)=θ j+k:=by
  induction k using Int.induction_on with
  |zero=>simp
  |succ k ih=>
    rw [show j+(p:ℤ)*((k:ℤ)+1)=j+(p:ℤ)*k+p by push_cast;ring,h.period,ih]
    push_cast;ring
  |pred k ih=>
    have h1:=h.period (j+(p:ℤ)*(-k-1))
    rw [show j+(p:ℤ)*(-k-1)+p=j+(p:ℤ)*(-k) by ring,ih] at h1
    push_cast at h1 ⊢
    linarith

/-- Actual global ray fan. No prime-end convergence or order in an
abstract linearizing model is assumed; those follow from the true
Böttcher rays and genuine normalized logarithmic lifts. -/
theorem actual_ray_fan {d N p:ℕ} (hd:2≤d) (hN:0<N) {c z:ℂ}
    (hc:c∈multibrotSet d) (hz:orbitPoint d c z N=z)
    (hRep:1<‖cycleMultiplier d c z N‖) (hzK:z∈filledJuliaSet d c)
    (hp:0<p) {a:ℤ} (hcop:IsCoprime a (p:ℤ)) {θ:ℤ→ℝ}
    (hθ:Angles d N p a θ) (hland:∀ j,θ j∈landingAngles d hd c z) :
    ∃ L:ℤ→ℝ→ℂ,RayFan ((criticalIter d c)^[N]) z (cycleMultiplier d c z N) p a
      (Real.log ((d:ℝ)^N)) (fun j=>pr d hd c (θ j)) L := by
  choose L hL using fun j=>exists_lift hd hc (θ j) (hland j)
  let P := fun j:ℤ=>pr d hd c (θ j)
  have hG : Differentiable ℂ ((criticalIter d c)^[N]) := LittleCycleDynamics.iterate_holo d c N
  have hDpow : 1<(d:ℝ)^N := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hN.ne'
  have hGd : HasDerivAt ((criticalIter d c)^[N]) (cycleMultiplier d c z N) z := hasDerivAt_orbitPoint d c z N
  have hGa : AnalyticAt ℂ ((criticalIter d c)^[N]) z := hG.analyticAt z
  have hCon : Continuous (greenPotential d c) := (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hzGreen : greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hzK
  refine ⟨L,⟨hp,hcop,Real.log_pos hDpow,hGa,hz,hGd,hRep,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun j=>continuous_pr hd hc (θ j)
  · exact fun j=>(hland j).comp Real.tendsto_exp_atBot_nhdsGT
  · intro i j s t he
    have hg:=congrArg (greenPotential d c) he
    rw [pr_green hd hc,pr_green hd hc] at hg
    have hst:=Real.exp_injective hg
    subst t
    have hP:=congrArg (globalPhi d hd c) he
    rw [pr_phi hd hc,pr_phi hd hc,exp_add,exp_add] at hP
    have hphase:phaseAngle (θ i)=phaseAngle (θ j):=mul_left_cancel₀ (exp_ne_zero _) hP
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hphase
    exact ⟨⟨k,hθ.mono.injective (hk.trans (hθ.period_int j k).symm)⟩,rfl⟩
  · intro j
    rw [hθ.period j]
    simpa only [Int.cast_one] using pr_add_int hd c (θ j) 1
  · intro j s
    have he:=pr_iterate (p:=N) hd hc (θ j) s
    change orbitPoint d c (P j s) N=P (j+a) (s+Real.log ((d:ℝ)^N))
    rw [he]
    change pr d hd c ((d:ℝ)^N*θ j) _=pr d hd c (θ (j+a)) _
    unfold pr
    rw [hθ.dynamics j]
  · intro s₀
    have hE:greenPotential d c z<Real.exp s₀:=by rw [hzGreen];exact Real.exp_pos _
    filter_upwards [hCon.continuousAt.eventually_lt_const hE] with u hu
    intro r s he
    rw [←he,pr_green hd hc] at hu
    exact Real.exp_lt_exp.mp hu
  · exact fun j=>(hL j).log.arc
  · exact fun j=>(hL j).log.eq
  · intro j s
    have h1:Lift d hd c z (θ (j+p)) (fun t=>L j t+(2*π:ℝ)*I):=by
      rw [hθ.period j]
      simpa only [Int.cast_one,mul_one] using (hL j).add 1
    have he:=h1.unique (hL (j+p))
    exact congrFun he s
  · intro j
    exact (hL j).below hd hc (hL (j+1)) (hθ.mono (by omega))

end GeneralMultibrot.UnboundedPLYActualRays
