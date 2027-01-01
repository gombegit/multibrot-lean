/-
Actual common periodic angle periods at every noncritical periodic point,
by the verified strictly increasing integer-equivariant logarithmic lift.
-/
module
public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.DegreeOneCyclicPeriod

@[expose] public section
open Set Function Filter Topology Complex
open scoped Real
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DegreeOneCyclicPeriod

namespace GeneralMultibrot.ActualCoLandingPeriod
set_option maxHeartbeats 1000000

theorem phaseAngle_eq_iff {x y : ℝ} : phaseAngle x=phaseAngle y ↔ ∃ k : ℤ,x=y+k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.1 h
    have hi := congrArg Complex.im hk
    change (((2*π*x:ℝ):ℂ)*I).im=(((2*π*y:ℝ):ℂ)*I+k*(2*π*I)).im at hi
    simp [mul_im,mul_re] at hi
    have h0 : (2*π)*(x-y-k)=0 := by linear_combination hi
    have h1 := (mul_eq_zero.1 h0).resolve_left Real.two_pi_pos.ne'
    exact ⟨k,by linarith⟩
  · rintro ⟨k,rfl⟩
    exact phaseAngle_add_int y k

theorem exists_real_angle {u : ℂ} (hu : ‖u‖=1) : ∃ θ : ℝ,phaseAngle θ=u := by
  let θ := arg u/(2*π)
  have hθ : 2*π*θ=arg u := mul_div_cancel₀ _ Real.two_pi_pos.ne'
  refine ⟨θ,?_⟩
  rw [phaseAngle,hθ]
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu,ofReal_one,one_mul] at h
  exact h

theorem periodic_phase_transfer_mul {d p : ℕ} (hd : 2≤d) {c x u v : ℂ}
    (hc : c∈multibrotSet d) (hp : orbitPoint d c x p=x) (hμ : cycleMultiplier d c x p≠0)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hlu : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 x))
    (hlv : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 x))
    {r s : ℕ} (hs : 0<s) (hur : u^(d^(p*r))=u) (hvs : v^(d^(p*s))=v) :
    v^(d^(p*r))=v := by
  obtain ⟨θ,hθ⟩ := exists_real_angle hu
  obtain ⟨β,hβ⟩ := exists_real_angle hv
  let Θ := landingAngles d hd c x
  have ht : θ∈Θ := by change Tendsto (rayPt _ c (phaseAngle θ)) _ _;rw [hθ];exact hlu
  have hb : β∈Θ := by change Tendsto (rayPt _ c (phaseAngle β)) _ _;rw [hβ];exact hlv
  obtain ⟨H,hH,hM,hAdd⟩ := exists_actual_order_lift hd hc hp hμ
  have hMap : MapsTo H Θ Θ := fun t ht=>(hH t ht).1
  have hCong : ∀ t∈Θ,∃ k : ℤ,H t=((d^p:ℕ):ℝ)*t+k := fun t ht=>by
    push_cast;exact (hH t ht).2
  have hPeriodT : phaseAngle ((((d^p:ℕ):ℝ)^r)*θ)=phaseAngle θ := by
    rw [← Nat.cast_pow,phaseAngle_pow,hθ,← pow_mul,hur]
  have hPeriodB : phaseAngle ((((d^p:ℕ):ℝ)^s)*β)=phaseAngle β := by
    rw [← Nat.cast_pow,phaseAngle_pow,hβ,← pow_mul,hvs]
  obtain ⟨a,ha⟩ := phaseAngle_eq_iff.1 hPeriodT
  obtain ⟨b,hb'⟩ := phaseAngle_eq_iff.1 hPeriodB
  obtain ⟨k,hk⟩ := iterate_phase_congruence hMap hCong r ht
  obtain ⟨l,hl⟩ := iterate_phase_congruence hMap hCong s hb
  have hT : H^[r] θ=θ+(a+k:ℤ) := by rw [hk,ha];push_cast;ring
  have hB : H^[s] β=β+(b+l:ℤ) := by rw [hl,hb'];push_cast;ring
  have hTrans := periodic_lift_transfer hMap hM (fun t ht k=>landingAngles_add_int ht k) hAdd ht hb hs hT hB
  obtain ⟨m,hm⟩ := iterate_phase_congruence hMap hCong r hb
  rw [hm] at hTrans
  have hPhase : phaseAngle ((((d^p:ℕ):ℝ)^r)*β)=phaseAngle β := by
    apply phaseAngle_eq_iff.2
    refine ⟨a+k-m,?_⟩
    push_cast at *
    linarith
  rwa [← Nat.cast_pow,phaseAngle_pow,hβ,← pow_mul] at hPhase

/-- For an actual exact-period p landing point, an arbitrary periodic angle
period n is shared by every other periodic angle landing there.
This is the precise common-period statement used in portrait counting. -/
theorem periodic_phase_transfer {d p : ℕ} (hd : 2≤d) {c x u v : ℂ}
    (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p) (hμ : cycleMultiplier d c x p≠0)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hlu : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 x))
    (hlv : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 x))
    {n m : ℕ} (hm : 0<m) (hun : u^(d^n)=u) (hvm : v^(d^m)=v) :
    v^(d^n)=v := by
  have hfixU : orbitPoint d c x n=x := by
    have h := image_ray_lands hd (globalChart d hd) hc hu n hlu
    rw [hun] at h
    exact tendsto_nhds_unique h hlu
  obtain ⟨r,hr⟩ := (show IsPeriodicPt (criticalIter d c) n x from hfixU).minimalPeriod_dvd
  rw [hp.2] at hr
  have hfixV : orbitPoint d c x m=x := by
    have h := image_ray_lands hd (globalChart d hd) hc hv m hlv
    rw [hvm] at h
    exact tendsto_nhds_unique h hlv
  obtain ⟨s,hs⟩ := (show IsPeriodicPt (criticalIter d c) m x from hfixV).minimalPeriod_dvd
  rw [hp.2] at hs
  have hs0 : 0<s := by
    by_contra hn
    have he : s=0 := by omega
    rw [he,mul_zero] at hs
    exact hm.ne' hs
  rw [hr] at hun ⊢
  rw [hs] at hvm
  exact periodic_phase_transfer_mul (p:=p) hd hc hp.periodic.2 hμ hu hv hlu hlv hs0 hun hvm

end GeneralMultibrot.ActualCoLandingPeriod
