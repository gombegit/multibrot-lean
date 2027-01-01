/-
The actual physical-to-intrinsic phase map at a little-return fixed
point is onto the complete actual intrinsic landed portrait: one
physical periodic ray suffices, exact equivariance and the unique-big-
gap theorem show every intrinsic landed phase is reached.
-/
module
public import GeneralMultibrot.ActualHybridPhaseEquivariance
public import GeneralMultibrot.ActualFixedPortraitTransitive

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualPeriodicParameterLanding
noncomputable section
namespace GeneralMultibrot.ActualHybridPhaseOnto
set_option maxHeartbeats 1800000

/-- Exact actual intrinsic surjectivity. All rays in the complete
model portrait are included, even those not initially declared periodic.
Injectivity of physical phase access remains a separate topological
question; this theorem identifies the complete intrinsic image. -/
theorem actual_marked_phase_onto {d n m:ℕ} (hd:2≤d) (hn:0<n) (hm:0<m)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImage:J '' littleFill L=filledJuliaSet d a)
    {b:ℂ} (hb:b∈littleFill L) (hFix:(criticalIter d c)^[n] b=b)
    {u0:ℂ} (hu0:u0∈markedPhases d n m hd c b) :
    ∃ H:ℂ→ℂ,
      (∀u∈markedPhases d n m hd c b,
        ‖H u‖=1 ∧ (H u)^(d^m)=H u ∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)) ∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (H u)) (𝓝[>] 0) (𝓝 (J b)) ∧
        H (u^(d^n))=(H u)^d) ∧
      ∀v:ℂ,‖v‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b))→
        ∃u∈markedPhases d n m hd c b,H u=v := by
  obtain ⟨H,hH⟩ := actual_marked_phase_semiconjugacy hd hn hm hc ha L hJc hJi hVo hKV hVU hConj hImage hb hFix
  let Θ:=markedPhases d n m hd c b
  have hStable:∀u∈Θ,u^(d^n)∈Θ := by
    intro u hu
    obtain ⟨hu,hup,hland⟩ := hu
    refine ⟨by simp [norm_pow,hu],?_,?_⟩
    · rw [←pow_mul,Nat.mul_comm (d^n) (d^(n*m)),pow_mul,hup]
    · have h := image_ray_lands hd (globalChart d hd) hc hu n hland
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^n))) (𝓝[>] 0) (𝓝 ((criticalIter d c)^[n] b)) at h
      rwa [hFix] at h
  have hf:criticalIter d a (J b)=J b := by rw [←hConj _ (hKV hb),hFix]
  have hJb:J b≠0 := by
    intro he
    have hfix' : PeriodicPointOfPeriod d a (J b) 1 := ⟨one_pos,hf⟩
    have hμ : ‖cycleMultiplier d a (J b) 1‖<1 := by
      rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero,norm_zero]
      norm_num
    have hInt := attracting_point_interior_filled hd hfix' hμ
    have hJ := landing_mem_boundary hd (globalChart d hd) ha (hH u0 hu0).1 (hH u0 hu0).2.2.2.1
    exact hJ.2 hInt
  have hMu:cycleMultiplier d a (J b) 1≠0 := by
    rw [cycleMultiplier_one]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hJb)
  obtain ⟨A,hA⟩ := exists_real_angle (hH u0 hu0).1
  have hAL:A∈landingAngles d hd a (J b) := by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A)) (𝓝[>] 0) (𝓝 (J b))
    rw [hA]
    exact (hH u0 hu0).2.2.2.1
  have hAP:(phaseAngle A)^(d^m)=phaseAngle A := by rw [hA,(hH u0 hu0).2.1]
  have hTr := actual_fixed_portrait_transitive hd hm ha hJb hf hMu hAL hAP
  let u:ℕ→ℂ := fun j=>(fun w:ℂ=>w^(d^n))^[j] u0
  have hu:∀j:ℕ,u j∈Θ := fun j=>(show MapsTo (fun w:ℂ=>w^(d^n)) Θ Θ from hStable).iterate j hu0
  have hHu:∀j:ℕ,H (u j)=(H u0)^(d^j) := by
    intro j
    induction j with
    | zero=>simp [u]
    | succ j ih=>
      have he : u (j+1)=(u j)^(d^n) := by unfold u;rw [Function.iterate_succ_apply']
      rw [he,(hH (u j) (hu j)).2.2.2.2,ih,←pow_mul,pow_succ]
  refine ⟨H,hH,?_⟩
  intro v hv hvl
  obtain ⟨B,hB⟩ := exists_real_angle hv
  have hBL:B∈landingAngles d hd a (J b) := by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B)) (𝓝[>] 0) (𝓝 (J b))
    rwa [hB]
  obtain ⟨j,hj⟩ := hTr B hBL
  rw [hA,hB] at hj
  exact ⟨u j,hu j,(hHu j).trans hj.symm⟩

end GeneralMultibrot.ActualHybridPhaseOnto
