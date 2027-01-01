/-
Every genuine ray landing at an image point has an actual prescribed
preimage ray with the exact d-fold image phase. Unlike a mere existence
of some landed ray, this retains the complete phase correspondence.
-/
module
public import GeneralMultibrot.ActualBetaPreimageDensityCore

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RayPullbackLanding
noncomputable section
namespace GeneralMultibrot.ActualExactPreimageRayPhase
set_option maxHeartbeats 1200000

theorem preimage_of_landing_ray_exact_phase {d : ℕ} (hd : 2≤d)
    {c y x : ℂ} (hc : c∈multibrotSet d)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c y) (hx : criticalIter d c x=y) :
    ∃ α : ℝ,α∈landingAngles d hd c x ∧ (phaseAngle α)^d=phaseAngle θ := by
  let α := θ/(d:ℝ)
  have hd0 : (d:ℝ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hPhase : (phaseAngle α)^d=phaseAngle θ := by
    rw [← phaseAngle_pow,show (d:ℝ)*α=θ from by dsimp [α];field_simp]
  have hL : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c ((phaseAngle α)^d)) (𝓝[>] 0) (𝓝 y) := by
    rw [hPhase];exact hθ
  obtain ⟨z,hz,_,hzL⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle α) hL
  have hzPow : z^d=x^d := by
    have h := hz.trans hx.symm
    unfold criticalIter at h
    exact add_right_cancel h
  by_cases hz0 : z=0
  · have hx0 : x=0 := by
      by_contra he
      rw [hz0,zero_pow (by omega)] at hzPow
      exact pow_ne_zero _ he hzPow.symm
    exact ⟨α,hx0.symm ▸ hz0 ▸ hzL,hPhase⟩
  have hR : (x/z)^d=1 := by rw [div_pow,← hzPow,div_self (pow_ne_zero _ hz0)]
  obtain ⟨a,ha⟩ := exists_real_angle (Complex.norm_eq_one_of_pow_eq_one hR (by omega : d≠0))
  have he : phaseAngle ((d:ℝ)*a)=phaseAngle 0 := by rw [phaseAngle_pow,ha,hR,phaseAngle];simp
  obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 he
  have ha' : a=(j:ℝ)/d := by apply (eq_div_iff hd0).2;linarith
  have hX : phaseAngle ((j:ℝ)/d)*z=x := by rw [← ha',ha,div_mul_cancel₀ _ hz0]
  let β:=α+(j:ℝ)/d
  have hβ:β∈landingAngles d hd c x := hX ▸ landingAngles_rotate hd hc (show α∈landingAngles d hd c z from hzL) j
  have hβPhase:(phaseAngle β)^d=phaseAngle θ := by
    rw [←phaseAngle_pow,show (d:ℝ)*β=θ+j from by dsimp [β,α];field_simp <;> ring,phaseAngle_add_int]
  exact ⟨β,hβ,hβPhase⟩

/-- Exact finite iterate lift to a prescribed physical preimage: the
actual landed phase power is exactly the original prescribed ray. -/
theorem iterate_preimage_of_landing_ray_exact_phase {d : ℕ} (hd : 2≤d)
    {c y x : ℂ} (hc : c∈multibrotSet d)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c y) {n : ℕ} (hx : orbitPoint d c x n=y) :
    ∃ α : ℝ,α∈landingAngles d hd c x ∧ (phaseAngle α)^(d^n)=phaseAngle θ := by
  induction n generalizing x with
  | zero =>
    rw [orbitPoint_zero] at hx
    exact ⟨θ,hx.symm ▸ hθ,by simp⟩
  | succ n ih =>
    rw [show orbitPoint d c x (n+1)=orbitPoint d c (criticalIter d c x) n from by rw [orbitPoint_add];rfl] at hx
    obtain ⟨α,hα,hαPhase⟩:=ih hx
    obtain ⟨β,hβ,hβPhase⟩:=preimage_of_landing_ray_exact_phase hd hc hα rfl
    refine ⟨β,hβ,?_⟩
    rw [pow_succ (d:ℕ),mul_comm (d^n) d,pow_mul,hβPhase,hαPhase]

end GeneralMultibrot.ActualExactPreimageRayPhase
