/-
Private GeneralMultibrot research development.
Unramified true preimages of the fixed marked beta landing cannot be
cutpoints. The proof uses actual access existence and exact ray
preimage injectivity, not any Julia local connectivity hypothesis.
-/
module
public import GeneralMultibrot.ActualCutPointTwoRays
public import GeneralMultibrot.ActualFixedRayUniqueness

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedRayUniqueness GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualCutPointTwoRays GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualBetaPreimageNoncut
set_option maxHeartbeats 1800000

/-- All actual rays at an unramified iterated preimage of a fixed
landing anchor are the very same phase. -/
theorem only_phase_beta_preimage {d n : ℕ} (hd : 2≤d) {c b v : ℂ}
    (hc : c∈multibrotSet d) (hb : b≠0) (hfix : criticalIter d c b=b)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c b)
    (hθP : (phaseAngle θ)^d=phaseAngle θ)
    (hvb : (criticalIter d c)^[n] v=b) (hbReg : b∉criticalValueSet d c n)
    {A B : ℝ} (hA : A∈landingAngles d hd c v) (hB : B∈landingAngles d hd c v) :
    phaseAngle A=phaseAngle B := by
  have hp1 : IsPeriodicPt (criticalIter d c) 1 b := hfix
  have hp : ExactPeriodicPoint d c b 1 :=
    ⟨one_pos,le_antisymm (hp1.minimalPeriod_le one_pos) (hp1.minimalPeriod_pos one_pos)⟩
  have hm : cycleMultiplier d c b 1≠0 := by
    rw [cycleMultiplier_one]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hb)
  have hImg (α : ℝ) (hα : α∈landingAngles d hd c v) :
      (phaseAngle α)^(d^n)=phaseAngle θ := by
    let u := (phaseAngle α)^(d^n)
    have hu : ‖u‖=1 := by simp [u,norm_pow,norm_phaseAngle]
    obtain ⟨β,hβ⟩ := exists_real_angle hu
    have hβL : β∈landingAngles d hd c b := by
      have h := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle α) n hα
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0)
        (𝓝 ((criticalIter d c)^[n] v)) at h
      rw [hvb] at h
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle β)) _ _
      rw [hβ];exact h
    have he := only_landing_phase_of_fixed_anchor hd hc hb hp hm hθ hθP β hβL
    exact hβ.symm.trans he
  by_contra hne
  exact distinct_iterate_lifted_landings hd (globalChart d hd) hc
    (norm_phaseAngle A) (norm_phaseAngle B) n ((hImg _ hA).trans (hImg _ hB).symm)
    hne hbReg hvb hvb hA hB rfl

/-- Every unramified iterated beta preimage is genuinely noncut in the
true filled Julia set. Thus in a marked little straightening this
property transfers to the actual physical fan tips. -/
theorem beta_preimage_noncut {d n : ℕ} (hd : 2≤d) {c b v : ℂ}
    (hc : c∈multibrotSet d) (hb : b≠0) (hfix : criticalIter d c b=b)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c b)
    (hθP : (phaseAngle θ)^d=phaseAngle θ)
    (hvK : v∈filledJuliaSet d c)
    (hvb : (criticalIter d c)^[n] v=b) (hbReg : b∉criticalValueSet d c n) :
    IsPreconnected (filledJuliaSet d c\{v}) := by
  by_contra hcut
  obtain ⟨A,B,_,_,hA,hB,hne⟩ := actual_cutpoint_has_two_rays hd hc hvK hcut
  exact hne (only_phase_beta_preimage hd hc hb hfix hθ hθP hvb hbReg hA hB)

end GeneralMultibrot.ActualBetaPreimageNoncut
