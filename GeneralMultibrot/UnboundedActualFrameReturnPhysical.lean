/- Physical return identity recovered from the genuine marked center arms,
without adding any field or assumption to the checked Frame constructor. -/
module
public import GeneralMultibrot.UnboundedActualUniformSatelliteFrame
public import Mathlib.Analysis.Analytic.IsolatedZeros
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualFrameReturnPhysical
open UnboundedCuspTheory (CuspDegree Univ)
open UnboundedActualCenterFrame UnboundedActualCenterCuspFamily
open UnboundedActualCenterAreaStep UnboundedActualArmCusp UnboundedActualCenterNetLift
open UnboundedActualPartialArmShift CenterPhaseDynamics
open UnboundedCenterIntegerIndex
variable [Deg : CuspDegree]
set_option maxHeartbeats 1000000

lemma tReal_div_pow {d : ℕ} (hd : 0<d) (s : ℝ) : tReal (s/d)^d=tReal s := by
  unfold tReal
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  have hdC : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  field_simp [hdC]

/-- The actual full-return disk lift identity follows on the entire disk
from the physical internal ray and the normalized phase return. -/
theorem actual_frame_full_return {C : ℝ} (F : Frame C) {c : ℂ}
    (G : MarkedPhaseFamily Deg.d F.n c) (T : ℤ→CuspTuple)
    (hT : ∀ i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
    (hTau : ∀ i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i) :
    ∀ i u,u∈ball (0:ℂ) 1→(criticalIter Deg.d c)^[F.n] (F.P i (F.I i F.n u))=F.P i u := by
  intro i
  let a := fun s : ℝ=>(T i).A ((2*Real.pi*s:ℝ):ℂ)
  have hd : 0<Deg.d := by have := Deg.hd;omega
  have hdR : 0<(Deg.d:ℝ) := Nat.cast_pos.2 hd
  have hApt : ∀ s>0,a s=pt (F.η i) (F.y i) (F.τ i) s := by
    intro s hs
    change (T i).A _=_
    rw [(hT i).A_real s hs,(hTau i).1,(hTau i).2.1,(hTau i).2.2]
  have hAH : ∀ s : ℝ,0≤s→((2*Real.pi*s:ℝ):ℂ)∈H := by
    intro s hs
    change 0≤(((2*Real.pi*s:ℝ):ℂ)).re
    rw [ofReal_re]
    positivity
  have hAP : ∀ s>0,F.P i (a s)=G.H (idx F.n i) (tReal s) := by
    intro s hs
    unfold a tReal
    rw [(hT i).A_eq _ (hAH _ hs.le),←Complex.ofReal_neg]
  have hAM : ∀ s>0,a s∈ball (0:ℂ) 1 := fun s hs=>mem_ball_zero_iff.2 ((hT i).A_maps _ (hAH _ hs.le))
  have hP0 : F.P i 0=G.H (idx F.n i) 1 := by
    have h := (hT i).A_eq 0 (by simp [H])
    rwa [(hT i).A_zero,neg_zero,Complex.exp_zero] at h
  have hNe : ∀ s>0,a s≠0 := by
    intro s hs he
    have h := hAP s hs
    rw [he,hP0] at h
    obtain ⟨J,hJ⟩ := G.chart _ (idx_lt F.n_pos i).le
    rw [hJ] at h
    have hEq := J.bijClosed.injOn (by simp : (1:ℂ)∈closedBall 0 1) (ball_subset_closedBall (tReal_mem hs)) h
    have hN := mem_ball_zero_iff.1 (tReal_mem hs)
    rw [←hEq,norm_one] at hN
    exact lt_irrefl _ hN
  have hEqArm : ∀ s>0,(criticalIter Deg.d c)^[F.n] (F.P i (F.I i F.n (a s)))=F.P i (a s) := by
    intro s hs
    have hs' := div_pos hs hdR
    have h1 : F.I i F.n (a s)=a (s/Deg.d) := by
      rw [hApt _ hs,hApt _ hs']
      exact F.full_arm_shift i s hs
    rw [h1,hAP _ hs',hAP _ hs]
    have h2 := actual_partial_phase_power Deg.hd F.n_pos G (idx_lt F.n_pos i) (le_refl F.n)
      (tReal (s/Deg.d)) (ball_subset_closedBall (tReal_mem hs'))
    rw [show (idx F.n i+F.n)%F.n=idx F.n i by rw [Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (idx_lt F.n_pos i)]] at h2
    have hExp : partialExponent Deg.d F.n (idx F.n i) F.n=Deg.d := by
      unfold partialExponent
      split
      · rfl
      · rename_i h
        have hh := F.n_pos
        omega
    rw [hExp,tReal_div_pow hd s] at h2
    exact h2
  let R : ℂ→ℂ := fun u=>(criticalIter Deg.d c)^[F.n] (F.P i (F.I i F.n u))
  have hRD : DifferentiableOn ℂ R (ball 0 1) :=
    ((differentiable_criticalIter Deg.d c).iterate F.n).comp_differentiableOn
      ((F.P_univ i).diff.comp (F.I_diff i F.n) (F.I_maps i F.n))
  have hFreq : ∃ᶠ z in 𝓝[≠] (0:ℂ),R z=F.P i z := by
    let s : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
    have hs : ∀ n,0<s n := by intro n;unfold s;positivity
    have hsT : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hZT : Tendsto (fun n=>((2*Real.pi*s n:ℝ):ℂ)) atTop (𝓝 0) := by
      have hR := Complex.continuous_ofReal.continuousAt.tendsto.comp (hsT.const_mul (2*Real.pi))
      change Tendsto (Complex.ofReal ∘ fun n=>2*Real.pi*s n) atTop (𝓝 0)
      simpa only [mul_zero,Complex.ofReal_zero] using hR
    have hAT : Tendsto (fun n=>a (s n)) atTop (𝓝 0) := by
      rw [←(hT i).A_zero]
      exact ((hT i).A_cont 0 (by simp [H])).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hZT,Eventually.of_forall fun n=>hAH _ (hs n).le⟩)
    have hN : Tendsto (fun n=>a (s n)) atTop (𝓝[≠] (0:ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hAT,Eventually.of_forall fun n=>hNe _ (hs n)⟩
    exact hN.frequently (Frequently.of_forall fun n=>hEqArm _ (hs n))
  exact (hRD.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    ((F.P_univ i).diff.analyticOnNhd isOpen_ball) isPreconnected_ball (mem_ball_self one_pos) hFreq

end GeneralMultibrot.UnboundedActualFrameReturnPhysical
