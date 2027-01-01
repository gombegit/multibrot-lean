/- Construct the literal normalized beta-window ray sector sequence
from the true landed divided rays and derive every exact successive
vertex return, with distinct neighboring preperiodic marks. -/
module
public import GeneralMultibrot.ActualDLModelWindowChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLModelWindowChain
open GeneralMultibrot.ActualDLPhysicalWindowFromModel GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualDLBetaWindowSequence
set_option maxHeartbeats 1600000

/-- All true normalized divided rays are actual legal sectors;
the exact image of each vertex is the preceding vertex by ray
landing uniqueness. The first distinct vertex forces distinctness
of every successive pair under this exact backward chain. -/
theorem actual_beta_window_sequence {d:ℕ}{hd:2≤d}{a:ℂ}(ha:a∈multibrotSet d)
    {A B:ℝ}(hA:A<0)(hB:0<B)(hB1:B<A+1)(x:ℕ→ℂ)(hne:x 0≠x 1)
    (hLand:∀t,A/(d:ℝ)^t∈landingAngles d hd a (x t)∧B/(d:ℝ)^t∈landingAngles d hd a (x t)):
    ∃V:ℕ→RaySector hd a,
      (∀t,(V t).x=x t∧(V t).A=A/(d:ℝ)^t∧(V t).B=B/(d:ℝ)^t)∧
      (∀t,criticalIter d a (V (t+1)).x=(V t).x)∧∀t,(V t).x≠(V (t+1)).x:=by
  have hD(t:ℕ):0<(d:ℝ)^t:=by positivity
  have hD1(t:ℕ):1≤(d:ℝ)^t:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hAB(t:ℕ):A/(d:ℝ)^t<B/(d:ℝ)^t:=(div_lt_div_iff_of_pos_right (hD t)).2 (hA.trans hB)
  have hB1'(t:ℕ):B/(d:ℝ)^t<A/(d:ℝ)^t+1:=by
    have hh:(B-A)/(d:ℝ)^t<1:=(div_lt_one (hD t)).2 (by linarith[hD1 t])
    rw[sub_div] at hh;linarith
  let V:ℕ→RaySector hd a:=fun t=>⟨x t,A/(d:ℝ)^t,B/(d:ℝ)^t,hAB t,hB1' t,(hLand t).1,(hLand t).2⟩
  have hStep(t:ℕ):criticalIter d a (x (t+1))=x t:=by
    have hh:A/(d:ℝ)^t/(d:ℝ)^1∈landingAngles d hd a (x (t+1)):=by rw[pow_one,div_div,←pow_succ];exact (hLand (t+1)).1
    simpa only[iterate_one] using actual_divided_model_ray_return ha (hLand t).1 1 hh
  have hNe(t:ℕ):x t≠x (t+1):=by
    induction t with
    | zero=>exact hne
    | succ t ih=>intro he;apply ih;calc
      x t=criticalIter d a (x (t+1)):=(hStep t).symm
      _=criticalIter d a (x (t+1+1)):=congrArg _ he
      _=x (t+1):=hStep (t+1)
  exact ⟨V,fun _=>⟨rfl,rfl,rfl⟩,hStep,hNe⟩

end GeneralMultibrot.ActualDLBetaWindowSequence
