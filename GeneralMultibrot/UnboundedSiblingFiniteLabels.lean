/- Fixed q gives finitely many integer labels for all genuine
normalized real-radius circle lifts in the fundamental cut.
This permits a single exact slow portrait on a cofinal subsequence. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleTracking
public import GeneralMultibrot.UnboundedSiblingActualLabeledBin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingFiniteLabels
open UnboundedSiblingCircleLift UnboundedSiblingCircleTracking
set_option maxHeartbeats 1800000

lemma mobiusLift_abs (t x:ℝ):|mobiusLift t x|≤|x|+2:=by
  have hArg:|Complex.arg (1-(t:ℂ)*ActualDynamicalRayOrder.phaseAngle x)/π|≤1:=by
    rw [abs_div,abs_of_pos Real.pi_pos,div_le_one Real.pi_pos]
    exact Complex.abs_arg_le_pi _
  unfold mobiusLift
  have h:=abs_sub (x+1/2) (Complex.arg (1-(t:ℂ)*ActualDynamicalRayOrder.phaseAngle x)/π)
  have hz:=abs_add_le x (1/2:ℝ)
  norm_num at hz
  linarith

lemma liftReturn_abs (d:ℕ) (θ t x:ℝ):
    |liftReturn d θ t x|≤(d:ℝ)*|x|+(2*(d:ℝ)+|θ|+2):=by
  unfold liftReturn
  have h1:=abs_add_le θ (mobiusLift (t^d) ((d:ℝ)*mobiusLift t x))
  have h2:=mobiusLift_abs (t^d) ((d:ℝ)*mobiusLift t x)
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℝ))] at h2
  have h3:=mul_le_mul_of_nonneg_left (mobiusLift_abs t x) (by positivity : 0≤(d:ℝ))
  linarith

theorem finite_labels_bound (d q:ℕ) (θ:ℝ):
    ∃ B:ℤ,∀ t x:ℝ,x∈Ico 0 1→∀ j:ℤ,displacement d q θ t x=j→j∈Icc (-B) B := by
  let A:ℝ:=(d:ℝ)+2*(d:ℝ)+|θ|+3
  have hA:0<A:=by dsimp [A];positivity
  have hRec(t y:ℝ):|liftReturn d θ t y|+1≤A*(|y|+1):=by
    have h:=liftReturn_abs d θ t y
    dsimp [A]
    nlinarith [abs_nonneg θ,abs_nonneg y,mul_nonneg (abs_nonneg θ) (abs_nonneg y),
      mul_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg _) (abs_nonneg y)]
  have hPow(t x:ℝ)(n:ℕ):|(liftReturn d θ t)^[n] x|+1≤A^n*(|x|+1):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [iterate_succ_apply',pow_succ]
      exact (hRec _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left ih hA.le])
  let B:ℤ:=⌈2*A^q+1⌉
  refine ⟨B,?_⟩
  intro t x hx j hj
  have hxN:|x|≤1:=by rw [abs_of_nonneg hx.1];exact hx.2.le
  have hD:|(liftReturn d θ t)^[q] x|≤2*A^q:=by
    have h:=hPow t x q
    nlinarith [mul_le_mul_of_nonneg_left hxN (pow_nonneg hA.le q)]
  have hjB:|(j:ℝ)|≤2*A^q+1:=by
    rw [←hj,displacement]
    exact (abs_sub _ _).trans (by linarith)
  have hB:(2*A^q+1)≤(B:ℝ):=Int.le_ceil _
  have hj':|(j:ℝ)|≤B:=hjB.trans hB
  exact ⟨by exact_mod_cast (abs_le.1 hj').1,by exact_mod_cast (abs_le.1 hj').2⟩

theorem frequent_constant_labels {q:ℕ}{ι:Type*}{l:Filter ι}[l.NeBot]
    (K:ι→Fin q→ℤ) {B:ℤ} (hBound:∀ᶠ i in l,∀ j,K i j∈Icc (-B) B):
    ∃ K₀:Fin q→ℤ,∃ᶠ i in l,K i=K₀ := by
  let S:Set ℤ:=Icc (-B) B
  have hS:S.Finite:=finite_Icc _ _
  letI : Finite S:=hS.to_subtype
  have hEv:∀ᶠ i in l,∃ J:Fin q→S,K i=(fun j=>(J j:ℤ)):=hBound.mono fun i hi=>⟨fun j=>⟨K i j,hi j⟩,rfl⟩
  obtain ⟨J,hJ⟩:=frequently_exists.1 hEv.frequently
  exact ⟨fun j=>(J j:ℤ),hJ⟩

end GeneralMultibrot.UnboundedSiblingFiniteLabels
