/- Actual set of other postcritical punctures is disjoint from the
critical-value little filled set, using exact general-d fiber uniqueness
and true repelling one-point phase contacts. -/
module
public import GeneralMultibrot.UnboundedPLYActualValuePhase

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.ActualLittleConnected
namespace GeneralMultibrot.UnboundedPLYActualMarks
set_option maxHeartbeats 1200000

/-- Exact actual marked noncritical punctures of the shifted return. -/
theorem disjoint_other_critical_values {d n:ℕ} (hd:2≤d) (hn:0<n) {c:ℂ}
    (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hTouch:∀ i<n,∀ j<n,i≠j→∀ z∈((criticalIter d c)^[i] '' littleFill L)∩((criticalIter d c)^[j] '' littleFill L),
      (criticalIter d c)^[n] z=z ∧ 1<‖deriv ((criticalIter d c)^[n]) z‖) :
    Disjoint (criticalIter d c '' littleFill L) (otherCriticalValues d c n) := by
  let f:=criticalIter d c
  let F:=f^[n]
  let K:=littleFill L
  rw [Set.disjoint_left]
  rintro z hz ⟨i,hi,rfl⟩
  change f^[i] 0∈f '' K at hz
  have hi2 : 2 ≤ i := hi.1
  have hin : i ≤ n := hi.2
  have hX : F (f^[i] 0)=f^[i] 0 ∧ 1<‖deriv F (f^[i] 0)‖:=by
    rcases eq_or_lt_of_le hin with he|hlt
    · subst i
      exact hTouch 1 (by omega) 0 (by omega) (by omega) _ ⟨by simpa only [iterate_one] using hz,by
        rw [iterate_zero,image_id];exact littleFill_return_invariant L h0⟩
    · exact hTouch 1 (by omega) i hlt (by omega) _ ⟨by simpa only [iterate_one] using hz,mem_image_of_mem _ h0⟩
  have hF0K : F 0∈K := littleFill_return_invariant L h0
  have hF0U : F 0∈L.U := littleFill_subset_U L hF0K
  have hF0V : F 0∈L.V := L.maps (littleFill_subset_U L h0)
  have hF0Fix : F (F 0)=F 0 := by
    have h := congrArg f^[n-i] hX.1
    dsimp [F] at h ⊢
    rw [←iterate_add_apply,←iterate_add_apply,←iterate_add_apply,
      show n-i+n+i=n+n by omega,Nat.sub_add_cancel hin,iterate_add_apply] at h
    exact h
  have hF0Eq : F 0=0 := critical_return_fiber_unique hd c hn L.Vopen hVb hVf hF0V
    (hU ▸ hSkip) (F 0) (hU ▸ hF0U) hF0Fix
  have hzi : f^[n-i] (f^[i] 0)=0 := by rw [←iterate_add_apply,Nat.sub_add_cancel hin];exact hF0Eq
  have hder : (iteratedPolynomial d c n).derivative.eval (f^[i] 0)=0 :=
    (iteratedPolynomial_derivative_eq_zero_iff hd c _ n).2 ⟨n-i,by omega,hzi⟩
  have hDer : deriv F (f^[i] 0)=0 := by
    change deriv ((criticalIter d c)^[n]) (f^[i] 0)=0
    rw [show (criticalIter d c)^[n]=(iteratedPolynomial d c n).eval from funext (fun w=>(iteratedPolynomial_eval d c w n).symm),Polynomial.deriv,hder]
  rw [hDer,norm_zero] at hX
  linarith [hX.2]

end GeneralMultibrot.UnboundedPLYActualMarks
