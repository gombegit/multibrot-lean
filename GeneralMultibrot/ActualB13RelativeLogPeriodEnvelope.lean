/- The true original eventual phase equation may have a
remaining raw depth not divisible by the prefix return N.
Extend that same eventual equation to the literal full
N-multiple depth, and enlarge its full periodic exponent
by actual divisibility. This derives the period input of
the actual common hybrid logarithm for ALL raw rank rays,
without treating the residual absolute return as a model
return. -/
module
public import GeneralMultibrot.ActualB13OriginalRawFiberRayCensus
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_extend_original_eventual_phase_depth {d m M q:ℕ}(hM:m≤M):
    eventualPhaseSet d m q⊆eventualPhaseSet d M q:=by
  rintro u ⟨hu,hPer⟩
  have h:M=m+(M-m):=by omega
  have hPow:u^(d^M)=(u^(d^m))^(d^(M-m)):=by
    calc
      u^(d^M)=u^(d^(m+(M-m))):=congrArg (fun k:ℕ=>u^(d^k)) h
      _=(u^(d^m))^(d^(M-m)):=by rw[pow_add,pow_mul]
  have he:((u^(d^m))^(d^(M-m)))^(d^q)=(u^(d^m))^(d^(M-m)):=by
    rw[←pow_mul,Nat.mul_comm,pow_mul,hPer]
  exact ⟨hu,by rw[hPow];exact he⟩

theorem actual_extend_original_eventual_phase_period {d m q Q:ℕ}(hQ:q∣Q):
    eventualPhaseSet d m q⊆eventualPhaseSet d m Q:=by
  obtain ⟨k,rfl⟩:=hQ
  rintro u ⟨hu,hPer⟩
  let v:=u^(d^m)
  have hF(k:ℕ):v^(d^(q*k))=v:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw[Nat.mul_succ q k,pow_add,pow_mul,ih,show v^(d^q)=v from hPer]
  exact ⟨hu,hF k⟩

theorem actual_relative_log_period_from_original_envelope {d N m q r s:ℕ}{u:ℂ}
    (hu:u∈eventualPhaseSet d m q)(hr:m≤N*r)(hs:q∣N*s):
    u^(d^(N*(r+s)))=u^(d^(N*r)):=by
  have h: u∈eventualPhaseSet d (N*r) (N*s):=
    actual_extend_original_eventual_phase_period hs (actual_extend_original_eventual_phase_depth hr hu)
  rw[Nat.mul_add,pow_add,pow_mul]
  exact h.2

theorem actual_raw_fiber_relative_log_period {d N n t p:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n)
    {a y:ℂ}(ha:a∈RepellingInfinite d)(hy:ExactPeriodicPoint d a y p)
    {A B H:ℝ}{K W:Set ℂ}(M:MarkedStrip hd a (N*n-t) y A B H K W)
    (hA:A∈landingAngles d hd a y)(hB:B∈landingAngles d hd a y)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^(N*n))=phaseAngle A):
    ∀u∈actualRayLandingPairs hd a (range M.x),u.1^(d^(N*(n+n)))=u.1^(d^(N*n))∧
      u.2∉positivePostcritical d a:=by
  obtain ⟨_,_,_,hRays,_⟩:=actual_original_raw_fiber_complete_ray_census hd (Nat.mul_pos hN hn) ha hy M hA hB hNe hPer
  intro u hu
  have h:=hRays u hu
  exact ⟨actual_relative_log_period_from_original_envelope h.1 (Nat.sub_le _ _) dvd_rfl,h.2.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
