/- Exact full positive postcritical set, and genuine safety of
every forward image of each preperiodic raw rank endpoint.
This is stronger than excluding only a finite prefix. -/
module
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd

abbrev positivePostcritical (d:ℕ)(c:ℂ):Set ℂ:=
  range (fun k:ℕ=>(criticalIter d c)^[k+1] 0)

theorem actual_positive_postcritical_in_filled {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d):
    positivePostcritical d c⊆filledJuliaSet d c:=by
  have h0:(0:ℂ)∈filledJuliaSet d c:=hc
  have hF:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    change z∈(criticalIter d c)⁻¹'filledJuliaSet d c
    rwa[preimage_filledJuliaSet hd c]
  rintro _ ⟨k,rfl⟩
  exact (hF.iterate _) h0

/-- All forward images of a preperiodic point are outside the
literal positive critical orbit at a repelling infinite parameter. -/
theorem actual_preperiodic_forward_avoids_postcritical {d:ℕ}{c x:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=(criticalIter d c)^[m] x):
    ∀i:ℕ,(criticalIter d c)^[i] x∉positivePostcritical d c:=by
  intro i
  let f:=criticalIter d c
  have hEq:f^[n] (f^[m] (f^[i] x))=f^[m] (f^[i] x):=by
    calc
      f^[n] (f^[m] (f^[i] x))=f^[i] (f^[n] (f^[m] x)):=by
        simp only[←iterate_add_apply]
        rw[show n+(m+i)=i+(n+m) by omega]
      _=f^[i] (f^[m] x):=congrArg (f^[i]) hper
      _=f^[m] (f^[i] x):=by rw[←iterate_add_apply,←iterate_add_apply,Nat.add_comm i m]
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=m) (n:=n) hn
    (by simpa only[orbitPoint] using hEq)
  intro h
  obtain ⟨k,hk⟩:=h
  exact hNo (k+1) hk

/-- The rank endpoints occurring in a full raw return are
preperiodic, so their entire forward images avoid all positive
postcritical points. -/
theorem actual_raw_rank_forward_safe {d:ℕ}{c x a:ℂ}
    (hc:c∈RepellingInfinite d){n:ℕ}(hn:0<n)
    (ha:(criticalIter d c)^[n] a=a)(hx:(criticalIter d c)^[n] x=a):
    ∀i:ℕ,(criticalIter d c)^[i] x∉positivePostcritical d c:=by
  apply actual_preperiodic_forward_avoids_postcritical hc (m:=n) hn
  rw[hx,ha]

end GeneralMultibrot.ActualNormalizedFilledEnd
