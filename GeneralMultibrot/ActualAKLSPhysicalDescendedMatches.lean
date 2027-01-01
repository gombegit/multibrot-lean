/- Recover literal physical ray-time equality and near-shell
germ agreement from the correctly calibrated sewn quotient lift.
Integer choices of fundamental contour translate disappear only
after the true physical angular deck has been restored. -/
module
public import GeneralMultibrot.ActualAKLSReverseMultiplierQuotient
public import GeneralMultibrot.ActualAKLSForwardMultiplierQuotient
public import GeneralMultibrot.ActualAKLSContactQuotientGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSLogCollarCalibration
open GeneralMultibrot.ActualAKLSReverseMultiplierQuotient GeneralMultibrot.ActualAKLSForwardMultiplierQuotient
open GeneralMultibrot.ActualAKLSContactQuotientGeometry
namespace GeneralMultibrot.ActualAKLSPhysicalDescendedMatches
set_option maxHeartbeats 4500000

theorem actual_reverse_ray_time_match {H N:ℂ→ℂ}{u v:ℂ}(hu:u≠0)(hv:v≠0)
    (hHE:∀z,H (exp z)=exp ((v/angularDeck)*N (angularDeck*z/u)))
    (hTrans:∀z,N (z+transverseLog u)=N z+transverseLog v)
    {a b:ℂ}{j k:ℤ}
    (hLog:N (angularDeck*a/u+(j:ℂ)*transverseLog u)=angularDeck*b/v+(k:ℂ)*transverseLog v):
    H (exp a)=exp b:=by
  rw [hHE]
  have h:=int_deck_shift hTrans j (angularDeck*a/u)
  have he:N (angularDeck*a/u)=angularDeck*b/v+((k-j:ℤ):ℂ)*transverseLog v:=by
    push_cast
    linear_combination hLog-h
  rw [he]
  have hx:(v/angularDeck)*(angularDeck*b/v+((k-j:ℤ):ℂ)*transverseLog v)=b+((k-j:ℤ):ℂ)*angularDeck:=by
    unfold transverseLog
    field_simp [hv,angularDeck_ne]
  rw [hx,exp_add,exp_int_deck,mul_one]

theorem actual_reverse_quotient_local_match {H N G E:ℂ→ℂ}
    {u v:ℂ}(hu:u≠0)(hv:v≠0)
    (hHE:∀z,H (exp z)=exp ((v/angularDeck)*N (angularDeck*z/u)))
    (hGE:∀z,exp (E z)=G (exp z))
    {O:Set ℂ}(hO:IsOpen O)(hN:∀z,exp z∈O→N z=quotientLift u v E z)
    {w l:ℂ}(hl:exp l=w)(hw:quotient u l∈O):
    H=ᶠ[𝓝 w]G:=by
  obtain ⟨L,hL,hL0,_,_,hLE⟩:=exists_local_inverse (show AnalyticAt ℂ exp l by fun_prop) hl (hasDerivAt_exp l) (exp_ne_zero l)
  have hC:ContinuousAt (fun z=>quotient u (L z)) w:=(quotient_continuous u).continuousAt.comp hL.continuousAt
  have hNear:∀ᶠ z in 𝓝 w,quotient u (L z)∈O:=hC.eventually (hO.mem_nhds (by change quotient u (L w)∈O;rw [hL0];exact hw))
  filter_upwards [hLE,hNear] with z hz hO'
  have he:N (angularDeck*L z/u)=quotientLift u v E (angularDeck*L z/u):=
    hN _ hO'
  have hIdent:u*(angularDeck*L z/u)/angularDeck=L z:=by field_simp [hu,angularDeck_ne]
  calc
    H z=H (exp (L z)):=congrArg H hz.symm
    _=exp ((v/angularDeck)*N (angularDeck*L z/u)):=hHE _
    _=exp (E (L z)):=by rw [he,quotientLift,hIdent];congr 1;field_simp [hv,angularDeck_ne]
    _=G z:=by rw [hGE,hz]

end GeneralMultibrot.ActualAKLSPhysicalDescendedMatches
