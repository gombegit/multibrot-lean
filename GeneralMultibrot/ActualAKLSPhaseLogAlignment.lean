/- A single exact phase lift can be calibrated on the entire
punctured child continuum, including arbitrarily disconnected local
traces at a shared repelling mark. Take the physical slit-sector
logarithms of the globally extended actual local coordinates, and
use genuine noncut connectedness before restricting to the germ.
The true multiplier deck is independently forced by the invariant
access winding argument. -/
module
public import GeneralMultibrot.ActualAKLSNestedLogNormalization
public import GeneralMultibrot.ActualAKLSLocalContactWindingBundle
public import GeneralMultibrot.ActualSectorSimplyConnected
public import GeneralMultibrot.PrimitiveAccessExhaustion
public import GeneralMultibrot.ActualAKLSContactQuotientGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSNestedLogNormalization GeneralMultibrot.ActualAKLSLogFragment
open GeneralMultibrot.ActualInvariantAccessWinding GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.PrimitiveAccessExhaustion
namespace GeneralMultibrot.ActualAKLSPhaseLogAlignment
set_option maxHeartbeats 4500000

theorem actual_slit_coordinate_log {U:Set ℂ}(hU:IsOpen U)(hUs:IsSimplyConnected U)
    (hUn:U.Nonempty){A:ℂ→ℂ}(hA:ContinuousOn A U)(hAn:∀z∈U,A z≠0):
    ∃L:ℂ→ℂ,ContinuousOn L U∧∀z∈U,exp (L z)=A z:=by
  letI:SimplyConnectedSpace U:=hUs
  letI:LocallyPathConnectedSpace U:=hU.locallyPathConnectedSpace
  obtain ⟨x,hx⟩:=hUn
  obtain ⟨L,hLc,hLE⟩:=GeneralMultibrot.ParamRays.Side.exists_lift
    (F:=fun z:U=>A z) hA.restrict (fun z=>hAn _ z.2) ⟨x,hx⟩
  classical
  let F(z:ℂ):ℂ:=if h:z∈U then L ⟨z,h⟩ else 0
  have hF:∀z:U,F z=L z:=fun z=>by dsimp [F];rw [dif_pos z.2]
  refine ⟨F,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.2
    exact hLc.congr (fun z=>(hF z).symm)
  · intro z hz
    change exp (F (⟨z,hz⟩:U))=A z
    rw [hF,hLE]

theorem actual_connected_phase_log_lift {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {K:Set ℂ}(hK:IsPreconnected K)(hKn:K.Nonempty)
    {A B:ℂ→ℂ}(hA:ContinuousOn A K)(hB:ContinuousOn B K)
    (hAB:∀z∈K,exp (B z)=H (exp (A z))):
    ∃E:ℂ→ℂ,Continuous E∧(∀z,exp (E z)=H (exp z))∧
      ∀z∈K,E (A z)=B z:=by
  obtain ⟨F,hFE,_⟩:=actual_QC_has_global_exp_lift hH hH0
  obtain ⟨x,hx⟩:=hKn
  let c:=B x-F (A x)
  have hc:exp c=1:=by
    have he:exp (B x)=exp (F (A x)):=(hAB _ hx).trans (hFE _).symm
    dsimp [c];rw [exp_sub,he,div_self (exp_ne_zero _)]
  let E:=fun z:ℂ=>F z+c
  have hEc:Continuous E:=F.continuous.add continuous_const
  have hEE(z:ℂ):exp (E z)=H (exp z):=by dsimp [E];rw [exp_add,hFE,hc,mul_one]
  refine ⟨E,hEc,hEE,?_⟩
  intro z hz
  have he:=log_unique hK (hEc.continuousOn.comp hA (mapsTo_univ _ _)) hB
    (L₁:=E∘A) (L₂:=B) (fun w hw=>by change exp (E (A w))=exp (B w);rw [hEE,hAB _ hw]) hx hz
  change E (A z)-E (A x)=B z-B x at he
  have hEx:E (A x)=B x:=by dsimp [E,c];ring
  rw [hEx] at he;linear_combination he

theorem actual_phase_log_lift_germ {H₀ H:ℂ→ℂ}{bH₀ bH:NoWanderingDomains.BeltramiCoeff}
    (hH₀:NoWanderingDomains.IsQCAnalytic H₀ bH₀)(hH₀0:H₀ 0=0)
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    (hEq:H=ᶠ[𝓝 (0:ℂ)]H₀)
    {K:Set ℂ}(hK:IsPreconnected K)(hKn:K.Nonempty)
    {A B:ℂ→ℂ}(hA:ContinuousOn A K)(hB:ContinuousOn B K)
    (hAB:∀z∈K,exp (B z)=H₀ (exp (A z))):
    ∃E:ℂ→ℂ,Continuous E∧(∀z,exp (E z)=H (exp z))∧
      ∃r>0,∀z∈K,‖exp (A z)‖<r→E (A z)=B z:=by
  obtain ⟨E₀,hE₀c,hE₀E,hMatch⟩:=actual_connected_phase_log_lift hH₀ hH₀0 hK hKn hA hB hAB
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.1 hEq
  have hHne(z:ℂ)(hz:z≠0):H z≠0:=fun he=>hz (hH.1.1.injective (he.trans hH0.symm))
  obtain ⟨E,hEc,hEE,hSame⟩:=actual_exp_lift_match_disk hH.1.1.continuous hHne hE₀c hE₀E hr hBall
  exact ⟨E,hEc,hEE,r,hr,fun z hz h=> (hSame _ (mem_ball_zero_iff.2 h)).trans (hMatch z hz)⟩

/-- The homothetic phase comparison and the genuine target access
have exactly the same multiplier logarithm; a shear by the angular
deck is excluded using the connected target continuum. -/
theorem actual_phase_comparison_deck {H E:ℂ→ℂ}{u v:ℂ}
    (hEc:Continuous E)(hEE:∀z,exp (E z)=H (exp z))
    (hHom:∀z,H (exp u*z)=exp v*H z)
    {L M:ℝ→ℂ}(hL:Continuous L)(hM:Continuous M)
    (hLS:∀t,L (t+1)=L t+u)(hMS:∀t,M (t+1)=M t+v)(hv:0<v.re)
    {K:Set ℂ}(hK:IsPreconnected K)(h0:(0:ℂ)∈K)
    {p:ℂ}(hp:p∈K)(hp0:p≠0){T:ℝ}
    (hAvoid:∀t≤T,exp (E (L t))∉K)(hAvoidM:∀t≤T,exp (M t)∉K):
    ∀z,E (z+u)=E z+v:=by
  have hExp(z:ℂ):exp (E (z+u))=exp (E z+v):=by rw [hEE,exp_add,mul_comm,hHom,exp_add,hEE,mul_comm]
  have hInc:=continuous_log_increment hEc hExp
  let w:=E u-E 0
  have hwE(z:ℂ):E (z+u)=E z+w:=by have he:=hInc z;dsimp [w];linear_combination he
  have hw:exp w=exp v:=by
    dsimp [w];rw [exp_sub,show exp (E u)=exp (E 0+v) by simpa using hExp 0,
      exp_add,mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have hwr:w.re=v.re:=Real.exp_injective (by rw [←norm_exp,←norm_exp,hw])
  have hS:∀t,(E ∘ L) (t+1)=(E ∘ L) t+w:=by intro t;change E (L (t+1))=E (L t)+w;rw [hLS,hwE]
  have he:w=v:=actual_invariant_access_log_deck (hEc.comp hL) hM hS hMS
    (by rw [hwr];exact hv) hwr hw hK h0 hp hp0 hAvoid hAvoidM
  exact fun z=>he ▸ hwE z

theorem actual_constant_scale_on_connected_gap {a:ℂ}(ha0:0<‖a‖)(ha:‖a‖<1)
    {K:Set ℂ}(hK:IsPreconnected K)(hKn:K.Nonempty)
    {P Q:ℂ→ℂ}(hP:ContinuousOn P K)(hQ:ContinuousOn Q K)
    (hP0:∀z∈K,P z≠0)(hQ0:∀z∈K,Q z≠0)
    (hDeck:∀z∈K,∃m:ℤ,P z=a^m*Q z):
    ∃m:ℤ,∀z∈K,P z=a^m*Q z:=by
  let f(z:ℂ):ℝ:=Real.log (‖P z‖/‖Q z‖)/Real.log ‖a‖
  have hlog:Real.log ‖a‖≠0:=(Real.log_neg ha0 ha).ne
  have hPos(z:ℂ)(hz:z∈K):0<‖P z‖/‖Q z‖:=div_pos (norm_pos_iff.2 (hP0 z hz)) (norm_pos_iff.2 (hQ0 z hz))
  have hf:ContinuousOn f K:=by
    apply ContinuousOn.div_const
    exact (hP.norm.div hQ.norm (fun z hz=>norm_ne_zero_iff.2 (hQ0 z hz))).log
      (fun z hz=>(hPos z hz).ne')
  have hLift(z:ℂ)(hz:z∈K)(m:ℤ)(hm:P z=a^m*Q z):f z=(m:ℝ):=by
    dsimp [f]
    rw [hm,norm_mul,norm_zpow,mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (hQ0 z hz)),Real.log_zpow,
      mul_div_cancel_right₀ _ hlog]
  have hInt(z:ℂ)(hz:z∈K):∃m:ℤ,f z=(m:ℝ):=by
    obtain ⟨m,hm⟩:=hDeck z hz
    exact ⟨m,hLift z hz m hm⟩
  obtain ⟨x,hx⟩:=hKn
  obtain ⟨m,hm⟩:=hDeck x hx
  refine ⟨m,?_⟩
  intro z hz
  obtain ⟨j,hj⟩:=hDeck z hz
  have he:=integer_continuous_constant hK hf hInt hz hx
  rw [hLift z hz j hj,hLift x hx m hm] at he
  have h:j=m:=by exact_mod_cast he
  rwa [h] at hj

end GeneralMultibrot.ActualAKLSPhaseLogAlignment
