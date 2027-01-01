/- True analytic angle-side transfer. Calibrate the local logarithm
of the physical linearizing coordinate at a known real ray time,
then identify its quotient holomorphically on a complex neighborhood.
An imaginary-positive time is exactly the inner side of its quotient
Jordan disk and the increasing physical external angle. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalQuotientRep
public import GeneralMultibrot.ActualAKLSCommonCriticalSide
public import GeneralMultibrot.ActualSectorJordanApproach

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSAccessQuotient
open GeneralMultibrot.UnboundedPLYLin GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualAKLSCommonCriticalSide
namespace GeneralMultibrot.ActualAKLSAccessSideLocal
set_option maxHeartbeats 4500000

theorem actual_local_complex_access_quotient {v:ℂ}{T:ℝ}{R:ℝ}(hR:0<R)
    {η F:ℂ→ℂ}(hη:DifferentiableOn ℂ η (ball (T:ℂ) R))
    (hη0:∀z∈ball (T:ℂ) R,η z≠0)(hF:DifferentiableOn ℂ F (ball (T:ℂ) R))
    {L:ℝ→ℂ}(hLc:Continuous L)
    (hA:∀t:ℝ,|t-T|<R→η (t:ℂ)=exp (L t))
    (hC:∀t:ℝ,|t-T|<R→F (t:ℂ)=quotient v (L t)):
    ∃ℓ:ℂ→ℂ,DifferentiableOn ℂ ℓ (ball (T:ℂ) R)∧
      (∀z∈ball (T:ℂ) R,exp (ℓ z)=η z)∧
      (∀z∈ball (T:ℂ) R,quotient v (ℓ z)=F z)∧
      ∀t:ℝ,|t-T|<R→ℓ (t:ℂ)=L t:=by
  let U:=ball (T:ℂ) R
  have hT:(T:ℂ)∈U:=mem_ball_self hR
  obtain ⟨G,hG,hGE⟩:=exists_log isOpen_ball (convex_ball (T:ℂ) R) ⟨(T:ℂ),hT⟩ hη hη0
  let c:=L T-G (T:ℂ)
  have hC0:exp c=1:=by
    dsimp [c]
    rw [exp_sub,hGE _ hT,hA T (by simpa using hR),div_self (exp_ne_zero _)]
  let ℓ:ℂ→ℂ:=fun z=>G z+c
  have hℓ:DifferentiableOn ℂ ℓ U:=hG.add (differentiableOn_const c)
  have hExp(z:ℂ)(hz:z∈U):exp (ℓ z)=η z:=by dsimp [ℓ];rw [exp_add,hGE _ hz,hC0,mul_one]
  have hL₀:ℓ (T:ℂ)=L T:=by dsimp [ℓ,c];ring
  let I₀:=Ioo (T-R) (T+R)
  have hUreal(t:ℝ)(ht:t∈I₀):(t:ℂ)∈U:=by
    rw [mem_ball,dist_eq_norm,←ofReal_sub,norm_real,Real.norm_eq_abs]
    exact abs_lt.2 ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hReal(t:ℝ)(ht:|t-T|<R):ℓ (t:ℂ)=L t:=by
    have hI:t∈I₀:=⟨by linarith [(abs_lt.1 ht).1],by linarith [(abs_lt.1 ht).2]⟩
    have hEq:=log_unique (S:=I₀) isPreconnected_Ioo
      (L₁:=fun t:ℝ=>ℓ (t:ℂ)) (L₂:=L)
      (hℓ.continuousOn.comp continuous_ofReal.continuousOn hUreal) hLc.continuousOn
      (fun s hs=>by rw [hExp _ (hUreal s hs),hA s (abs_lt.2 ⟨by linarith [hs.1],by linarith [hs.2]⟩)])
      (show T∈I₀ from ⟨by linarith,by linarith⟩) hI
    change ℓ (t:ℂ)-ℓ (T:ℂ)=L t-L T at hEq
    rw [hL₀] at hEq
    linear_combination hEq
  have hQ:DifferentiableOn ℂ (quotient v∘ℓ) U:=Complex.differentiable_exp.differentiableOn.comp
    ((hℓ.const_mul angularDeck).div_const v) (mapsTo_univ _ _)
  have hFreq:∃ᶠ z:ℂ in 𝓝[≠] (T:ℂ),(quotient v∘ℓ) z=F z:=by
    have hTR:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] T) (𝓝[≠] (T:ℂ)):=by
      refine tendsto_nhdsWithin_iff.2 ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun he=>ht (ofReal_injective he)
    have hEv:∀ᶠ t in 𝓝[≠] T,|t-T|<R:=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds T hR) |>.mono
        (fun t ht=>by simpa [Real.dist_eq] using ht)
    refine hTR.frequently (hEv.mono ?_).frequently
    intro t ht
    change quotient v (ℓ (t:ℂ))=F (t:ℂ)
    rw [hReal t ht,hC t ht]
  have hEq:= (hQ.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hF.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hT hFreq
  exact ⟨ℓ,hℓ,hExp,hEq,hReal⟩

def complexRayTime (d:ℕ)(hd:2≤d)(a:ℂ)(n:ℕ)(A:ℝ)(z:ℂ):ℂ:=
  logRay d hd a (exp (z*(Real.log ((d:ℝ)^n):ℂ))+angularDeck*(A:ℂ))

lemma actual_complexRayTime_real {d n:ℕ}(hd:2≤d){a:ℂ}(A t:ℝ):
    complexRayTime d hd a n A (t:ℂ)=realRayTime d hd a (phaseAngle A) n t:=by
  unfold complexRayTime logRay realRayTime actualRay rayPt
  rw [←ofReal_mul,←ofReal_exp,exp_add,←ofReal_exp]
  congr 2
  unfold phaseAngle angularDeck
  congr 1
  push_cast;ring

theorem actual_complex_ray_quotient_local {d n:ℕ}(hd:2≤d)(hn:0<n){a x v:ℂ}
    (ha:a∈multibrotSet d){A:ℝ}{r h:ℝ}(hr:0<r)(hh:0<h)
    {ψ Q:ℂ→ℂ}(hψ:DifferentiableOn ℂ ψ (ball x r))(hψI:InjOn ψ (ball x r))(hψ0:ψ x=0)
    (hx:x∈filledJuliaSet d a)
    (hQ:DifferentiableOn ℂ Q (annularBand h))
    {L:ℝ→ℂ}(hLc:Continuous L)
    (hCal:∀t:ℝ,Q (exp (angularDeck*(t:ℂ)))=quotient v (L t))
    {T T₀:ℝ}(hT:T<T₀)(hLE:∀t≤T₀,exp (L t)=ψ (realRayTime d hd a (phaseAngle A) n t))
    (hRT:realRayTime d hd a (phaseAngle A) n T∈ball x r):
    ∃δ>0,∃ℓ:ℂ→ℂ,ContinuousOn ℓ (ball (T:ℂ) δ)∧
      (∀z∈ball (T:ℂ) δ,complexRayTime d hd a n A z∈ball x r)∧
      (∀z∈ball (T:ℂ) δ,exp (ℓ z)=ψ (complexRayTime d hd a n A z))∧
      ∀z∈ball (T:ℂ) δ,quotient v (ℓ z)=Q (exp (angularDeck*z)):=by
  let D:ℝ:=(d:ℝ)^n
  let ζ(z:ℂ):ℂ:=exp (z*(Real.log D:ℂ))+angularDeck*(A:ℂ)
  let S:Set ℂ:={z|0<(ζ z).re}
  have hζ:Differentiable ℂ ζ:=by dsimp [ζ];fun_prop
  have hSo:IsOpen S:=isOpen_lt continuous_const (continuous_re.comp hζ.continuous)
  have hReal(t:ℝ): (t:ℂ)∈S:=by
    change 0<(ζ (t:ℂ)).re
    change 0<(exp ((t:ℂ)*(Real.log D:ℂ))+angularDeck*(A:ℂ)).re
    have hd0:angularDeck.re=0:=by unfold angularDeck;norm_num [mul_re,mul_im]
    have he:(exp ((t:ℂ)*(Real.log D:ℂ))).re=Real.exp (t*Real.log D):=by rw [←ofReal_mul,←ofReal_exp,ofReal_re]
    rw [add_re,he,mul_re,hd0,ofReal_im,zero_mul,mul_zero,sub_self,add_zero]
    exact Real.exp_pos _
  let B:=complexRayTime d hd a n A
  have hB:DifferentiableOn ℂ B S:=logRay_differentiableOn hd hSo (differentiableOn_const a)
    hζ.differentiableOn (fun z hz=>by rw [greenPotential_zero_of_mem hd ha];exact hz)
  let O:=S∩B⁻¹' ball x r
  have hO:IsOpen O:=hB.continuousOn.isOpen_inter_preimage hSo isOpen_ball
  have hTO:(T:ℂ)∈O:=⟨hReal T,by change complexRayTime d hd a n A (T:ℂ)∈ball x r;rw [actual_complexRayTime_real];exact hRT⟩
  let U:={z:ℂ|exp (angularDeck*z)∈annularBand h}
  have hU:IsOpen U:=(annularBand_open h).preimage (by fun_prop)
  have hTU:(T:ℂ)∈U:=by
    have hNorm:‖exp (angularDeck*(T:ℂ))‖=1:=by rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im]
    change exp (angularDeck*(T:ℂ))∈annularBand h
    unfold annularBand;rw [mem_setOf_eq,hNorm]
    exact ⟨Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 hh)),Real.one_lt_exp_iff.2 (by positivity)⟩
  obtain ⟨ε,hε,hSub⟩:=Metric.isOpen_iff.1 (hO.inter hU) (T:ℂ) ⟨hTO,hTU⟩
  let δ:=min (ε/2) ((T₀-T)/2)
  have hδ:0<δ:=lt_min (half_pos hε) (half_pos (sub_pos.2 hT))
  have hDO:ball (T:ℂ) δ⊆O∩U:=(ball_subset_ball (min_le_left _ _ |>.trans (half_le_self hε.le))).trans hSub
  let η:=ψ∘B
  have hη:DifferentiableOn ℂ η (ball (T:ℂ) δ):=hψ.comp (hB.mono (fun z hz=>(hDO hz).1.1))
    (fun z hz=>(hDO hz).1.2)
  have hη0(z:ℂ)(hz:z∈ball (T:ℂ) δ):η z≠0:=by
    intro he
    have hZ:B z=x:=hψI (hDO hz).1.2 (mem_ball_self hr) (he.trans hψ0.symm)
    have hp:greenPotential d a 0<greenPotential d a (B z):=logRay_domain hd
      (by rw [greenPotential_zero_of_mem hd ha];exact (hDO hz).1.1)
    rw [hZ,greenPotential_zero_of_mem hd ha,greenPotential_zero_of_mem_filled hd hx] at hp
    exact (lt_irrefl _ hp)
  let F(z:ℂ):ℂ:=Q (exp (angularDeck*z))
  have hF:DifferentiableOn ℂ F (ball (T:ℂ) δ):=hQ.comp (by fun_prop) (fun z hz=>(hDO hz).2)
  have hA(t:ℝ)(ht:|t-T|<δ):η (t:ℂ)=exp (L t):=by
    change ψ (complexRayTime d hd a n A (t:ℂ))=_
    rw [actual_complexRayTime_real,hLE t (by dsimp [δ] at ht;linarith [min_le_right (ε/2) ((T₀-T)/2),(abs_lt.1 ht).2])]
  obtain ⟨ℓ,hℓ,hExp,hEq,_⟩:=actual_local_complex_access_quotient hδ hη hη0 hF hLc hA (fun t _=>hCal t)
  exact ⟨δ,hδ,ℓ,hℓ.continuousOn,fun z hz=>(hDO hz).1.2,hExp,hEq⟩

end GeneralMultibrot.ActualAKLSAccessSideLocal
