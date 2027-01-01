/- Compactness in the genuine multiplier-cylinder double covering.
The two real logarithmic radial coordinates are independent because
the multiplier-log real part is positive. In particular all quotient
representatives of a compact physical radius shell inside a compact
quotient annulus form a compact set without choosing a global log. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalAccessContour
public import GeneralMultibrot.ActualAKLSDoubleDeckDescent

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSAccessQuotient GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualAKLSContactQuotientGeometry
set_option maxHeartbeats 4500000

def quotient (v z:ℂ):ℂ:=exp (angularDeck*z/v)

def transverse (v:ℂ):ℂ:=quotient v angularDeck

def quotientTrace (v:ℂ)(S A:Set ℂ):Set ℂ:=
  quotient v '' (exp ⁻¹' S ∩ quotient v ⁻¹' A)

lemma quotient_continuous (v:ℂ):Continuous (quotient v):=by unfold quotient;fun_prop

lemma quotient_add (v z w:ℂ):quotient v (z+w)=quotient v z*quotient v w:=by
  unfold quotient
  rw [mul_add,add_div,exp_add]

lemma quotient_deck {v:ℂ}(hv:v≠0)(z:ℂ):quotient v (z+v)=quotient v z:=by
  rw [quotient_add]
  have he:quotient v v=1:=by unfold quotient;rw [mul_div_cancel_right₀ _ hv,exp_angularDeck]
  rw [he,mul_one]

lemma quotient_int_add (v z w:ℂ)(m:ℤ):quotient v (z+(m:ℂ)*w)=quotient v z*(quotient v w)^m:=by
  rw [quotient_add]
  unfold quotient
  rw [show angularDeck*((m:ℂ)*w)/v=(m:ℂ)*(angularDeck*w/v) by ring,exp_int_mul]

lemma quotient_eq_iff {v z w:ℂ}(hv:v≠0):quotient v z=quotient v w ↔ ∃m:ℤ,z=w+(m:ℂ)*v:=by
  constructor
  · intro h
    obtain ⟨m,hm⟩:=exp_eq_exp_iff_exists_int.1 h
    change angularDeck*z/v=angularDeck*w/v+(m:ℂ)*angularDeck at hm
    refine ⟨m,?_⟩
    apply mul_left_cancel₀ angularDeck_ne
    field_simp [hv] at hm
    linear_combination hm
  · rintro ⟨m,rfl⟩
    rw [quotient_int_add]
    have he:quotient v v=1:=by unfold quotient;rw [mul_div_cancel_right₀ _ hv,exp_angularDeck]
    rw [he,one_zpow,mul_one]

lemma angularDeck_re_zero:angularDeck.re=0:=by unfold angularDeck;norm_num [mul_re,mul_im]
lemma angularDeck_im_two_pi:angularDeck.im=2*Real.pi:=by unfold angularDeck;norm_num [mul_re,mul_im]

lemma quotient_coeff_im {v:ℂ}(hv:0<v.re):0<(angularDeck/v).im:=by
  have hv0:v≠0:=fun h=>by rw [h,zero_re] at hv;exact (lt_irrefl _ hv)
  rw [Complex.div_im,angularDeck_re_zero,angularDeck_im_two_pi]
  have hb:0<normSq v:=normSq_pos.2 hv0
  simp only [zero_mul,zero_div,sub_zero]
  exact div_pos (mul_pos Real.two_pi_pos hv) hb

lemma transverse_norm_lt_one {v:ℂ}(hv:0<v.re):0<‖transverse v‖∧‖transverse v‖<1:=by
  have hi:=quotient_coeff_im hv
  unfold transverse quotient
  rw [norm_exp,Real.exp_lt_one_iff]
  refine ⟨Real.exp_pos _,?_⟩
  rw [show angularDeck*angularDeck/v=(angularDeck/v)*angularDeck by ring,mul_re,
    angularDeck_re_zero,angularDeck_im_two_pi,mul_zero,zero_sub]
  exact neg_neg_of_pos (mul_pos hi Real.two_pi_pos)

lemma compact_exp_re_bound {S:Set ℂ}(hS:IsCompact S)(hS0:(0:ℂ)∉S):
    ∃C:ℝ,0≤C∧∀z:ℂ,exp z∈S→|z.re|≤C:=by
  have hSc:ContinuousOn (fun z:ℂ=>|Real.log ‖z‖|) S:=by
    intro z hz
    have hz0:z≠0:=fun he=>hS0 (he ▸ hz)
    exact ((Real.continuousAt_log (norm_ne_zero_iff.2 hz0)).comp continuous_norm.continuousAt).abs.continuousWithinAt
  obtain ⟨M,hM⟩:=(hS.image_of_continuousOn hSc).bddAbove
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro z hz
  have h:=hM (mem_image_of_mem (fun z:ℂ=>|Real.log ‖z‖|) hz)
  change |Real.log ‖exp z‖|≤M at h
  rw [norm_exp,Real.log_exp] at h
  exact h.trans (le_max_left _ _)

theorem actual_compact_quotient_trace {v:ℂ}(hv:0<v.re)
    {S A:Set ℂ}(hS:IsCompact S)(hS0:(0:ℂ)∉S)(hA:IsCompact A)(hA0:(0:ℂ)∉A):
    IsCompact (quotientTrace v S A):=by
  let W:=exp ⁻¹' S∩quotient v ⁻¹' A
  obtain ⟨B,hB,hRe⟩:=compact_exp_re_bound hS hS0
  obtain ⟨C,hC,hQ⟩:=compact_exp_re_bound hA hA0
  let k:=angularDeck/v
  have hk:0<k.im:=quotient_coeff_im hv
  let R:=B+(|k.re| * B+C)/k.im
  have hR:0≤R:=by dsimp [R];positivity
  have hWc:IsClosed W:=(hS.isClosed.preimage continuous_exp).inter (hA.isClosed.preimage (quotient_continuous v))
  have hWR:W⊆closedBall (0:ℂ) R:=by
    intro z hz
    have h₁:|z.re|≤B:=hRe z hz.1
    have hA':exp (k*z)∈A:=by
      have hp:quotient v z∈A:=hz.2
      simpa only [quotient,div_mul_eq_mul_div,k] using hp
    have h₂:|(k*z).re|≤C:=hQ _ hA'
    have hE:k.im*z.im=k.re*z.re-(k*z).re:=by rw [mul_re];ring
    have hIm:|z.im|≤(|k.re| * B+C)/k.im:=by
      rw [le_div_iff₀ hk]
      have he:|z.im| * k.im=|k.re*z.re-(k*z).re|:=by
        rw [←hE,abs_mul,abs_of_pos hk,mul_comm]
      rw [he]
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_mul,abs_neg];gcongr)
    have hNorm:‖z‖≤|z.re|+|z.im|:=norm_le_abs_re_add_abs_im z
    exact mem_closedBall_zero_iff.2 (hNorm.trans (add_le_add h₁ hIm))
  have hW:IsCompact W:=(isCompact_closedBall (0:ℂ) R).of_isClosed_subset hWc hWR
  exact hW.image (quotient_continuous v)

theorem actual_distinct_access_contour_translate {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a u u' x v:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)(hu':‖u'‖=1)
    {R:ℝ}{ψ:ℂ→ℂ}(hψ:InjOn ψ (ball x R))
    {L M:ℝ→ℂ}(hL:∀t,L (t+1)=L t+v)(hM:∀t,M (t+1)=M t+v)
    {T:ℝ}(hLo:∀t≤T,realRayTime d hd a u n t∈ball x R)
    (hMo:∀t≤T,realRayTime d hd a u' n t∈ball x R)
    (hLe:∀t≤T,exp (L t)=ψ (realRayTime d hd a u n t))
    (hMe:∀t≤T,exp (M t)=ψ (realRayTime d hd a u' n t))
    (hv:0<v.re){m:ℤ}{s t:ℝ}
    (hEq:quotient v (L s)=transverse v ^ m * quotient v (M t)):
    u=u' ∧ ∃j:ℤ,s=t+(j:ℝ)∧L s=M t+(m:ℂ)*angularDeck+(j:ℂ)*v:=by
  -- Main assertion is the actual ray phase identity. Quantitative
  -- deck uniqueness is recorded separately below when L=M.
  have hv0:v≠0:=fun h=>by rw [h,zero_re] at hv;exact (lt_irrefl _ hv)
  have he:quotient v (L s)=quotient v (M t+(m:ℂ)*angularDeck):=by
    rw [quotient_int_add];exact hEq.trans (mul_comm _ _)
  obtain ⟨j,hj⟩:∃j:ℤ,L s=M t+(m:ℂ)*angularDeck+(j:ℂ)*v:=(quotient_eq_iff hv0).1 he
  have hMj:=real_deck_shift hM j t
  obtain ⟨N,hN⟩:=exists_nat_gt (max (s-T) (t+(j:ℝ)-T))
  have hs:s-(N:ℝ)≤T:=by linarith [le_max_left (s-T) (t+(j:ℝ)-T)]
  have ht:t+(j:ℝ)-(N:ℝ)≤T:=by linarith [le_max_right (s-T) (t+(j:ℝ)-T)]
  have hS:=real_deck_shift hL (N:ℤ) (s-(N:ℝ))
  have hT:=real_deck_shift hM (N:ℤ) (t+(j:ℝ)-(N:ℝ))
  push_cast at hS hT
  rw [sub_add_cancel] at hS hT
  have hE:L (s-(N:ℝ))=M (t+(j:ℝ)-(N:ℝ))+(m:ℂ)*angularDeck:=by
    linear_combination hj-hS+hT-hMj
  have hExp:=congrArg exp hE
  rw [exp_add,show exp ((m:ℂ)*angularDeck)=1 from exp_eq_one_iff.2 ⟨m,by unfold angularDeck;ring⟩,
    mul_one,hLe _ hs,hMe _ ht] at hExp
  have hP:=hψ (hLo _ hs) (hMo _ ht) hExp
  have hPhi:=congrArg (globalPhi d hd a) hP
  change globalPhi d hd a (actualRay d hd a u (Real.exp (_*Real.log ((d:ℝ)^n))))=
    globalPhi d hd a (actualRay d hd a u' (Real.exp (_*Real.log ((d:ℝ)^n)))) at hPhi
  unfold actualRay at hPhi
  rw [ray_phi hd (globalChart d hd) ha hu (Real.exp_pos _),
    ray_phi hd (globalChart d hd) ha hu' (Real.exp_pos _)] at hPhi
  have hnEq:=congrArg norm hPhi
  rw [norm_mul,norm_mul,hu,hu',mul_one,mul_one, norm_real,norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le] at hnEq
  have heq:=congrArg (fun r:ℝ=>(r:ℂ)) hnEq
  rw [heq] at hPhi
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hTimes:=mul_right_cancel₀ (Real.log_pos hD).ne' (Real.exp_injective (Real.exp_injective hnEq))
  exact ⟨mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') hPhi,j,by linarith,hj⟩

end GeneralMultibrot.ActualAKLSContactQuotientGeometry
