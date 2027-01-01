/- The two actual physical angular sides of a true periodic ray
have representatives on the corresponding interior/exterior side
of its positively oriented analytic quotient contour. -/
module
public import GeneralMultibrot.ActualAKLSAccessSideLocal
public import GeneralMultibrot.ActualAKLSLogCollarCalibration
public import GeneralMultibrot.ActualDynamicalRaySectors

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSAccessSideLocal GeneralMultibrot.ActualAKLSLogCollarCalibration
namespace GeneralMultibrot.ActualAKLSAccessSideSamples
set_option maxHeartbeats 5000000

lemma actual_complex_ray_time_physical_strip {d n:ℕ}(hd:2≤d){a:ℂ}(A T y:ℝ):
    let l:=Real.log ((d:ℝ)^n)
    let b:=Real.exp (T*l)
    complexRayTime d hd a n A ((T:ℂ)+I*(y:ℂ))=
      physicalStrip hd a (b*Real.cos (y*l),A+b*Real.sin (y*l)/(2*Real.pi)):=by
  let l:=Real.log ((d:ℝ)^n)
  let b:=Real.exp (T*l)
  change complexRayTime d hd a n A ((T:ℂ)+I*(y:ℂ))=
    physicalStrip hd a (b*Real.cos (y*l),A+b*Real.sin (y*l)/(2*Real.pi))
  have hRe:(((T:ℂ)+I*(y:ℂ))*(l:ℂ)).re=T*l:=by
    simp only [mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,zero_sub,mul_one,add_zero,zero_add,sub_self]
  have hIm:(((T:ℂ)+I*(y:ℂ))*(l:ℂ)).im=y*l:=by
    simp only [mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,zero_sub,mul_one,one_mul,add_zero,zero_add,sub_self]
  unfold complexRayTime logRay physicalStrip stripExp
  congr 2
  change exp (((T:ℂ)+I*(y:ℂ))*(l:ℂ))+angularDeck*(A:ℂ)=
    stripComplex (b*Real.cos (y*l),A+b*Real.sin (y*l)/(2*Real.pi))
  apply Complex.ext
  · rw [add_re,exp_re,hRe,hIm,mul_re,angularDeck_re_zero,ofReal_im,zero_mul,mul_zero,sub_self,add_zero]
    rfl
  · rw [add_im,exp_im,hRe,hIm,mul_im,angularDeck_re_zero,angularDeck_im_two_pi,ofReal_im,ofReal_re,zero_mul,zero_add]
    change b*Real.sin (y*l)+(2*Real.pi)*A=2*Real.pi*(A+b*Real.sin (y*l)/(2*Real.pi))
    field_simp [Real.two_pi_pos.ne']
    ring

theorem actual_both_access_side_samples {d n:ℕ}(hd:2≤d) (hn:0<n)
    {a x v:ℂ}(ha:a∈multibrotSet d){A:ℝ}{r h ε:ℝ}(hr:0<r) (hh:0<h) (hε:0<ε)
    {ψ Q:ℂ→ℂ}(hψ:DifferentiableOn ℂ ψ (ball x r)) (hψI:InjOn ψ (ball x r)) (hψ0:ψ x=0)
    (hx:x∈filledJuliaSet d a) (hQ:DifferentiableOn ℂ Q (annularBand h))
    {L:ℝ→ℂ}(hLc:Continuous L)
    (hCal:∀t:ℝ,Q (exp (angularDeck*(t:ℂ)))=quotient v (L t))
    {T T₀:ℝ}(hT:T<T₀) (hLE:∀t≤T₀,exp (L t)=ψ (realRayTime d hd a (phaseAngle A) n t))
    (hRT:realRayTime d hd a (phaseAngle A) n T∈ball x r)
    (F:ℂ≃ₜℂ){h₀:ℝ}(hh₀:0<h₀) (m:ℤ)
    (hF:∀w∈annularBand h₀,F w=transverse v^m*Q w)
    {W:Set ℂ}(hWo:IsOpen W) (hW:F (exp (angularDeck*(T:ℂ)))∈W):
    (∃z l:ℂ,z∈ball x r∧z∈exteriorSector hd a A (A+ε)∧exp l=ψ z∧
      quotient v l∈W∩F '' ball (0:ℂ) 1)∧
    ∃z l:ℂ,z∈ball x r∧z∈exteriorSector hd a (A-ε) A∧exp l=ψ z∧
      quotient v l∈W∧quotient v l∉F '' closedBall (0:ℂ) 1:=by
  obtain ⟨δ,hδ,J,_,hJB,hJE,hJQ⟩:=actual_complex_ray_quotient_local hd hn ha hr hh
    hψ hψI hψ0 hx hQ hLc hCal hT hLE hRT
  let D:ℝ:=(d:ℝ)^n
  let l:=Real.log D
  have hD:1<D:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hl:0<l:=Real.log_pos hD
  let b:=Real.exp (T*l)
  have hb:0<b:=Real.exp_pos _
  let E(s:ℝ):ℂ:=F (exp (angularDeck*((T:ℂ)+I*(s:ℂ))))
  have hE:Continuous E:=F.continuous.comp (by fun_prop)
  have hE0:E 0∈W:=by simpa [E] using hW
  obtain ⟨ω,hω,hωW⟩:=Metric.mem_nhds_iff.1 (hE.continuousAt.preimage_mem_nhds (hWo.mem_nhds hE0))
  let y:ℝ:=min (min δ ω) (min h₀ (min ((Real.pi/2)/l) ((2*Real.pi*ε)/(b*l))))/2
  have hy:0<y:=half_pos (lt_min (lt_min hδ hω) (lt_min hh₀ (lt_min (div_pos Real.pi_div_two_pos hl)
    (div_pos (mul_pos Real.two_pi_pos hε) (mul_pos hb hl)))))
  have hyδ:y<δ:=lt_of_lt_of_le (half_lt_self (by dsimp [y] at hy;linarith)) ((min_le_left _ _).trans (min_le_left _ _))
  have hyω:y<ω:=lt_of_lt_of_le (half_lt_self (by dsimp [y] at hy;linarith))
    ((min_le_left _ _).trans (min_le_right _ _))
  have hyh:y<h₀:=lt_of_lt_of_le (half_lt_self (by dsimp [y] at hy;linarith))
    ((min_le_right _ _).trans (min_le_left _ _))
  have hyπ:y<(Real.pi/2)/l:=lt_of_lt_of_le (half_lt_self (by dsimp [y] at hy;linarith))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hyε:y<(2*Real.pi*ε)/(b*l):=lt_of_lt_of_le (half_lt_self (by dsimp [y] at hy;linarith))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hyL:0<y*l:=mul_pos hy hl
  have hyLπ:y*l<Real.pi/2:=(lt_div_iff₀ hl).1 hyπ
  have hDepth:0<b*Real.cos (y*l):=mul_pos hb (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hyLπ⟩)
  have hAng:0<b*Real.sin (y*l)/(2*Real.pi):=div_pos
    (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hyL (hyLπ.trans (half_lt_self Real.pi_pos)))) Real.two_pi_pos
  have hAngε:b*Real.sin (y*l)/(2*Real.pi)<ε:=by
    apply (div_lt_iff₀ Real.two_pi_pos).2
    have he: y*(b*l)<2*Real.pi*ε:=(lt_div_iff₀ (mul_pos hb hl)).1 hyε
    have heq:b*(y*l)=y*(b*l):=by ring
    rw [mul_comm ε]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le hyL.le) hb.le).trans_lt (heq.symm ▸ he)
  let zPlus:ℂ:=(T:ℂ)+I*(y:ℂ)
  let zMinus:ℂ:=(T:ℂ)+I*(-y:ℝ)
  have hZp:zPlus∈ball (T:ℂ) δ:=by rw [mem_ball,dist_eq_norm];dsimp [zPlus];rw [add_sub_cancel_left,norm_mul,norm_I,norm_real,Real.norm_of_nonneg hy.le,one_mul];exact hyδ
  have hZm:zMinus∈ball (T:ℂ) δ:=by rw [mem_ball,dist_eq_norm];dsimp [zMinus];rw [add_sub_cancel_left,norm_mul,norm_I,norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hy,one_mul];exact hyδ
  let p:=complexRayTime d hd a n A zPlus
  let q:=complexRayTime d hd a n A zMinus
  have hp:p∈exteriorSector hd a A (A+ε):=by
    refine ⟨(b*Real.cos (y*l),A+b*Real.sin (y*l)/(2*Real.pi)),⟨hDepth,by constructor <;> linarith⟩,?_⟩
    exact (actual_complex_ray_time_physical_strip (n:=n) hd A T y).symm
  have hq:q∈exteriorSector hd a (A-ε) A:=by
    refine ⟨(b*Real.cos (y*l),A-b*Real.sin (y*l)/(2*Real.pi)),⟨hDepth,by constructor <;> linarith⟩,?_⟩
    have he:=actual_complex_ray_time_physical_strip (n:=n) hd (a:=a) A T (-y)
    dsimp only at he
    rw [neg_mul,Real.cos_neg,Real.sin_neg] at he
    rw [show A+Real.exp (T*Real.log ((d:ℝ)^n)) * -Real.sin (y*Real.log ((d:ℝ)^n))/(2*Real.pi)=
      A-b*Real.sin (y*l)/(2*Real.pi) by dsimp [b,l,D];ring] at he
    exact he.symm
  let ep:=exp (angularDeck*zPlus)
  let eq:=exp (angularDeck*zMinus)
  have hNp:‖ep‖=Real.exp (-(2*Real.pi*y)):=by
    dsimp [ep,zPlus];rw [norm_exp,mul_re,angularDeck_re_zero,angularDeck_im_two_pi];simp [mul_im]
  have hNm:‖eq‖=Real.exp (2*Real.pi*y):=by
    dsimp [eq,zMinus];rw [norm_exp,mul_re,angularDeck_re_zero,angularDeck_im_two_pi];simp [mul_im]
  have hBp:ep∈annularBand h₀:=by
    unfold annularBand
    rw [mem_setOf_eq,hNp,Real.exp_lt_exp,Real.exp_lt_exp]
    constructor <;> nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.2 hyh),mul_pos Real.pi_pos hy]
  have hBm:eq∈annularBand h₀:=by
    unfold annularBand
    rw [mem_setOf_eq,hNm,Real.exp_lt_exp,Real.exp_lt_exp]
    constructor <;> nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.2 hyh),mul_pos Real.pi_pos hy]
  have hDisk:ep∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,hNp,Real.exp_lt_one_iff];exact neg_lt_zero.2 (mul_pos Real.two_pi_pos hy)
  have hOut:eq∉closedBall (0:ℂ) 1:=by rw [mem_closedBall_zero_iff,hNm,not_le,Real.one_lt_exp_iff];exact mul_pos Real.two_pi_pos hy
  let J'(z:ℂ):ℂ:=J z+(m:ℂ)*angularDeck
  have hX(z:ℂ) (hz:z∈ball (T:ℂ) δ):exp (J' z)=ψ (complexRayTime d hd a n A z):=by
    dsimp [J'];rw [exp_add,exp_int_deck,mul_one,hJE _ hz]
  have hQ'(z:ℂ) (hz:z∈ball (T:ℂ) δ) (hB:exp (angularDeck*z)∈annularBand h₀):quotient v (J' z)=F (exp (angularDeck*z)):=by
    dsimp [J'];rw [quotient_int_add,hJQ _ hz,hF _ hB,mul_comm];rfl
  refine ⟨⟨p,J' zPlus,hJB _ hZp,hp,hX _ hZp,?_⟩,q,J' zMinus,hJB _ hZm,hq,hX _ hZm,?_⟩
  · rw [hQ' _ hZp hBp]
    exact ⟨hωW (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos hy];exact hyω),mem_image_of_mem F hDisk⟩
  · rw [hQ' _ hZm hBm]
    refine ⟨hωW (show -y∈ball (0:ℝ) ω from by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_neg,abs_of_pos hy];exact hyω),?_⟩
    rintro ⟨w,hw,he⟩
    have heq:w=eq:=F.injective he
    exact hOut (heq ▸ hw)

end GeneralMultibrot.ActualAKLSAccessSideSamples
