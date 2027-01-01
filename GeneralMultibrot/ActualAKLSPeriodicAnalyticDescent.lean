/- Descend one genuinely holomorphic periodic rectangular access
chart across the logarithm seam to a physical analytic annular
collar. Compact injectivity at the circle is promoted to a
uniform collar; the actual winding comes from its real log lift. -/
module
public import GeneralMultibrot.ActualAKLSCompactCollarInj
public import GeneralMultibrot.ActualAKLSAnalyticAnnularContour
public import GeneralMultibrot.ActualAKLSHomotheticLogLift
public import GeneralMultibrot.UnboundedPLYLinearize

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.ActualAKLSCompactCollarInj GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.UnboundedPLYLin GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAnalyticDiskRing
namespace GeneralMultibrot.ActualAKLSPeriodicAnalyticDescent
set_option maxHeartbeats 4000000

def accessRect (e:ℝ):Set ℂ:={z:ℂ|-e<z.re ∧ z.re<1+e∧ -e<z.im∧z.im<e}
lemma accessRect_open (e:ℝ):IsOpen (accessRect e):=by
  exact (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

def horizontalExp(z:ℂ):ℂ:=exp (angularDeck*z)

lemma horizontalExp_period(z:ℂ):horizontalExp (z+1)=horizontalExp z:=by
  unfold horizontalExp
  rw [mul_add,mul_one,exp_add,exp_angularDeck,mul_one]

lemma horizontalExp_shift(z:ℂ)(n:ℤ):horizontalExp (z+(n:ℂ))=horizontalExp z:=by
  unfold horizontalExp
  rw [mul_add,exp_add,show angularDeck*(n:ℂ)=(n:ℂ)*angularDeck by ring]
  have he:exp ((n:ℂ)*angularDeck)=1:=exp_eq_one_iff.2 ⟨n,by simp [angularDeck,mul_assoc]⟩
  rw [he,mul_one]

lemma horizontalExp_fibers {z w:ℂ}(h:horizontalExp z=horizontalExp w):
    ∃n:ℤ,w=z+(n:ℂ):=by
  obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.1 h.symm
  refine ⟨n,mul_left_cancel₀ angularDeck_ne ?_⟩
  rw [mul_add]
  dsimp [horizontalExp] at *
  unfold angularDeck at *
  linear_combination hn

lemma horizontalExp_deriv(z:ℂ):HasDerivAt horizontalExp (angularDeck*horizontalExp z) z:=by
  change HasDerivAt (fun w:ℂ=>exp (angularDeck*w)) _ z
  simpa [Function.comp_def,horizontalExp,mul_comm] using (hasDerivAt_exp (angularDeck*z)).comp z ((hasDerivAt_id z).const_mul angularDeck)

lemma horizontalExp_norm(z:ℂ):‖horizontalExp z‖=Real.exp (-(2*Real.pi)*z.im):=by
  unfold horizontalExp angularDeck
  rw [norm_exp]
  simp [mul_re,mul_im]

lemma horizontalExp_circle(t:ℝ):horizontalExp (t:ℂ)=annularExp ((t:ℂ)*I):=by
  rw [phaseCircle_formula]
  unfold horizontalExp
  rw [mul_comm]

def horizontalLog(w:ℂ):ℂ:=log w/angularDeck

lemma horizontalExp_log {w:ℂ}(hw:w≠0):horizontalExp (horizontalLog w)=w:=by
  unfold horizontalExp horizontalLog
  rw [show angularDeck*(log w/angularDeck)=log w by field_simp [angularDeck_ne],exp_log hw]

def baseRepresentative(w:ℂ):ℂ:=horizontalLog w-(⌊(horizontalLog w).re⌋:ℤ)

lemma baseRepresentative_re(w:ℂ):0≤(baseRepresentative w).re∧(baseRepresentative w).re<1:=by
  dsimp [baseRepresentative]
  exact ⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _)⟩

lemma baseRepresentative_exp {w:ℂ}(hw:w≠0):horizontalExp (baseRepresentative w)=w:=by
  rw [show baseRepresentative w=horizontalLog w+((-⌊(horizontalLog w).re⌋:ℤ):ℂ) by
      simp [baseRepresentative,sub_eq_add_neg],horizontalExp_shift,horizontalExp_log hw]

lemma baseRepresentative_rect {e:ℝ}(he:0<e){w:ℂ}(hw:w∈annularBand e):baseRepresentative w∈accessRect e:=by
  have hN:=baseRepresentative_re w
  have hExp:=baseRepresentative_exp (annularBand_ne hw)
  have hNorm:‖w‖=Real.exp (-(2*Real.pi)*(baseRepresentative w).im):=by
    rw [←horizontalExp_norm,hExp]
  have hW:-(2*Real.pi)*(baseRepresentative w).im∈Ioo (2*Real.pi*(-e)) (2*Real.pi*e):=
    ⟨Real.exp_lt_exp.1 (hNorm ▸ hw.1),Real.exp_lt_exp.1 (hNorm ▸ hw.2)⟩
  exact ⟨by linarith [hN.1],by linarith [hN.2],
    by nlinarith [Real.two_pi_pos,hW.2],by nlinarith [Real.two_pi_pos,hW.1]⟩

lemma horizontalExp_band {e:ℝ}{z:ℂ}(hz:z∈accessRect e):horizontalExp z∈annularBand e:=by
  change Real.exp (2*Real.pi*(-e))<‖horizontalExp z‖∧‖horizontalExp z‖<Real.exp (2*Real.pi*e)
  rw [horizontalExp_norm]
  exact ⟨Real.exp_lt_exp.2 (by nlinarith [Real.two_pi_pos,hz.2.2.2]),
    Real.exp_lt_exp.2 (by nlinarith [Real.two_pi_pos,hz.2.2.1])⟩

theorem actual_periodic_analytic_descent {e:ℝ}(he:0<e)(he1:e<1/2){F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F (accessRect e))
    (hPer:∀z∈accessRect e,z+1∈accessRect e→ F (z+1)=F z)
    (hNZ:∀z∈accessRect e,F z≠0)
    (hDer:∀t:ℝ,t∈Icc (0:ℝ) 1→ deriv F (t:ℂ)≠0)
    (hInj:∀s∈Ico (0:ℝ) 1,∀t∈Ico (0:ℝ) 1,F (s:ℂ)=F (t:ℂ)→ s=t)
    (hW:wind (fun t:ℝ=>F (t:ℂ)) 0=1):
    ∃h>0,h<e∧∃P:ℂ→ℂ,DifferentiableOn ℂ P (annularBand h)∧InjOn P (annularBand h)∧
      (∀w∈annularBand h,P w≠0)∧(∀t:ℝ,t∈Icc (0:ℝ) 1→ P (annularExp ((t:ℂ)*I))=F (t:ℂ))∧
      wind (fun t:ℝ=>P (annularExp ((t:ℂ)*I))) 0=1:=by
  let P:ℂ→ℂ:=F∘baseRepresentative
  have hFormula(z:ℂ)(hz:z∈accessRect e):P (horizontalExp z)=F z:=by
    let w:=horizontalExp z
    have hw:w∈annularBand e:=horizontalExp_band hz
    have hB:=baseRepresentative_rect he hw
    have hRe:=baseRepresentative_re w
    have hExp:horizontalExp (baseRepresentative w)=horizontalExp z:=baseRepresentative_exp (annularBand_ne hw)
    obtain ⟨n,hn⟩:=horizontalExp_fibers hExp
    have hNr:=congrArg Complex.re hn
    simp at hNr
    have hNlow:(-2:ℝ)<n:=by linarith [hz.1,hRe.2,he1]
    have hNup:(n:ℝ)<2:=by linarith [hz.2.1,hRe.1,he1]
    have hNlo':(-2:ℤ)<n:=by exact_mod_cast hNlow
    have hNup':n<2:=by exact_mod_cast hNup
    have hCases:n=-1∨n=0∨n=1:=by omega
    change F (baseRepresentative w)=F z
    rcases hCases with h|h|h
    · rw [h] at hn
      have heq:z+1=baseRepresentative w:=by push_cast at hn;linear_combination hn
      rw [←heq]
      exact hPer z hz (heq.symm ▸ hB)
    · simpa [h] using congrArg F hn.symm
    · rw [h] at hn
      have eq:z=baseRepresentative w+1:=by simpa using hn
      rw [eq]
      exact (hPer _ hB (eq ▸ hz)).symm
  have hPd:DifferentiableOn ℂ P (annularBand e):=by
    intro w hw
    have hz:=baseRepresentative_rect he hw
    let z:=baseRepresentative w
    have hEx:horizontalExp z=w:=baseRepresentative_exp (annularBand_ne hw)
    have hD:=horizontalExp_deriv z
    have hA:AnalyticAt ℂ horizontalExp z:=by unfold horizontalExp;fun_prop
    obtain ⟨g,hg,hg0,_,_,hR⟩:=exists_local_inverse hA hEx hD
      (mul_ne_zero angularDeck_ne (exp_ne_zero _))
    have hNear:g=ᶠ[𝓝 w]g:=Filter.Eventually.of_forall fun _=>rfl
    have het:∀ᶠ v in 𝓝 w,g v∈accessRect e:=hg.continuousAt.tendsto.eventually
      (accessRect_open e |>.mem_nhds (hg0.symm ▸ hz))
    have heq:P=ᶠ[𝓝 w]F∘g:=by
      filter_upwards [het,hR] with v hv he
      exact (congrArg P he.symm).trans (hFormula _ hv)
    exact ((hF.differentiableAt ((accessRect_open e).mem_nhds (hg0.symm ▸ hz))).comp w hg.differentiableAt).congr_of_eventuallyEq
      heq |>.differentiableWithinAt
  have hS:sphere (0:ℂ) 1⊆annularBand e:=by
    intro z hz
    change Real.exp (2*Real.pi*(-e))<‖z‖∧‖z‖<Real.exp (2*Real.pi*e)
    rw [mem_sphere_zero_iff_norm.1 hz,Real.exp_lt_one_iff,Real.one_lt_exp_iff]
    exact ⟨mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 he),mul_pos Real.two_pi_pos he⟩
  have hBim(w:ℂ)(hw:w∈sphere (0:ℂ) 1):(baseRepresentative w).im=0:=by
    have hE:=baseRepresentative_exp (annularBand_ne (hS hw))
    have hN:=horizontalExp_norm (baseRepresentative w)
    rw [hE,mem_sphere_zero_iff_norm.1 hw] at hN
    have h:=Real.exp_injective (hN.symm.trans Real.exp_zero.symm)
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 Real.two_pi_pos.ne')
  have hBref(w:ℂ)(hw:w∈sphere (0:ℂ) 1):baseRepresentative w=((baseRepresentative w).re:ℂ):=
    Complex.ext (by simp) (by simp [hBim w hw])
  have hPi:InjOn P (sphere (0:ℂ) 1):=by
    intro w hw v hv heq
    change F (baseRepresentative w)=F (baseRepresentative v) at heq
    rw [hBref w hw,hBref v hv] at heq
    have hh:=hInj _ (baseRepresentative_re w) _ (baseRepresentative_re v) heq
    have hB:baseRepresentative w=baseRepresentative v:=by rw [hBref w hw,hBref v hv,hh]
    rw [←baseRepresentative_exp (annularBand_ne (hS hw)),←baseRepresentative_exp (annularBand_ne (hS hv)),hB]
  have hRect(t:ℝ)(ht:t∈Icc (0:ℝ) 1):(t:ℂ)∈accessRect e:=by
    change -e<t∧t<1+e∧-e<0∧0<e
    exact ⟨by linarith [ht.1],by linarith [ht.2],by linarith,he⟩
  have hPne(w:ℂ)(hw:w∈sphere (0:ℂ) 1):deriv P w≠0:=by
    let z:=baseRepresentative w
    have hz:=baseRepresentative_rect he (hS hw)
    have hEx:horizontalExp z=w:=baseRepresentative_exp (annularBand_ne (hS hw))
    have hEq:P∘horizontalExp=ᶠ[𝓝 z]F:=Filter.eventually_of_mem ((accessRect_open e).mem_nhds hz) hFormula
    have hPD:HasDerivAt P (deriv P w) (horizontalExp z):=by
      rw [hEx]
      exact (hPd.differentiableAt ((annularBand_open e).mem_nhds (hS hw))).hasDerivAt
    have heq:=(hPD.comp z (horizontalExp_deriv z)).deriv
    have h1:deriv (P∘horizontalExp) z=deriv F z:=hEq.deriv_eq
    rw [h1] at heq
    have hD:deriv F z≠0:=by
      change deriv F (baseRepresentative w)≠0
      rw [hBref w hw]
      exact hDer _ ⟨(baseRepresentative_re w).1,(baseRepresentative_re w).2.le⟩
    intro hh
    rw [hh,zero_mul] at heq
    exact hD heq
  obtain ⟨δ,hδ,hδ1,hU,hI⟩:=actual_analytic_circle_thickening (annularBand_open e) hS hPd hPi hPne
  obtain ⟨h,hpos,hhδ,hhE⟩:∃h>0,h<e∧annularBand h⊆{z:ℂ|1-δ<‖z‖∧‖z‖<1+δ}:=by
    have hc:Continuous (fun t:ℝ=>Real.exp (2*Real.pi*t)):=by fun_prop
    have hct:∀ᶠ t in 𝓝 (0:ℝ),1-δ<Real.exp (2*Real.pi*(-t))∧Real.exp (2*Real.pi*t)<1+δ:=by
      have h₁:Continuous (fun t:ℝ=>Real.exp (2*Real.pi*(-t))):=by fun_prop
      have h₂:=h₁.continuousAt.tendsto.eventually (Ioi_mem_nhds (show 1-δ<Real.exp (2*Real.pi*(-0)) by simpa))
      have h₃:=hc.continuousAt.tendsto.eventually (Iio_mem_nhds (show Real.exp (2*Real.pi*0)<1+δ by simpa))
      exact h₂.and h₃
    obtain ⟨a,ha,hAt⟩:=Metric.mem_nhds_iff.1 hct
    let h:=min a e/2
    have hp:0<h:=half_pos (lt_min ha he)
    have hhE:h<e:=(half_lt_self (lt_min ha he)).trans_le (min_le_right _ _)
    have hhA:h<a:=(half_lt_self (lt_min ha he)).trans_le (min_le_left _ _)
    have hs:=hAt (mem_ball_zero_iff.2 (by rwa [Real.norm_of_nonneg hp.le]))
    exact ⟨h,hp,hhE,fun z hz=>⟨hs.1.trans hz.1,hz.2.trans hs.2⟩⟩
  have hBand:=hhE.trans hU
  have hRay(t:ℝ)(ht:t∈Icc (0:ℝ) 1):P (annularExp ((t:ℂ)*I))=F (t:ℂ):=by
    rw [←horizontalExp_circle]
    exact hFormula _ (hRect t ht)
  have hW':wind (fun t:ℝ=>P (annularExp ((t:ℂ)*I))) 0=1:=by
    have hC₁:ContinuousOn (fun t:ℝ=>F (t:ℂ)) (Icc (0:ℝ) 1):=
      hF.continuousOn.comp continuous_ofReal.continuousOn hRect
    obtain ⟨L,hL,hLE⟩:=exists_log_path hC₁ (fun t ht=>hNZ _ (hRect t ht))
    have h₁:=wind_eq hL hLE
    have h₂:=wind_eq (J:=fun t:ℝ=>P (annularExp ((t:ℂ)*I))) (q:=0) hL
      (fun t ht=>by rw [hRay t ht];exact hLE t ht)
    rw [hW,mul_one] at h₁
    exact mul_left_cancel₀ angularDeck_ne (by unfold angularDeck;rw [←h₂,h₁,mul_one])
  exact ⟨h,hpos,hhδ,P,hPd.mono hBand,hI.mono hhE,fun w hw=>hNZ _ (baseRepresentative_rect he (hBand hw)),hRay,hW'⟩

end GeneralMultibrot.ActualAKLSPeriodicAnalyticDescent
