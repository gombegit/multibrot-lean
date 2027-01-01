/- Exact positive cyclic ordering of a q-cycle close to the
positive primitive rotation. Integer labels carry this order to
the center; mere norm control alone is not used as a proxy. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleLift
public import GeneralMultibrot.UnboundedSiblingBlaschkeSlowOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingPositiveRotation
open UnboundedSiblingCircleLift UnboundedSiblingBlaschkePolynomials
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 1800000

lemma phase_arg_unit {w:ℂ} (hw:‖w‖=1):
    phaseAngle (arg w/(2*π))=w:=by
  unfold phaseAngle
  rw [show 2*π*(arg w/(2*π))=arg w by field_simp [Real.pi_ne_zero] <;> ring]
  have h:=norm_mul_exp_arg_mul_I w
  rw [hw,ofReal_one,one_mul] at h
  exact h

theorem positive_lifts_near_rotation {q:ℕ} (hq:2≤q):
    ∃ ε>0,∀ b:ℕ→ℂ,∀ x₀:ℝ,phaseAngle x₀=b 0→
      (∀ i<q,‖b i‖=1)→(∀ i<q,‖b i-phaseAngle ((i:ℝ)/q)*b 0‖<ε)→
      ∃ x:ℕ→ℝ,x 0=x₀ ∧ (∀ i<q,phaseAngle (x i)=b i) ∧
        (∀ i j,i<j→j<q→x i<x j) ∧ ∀ i<q,x i<x₀+1 := by
  have hqR:0<(q:ℝ):=by positivity
  have hTol:0<π/(2*(q:ℝ)):=by positivity
  have hCont:ContinuousAt Complex.arg (1:ℂ):=continuousAt_arg one_mem_slitPlane
  obtain ⟨ε,hε,hNear⟩:=Metric.eventually_nhds_iff_ball.1
    (hCont.tendsto.eventually (show {a:ℝ| |a|<π/(2*(q:ℝ))}∈𝓝 ((1:ℂ).arg) from
      by simp only [arg_one];exact (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hTol)))
  refine ⟨ε,hε,?_⟩
  intro b x₀ hx₀ hNorm hClose
  let u:ℕ→ℂ:=fun i=>b i/(phaseAngle ((i:ℝ)/q)*b 0)
  have hN0:‖b 0‖=1:=hNorm 0 (by omega)
  have hD(i:ℕ):‖phaseAngle ((i:ℝ)/q)*b 0‖=1:=by rw [norm_mul,norm_phaseAngle,hN0,one_mul]
  have hD0(i:ℕ):phaseAngle ((i:ℝ)/q)*b 0≠0:=norm_ne_zero_iff.1 (by rw [hD];exact one_ne_zero)
  have hU(i:ℕ)(hi:i<q):‖u i‖=1:=by dsimp [u];rw [norm_div,hNorm i hi,hD,div_one]
  have hUC(i:ℕ)(hi:i<q):u i∈ball 1 ε:=by
    rw [mem_ball_iff_norm]
    have he:u i-1=(b i-phaseAngle ((i:ℝ)/q)*b 0)/(phaseAngle ((i:ℝ)/q)*b 0):=by
      dsimp [u];rw [sub_div,div_self (hD0 i)]
    rw [he,norm_div,hD,div_one]
    exact hClose i hi
  let a:ℕ→ℝ:=fun i=>arg (u i)/(2*π)
  have hA(i:ℕ)(hi:i<q):|a i|<1/(4*(q:ℝ)):=by
    dsimp [a]
    rw [abs_div,abs_of_pos Real.two_pi_pos]
    apply (div_lt_iff₀ Real.two_pi_pos).2
    have hh:=hNear (u i) (hUC i hi)
    change |arg (u i)|<π/(2*(q:ℝ)) at hh
    have he:1/(4*(q:ℝ))*(2*π)=π/(2*(q:ℝ)):=by field_simp [hqR.ne'] <;> ring
    rwa [he]
  have ha0:a 0=0:=by
    have hb0:b 0≠0:=norm_ne_zero_iff.1 (by rw [hN0];exact one_ne_zero)
    have hu0:u 0=1:=by simp [u,phaseAngle,hb0]
    simp [a,hu0]
  let x:ℕ→ℝ:=fun i=>x₀+(i:ℝ)/q+a i
  refine ⟨x,by simp [x,ha0],?_,?_,?_⟩
  · intro i hi
    dsimp [x]
    rw [phase_add,phase_add,hx₀,show phaseAngle (a i)=u i from phase_arg_unit (hU i hi)]
    dsimp [u]
    let v:=phaseAngle ((i:ℝ)/q)*b 0
    have hv:v≠0:=hD0 i
    calc
      _=v*(b i/v):=by dsimp [v];ring
      _=b i:=by field_simp
  · intro i j hij hj
    have hi:i<q:=hij.trans hj
    have h1: (i:ℝ)+1≤j:=by exact_mod_cast (show i+1≤j by omega)
    have heI:=abs_lt.1 (hA i hi)
    have heJ:=abs_lt.1 (hA j hj)
    dsimp [x]
    have ht:(i:ℝ)/q+1/(q:ℝ)≤(j:ℝ)/q:=by rw [←add_div];exact (div_le_div_iff_of_pos_right hqR).2 h1
    have hp:0<1/(4*(q:ℝ)):=by positivity
    have hh:1/(q:ℝ)=4*(1/(4*(q:ℝ))):=by field_simp [hqR.ne'] <;> ring
    rw [hh] at ht
    linarith
  · intro i hi
    have hiR:(i:ℝ)+1≤q:=by exact_mod_cast (show i+1≤q by omega)
    have he:=abs_lt.1 (hA i hi)
    have ht:(i:ℝ)/q+1/(q:ℝ)≤1:=by rw [←add_div,div_le_one hqR];exact hiR
    have hp:0<1/(4*(q:ℝ)):=by positivity
    have hh:1/(q:ℝ)=4*(1/(4*(q:ℝ))):=by field_simp [hqR.ne'] <;> ring
    rw [hh] at ht
    dsimp [x]
    linarith

end GeneralMultibrot.UnboundedSiblingPositiveRotation
