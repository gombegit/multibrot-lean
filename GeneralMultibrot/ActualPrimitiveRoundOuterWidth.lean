/- Reconstructed proof of the previously checked round-ambient outer
bound; source text was not fully visible after the executor loss. -/
module
public import GeneralMultibrot.ActualPrimitivePeriodicOuterHeight
public import GeneralMultibrot.CanonicalPhysicalEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePeriodicOuterHeight
namespace GeneralMultibrot.ActualPrimitiveRoundOuterWidth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem actual_round_ambient_outer_height {p:ℕ}{R:ℝ}(hR:0<R)
    {K:Fin p→Set ℂ}(hK:∀i,K i⊆closedBall 0 R)
    {P:ℂ→ℂ}{h:ℝ}
    (A:AF (physicalDomain (ball (0:ℂ) (2*R)) K)
      (outerF (ball (0:ℂ) (2*R))) P h)
    (hOnto:∀t>0,∃O∈outerF (ball (0:ℂ) (2*R)),
      O∩physicalDomain (ball (0:ℂ) (2*R)) K⊆P '' S (min t h)):
    Real.log 2/(2*Real.pi)≤h:=by
  let m:ℝ:=Real.log 2/(2*Real.pi)
  let J:ℂ→ℂ:=fun z=>((2*R:ℝ):ℂ)*Complex.exp (((2*Real.pi:ℝ):ℂ)*I*z)
  have hm:0<m:=by dsimp[m];positivity
  have hJd:DifferentiableOn ℂ J (S m):=by unfold J;fun_prop
  have hJN(z:ℂ):‖J z‖=2*R*Real.exp (-(2*Real.pi*z.im)):=by
    dsimp[J];rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<2*R),Complex.norm_exp]
    congr 1
    simp[Complex.mul_re,Complex.mul_im]
  have hJR(z:ℂ)(hz:z∈S m):R<‖J z‖∧‖J z‖<2*R:=by
    rw[hJN]
    have hZ:2*Real.pi*z.im<Real.log 2:=by
      have :=(lt_div_iff₀ (by positivity:0<2*Real.pi)).1 hz.2
      rwa[mul_comm] at this
    have hE:1/2<Real.exp (-(2*Real.pi*z.im)):=by
      rw[show (1/2:ℝ)=Real.exp (-Real.log 2) by rw[Real.exp_neg,Real.exp_log (by norm_num)];norm_num]
      exact Real.exp_lt_exp.2 (by linarith)
    have hE':Real.exp (-(2*Real.pi*z.im))<1:=Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity [hz.1]))
    constructor <;> nlinarith [mul_pos hR (sub_pos.mpr hE),mul_pos hR (sub_pos.mpr hE')]
  have hJm:MapsTo J (S m) (physicalDomain (ball (0:ℂ) (2*R)) K):=by
    intro z hz
    refine ⟨mem_ball_zero_iff.2 (hJR z hz).2,?_⟩
    intro hc
    obtain ⟨i,hi⟩:=mem_iUnion.1 hc
    exact not_le_of_gt (hJR z hz).1 (mem_closedBall_zero_iff.1 (hK i hi))
  have hJp:∀z∈S m,J (z+1)=J z:=by
    intro z hz
    dsimp[J]
    rw[mul_add,mul_one,Complex.exp_add]
    push_cast
    rw[Complex.exp_two_pi_mul_I,mul_one]
  have hLow:∀O∈outerF (ball (0:ℂ) (2*R)),∃δ>0,∀z∈S m,z.im<δ→J z∈O:=by
    rintro O ⟨C,hCU,hCc,hCO⟩
    by_cases hCn:C.Nonempty
    · obtain ⟨x,hx,hMax⟩:=hCc.exists_isMaxOn hCn continuous_norm.continuousOn
      let a:=max R ‖x‖
      have ha:0<a:=hR.trans_le (le_max_left _ _)
      have haR:a<2*R:=max_lt_iff.2 ⟨by linarith,mem_ball_zero_iff.1 (hCU hx)⟩
      have hCmax:∀w∈C,‖w‖≤a:=fun w hw=>(hMax hw).trans (le_max_right _ _)
      let δ:=Real.log (2*R/a)/(2*Real.pi)
      have hδ:0<δ:=div_pos (Real.log_pos ((one_lt_div ha).2 haR)) (by positivity)
      refine ⟨δ,hδ,fun z hz hδ' =>hCO ?_⟩
      intro hzC
      have hZ:2*Real.pi*z.im<Real.log (2*R/a):=by
        have :=(lt_div_iff₀ (by positivity:0<2*Real.pi)).1 hδ'
        rwa[mul_comm] at this
      have hE:a/(2*R)<Real.exp (-(2*Real.pi*z.im)):=by
        rw[show a/(2*R)=Real.exp (-Real.log (2*R/a)) by rw[Real.exp_neg,Real.exp_log (by positivity)];field_simp[ha.ne',hR.ne']]
        exact Real.exp_lt_exp.2 (by linarith)
      have he:=hCmax (J z) hzC
      rw[hJN] at he
      exact (not_lt_of_ge he) ((div_lt_iff₀ (by positivity:0<2*R)).1 hE |>.trans_eq (mul_comm _ _))
    · exact ⟨m,hm,fun z hz _=>hCO (fun h=>hCn ⟨_,h⟩)⟩
  exact actual_periodic_strip_lower_height hm A hOnto hJd hJm hJp hLow
end GeneralMultibrot.ActualPrimitiveRoundOuterWidth
