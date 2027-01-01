/- Degree-general selection of the finite cap depth, with
exp(O(sqrt(log(10Q)))) actual PLY loop budget. -/
module
public import GeneralMultibrot.UnboundedActualCenterShortLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.UnboundedActualShortLoopNumbers
set_option maxHeartbeats 1800000

theorem actual_short_loop_numbers {d:ℕ} (hd:2≤d) {C K X:ℝ} (hC:1≤C) (hK:1≤K) (hX:0≤X):
    ∃ A B:ℝ,1≤A∧1≤B∧∀ Q k:ℝ,2≤k→k≤Q→
      let L:=Real.log (10*Q)
      let ρ:=X*Real.sqrt L+4
      let ℓ:=K*Real.log (10*k)
      let h:=⌈A*Real.sqrt L⌉₊
      4*π*C*Real.exp (ρ+5)<(d:ℝ)^h*Real.log 2 ∧
      32/(1/(4*C))*Real.exp (2*ρ+7)+2*(8*C*ℓ+8)<2*π*(d:ℝ)^h ∧
      4*(d:ℝ)^h*(ℓ+15)*(2*π*Real.sinh (ρ+3))≤Real.exp (B*Real.sqrt L):=by
  let Cρ:=X+4
  let Λ:=1+4*π*C*Real.exp 5/Real.log 2+(128*C*Real.exp 7+16*C*K+16)/(2*π)
  have hΛ:1≤Λ:=by
    dsimp [Λ]
    have hh:0≤4*π*C*Real.exp 5/Real.log 2+(128*C*Real.exp 7+16*C*K+16)/(2*π):=by positivity
    linarith
  have hΛ0:0<Λ:=by linarith
  have hl2:0<Real.log 2:=Real.log_pos one_lt_two
  let A:=(2*Cρ+2+Real.log Λ)/Real.log 2
  have hA:1≤A:=by
    dsimp [A];rw [le_div_iff₀ hl2,one_mul]
    linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ)),Real.log_nonneg hΛ]
  let D:=(4:ℝ)*d*(K+15)*π*Real.exp 3
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  have hDR:1≤D:=by
    dsimp [D]
    have hπ:1≤π:=by linarith [Real.pi_gt_three]
    have h1:1≤4*(d:ℝ):=by linarith
    have h2:1≤K+15:=by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hπ) (Real.one_le_exp (by norm_num))
  let B:=A*Real.log d+2+Cρ+Real.log D
  have hB:1≤B:=by dsimp [B];nlinarith [Real.log_nonneg (show 1≤(d:ℝ) by linarith),Real.log_nonneg hDR]
  refine ⟨A,B,hA,hB,?_⟩
  intro Q k hk hQ
  dsimp only
  let L:=Real.log (10*Q)
  let x:=Real.sqrt L
  let ρ:=X*x+4
  let ℓ:=K*Real.log (10*k)
  let h:=⌈A*x⌉₊
  change 4*π*C*Real.exp (ρ+5)<(d:ℝ)^h*Real.log 2 ∧
      32/(1/(4*C))*Real.exp (2*ρ+7)+2*(8*C*ℓ+8)<2*π*(d:ℝ)^h ∧
      4*(d:ℝ)^h*(ℓ+15)*(2*π*Real.sinh (ρ+3))≤Real.exp (B*x)
  have hQ2:2≤Q:=hk.trans hQ
  have hL:1≤L:=by dsimp [L];rw [Real.le_log_iff_exp_le (by positivity)];linarith [Real.exp_one_lt_d9]
  have hx:1≤x:=Real.one_le_sqrt.2 hL
  have hx0:0≤x:=by linarith
  have hxL:x^2=L:=Real.sq_sqrt (by linarith)
  have hxh:0≤A*x:=by positivity
  have hlo:A*x≤h:=Nat.le_ceil _
  have hhi:(h:ℝ)<A*x+1:=Nat.ceil_lt_add_one hxh
  have hρ:ρ≤Cρ*x:=by dsimp [ρ,Cρ];nlinarith
  have hρ0:0≤ρ:=by dsimp [ρ];positivity
  have hlogk:Real.log (10*k)≤L:=Real.log_le_log (by positivity) (by linarith)
  have hℓ:ℓ≤K*Real.exp (2*x):=by
    have hex:x≤Real.exp x:=by linarith [Real.add_one_le_exp x]
    calc
      ℓ≤K*L:=mul_le_mul_of_nonneg_left hlogk (by linarith)
      _=K*x^2:=by rw [hxL]
      _≤K*(Real.exp x)^2:=by gcongr
      _=_:=by rw [←Real.exp_nat_mul];norm_num
  have hℓ0:0≤ℓ:=by dsimp [ℓ];exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hdH:(d:ℝ)^h≤(d:ℝ)*Real.exp (A*Real.log d*x):=by
    calc
      (d:ℝ)^h=Real.exp ((h:ℝ)*Real.log d):=by rw [Real.exp_nat_mul,Real.exp_log hd0]
      _≤Real.exp ((A*x+1)*Real.log d):=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hhi.le (Real.log_nonneg (show 1≤(d:ℝ) by linarith)))
      _=_:=by rw [show (A*x+1)*Real.log d=Real.log d+A*Real.log d*x by ring,Real.exp_add,Real.exp_log hd0]
  have hLower:Λ*Real.exp ((2*Cρ+2)*x)≤(d:ℝ)^h:=by
    calc
      Λ*Real.exp ((2*Cρ+2)*x)=Real.exp (Real.log Λ+(2*Cρ+2)*x):=by rw [Real.exp_add,Real.exp_log hΛ0]
      _≤Real.exp (A*x*Real.log 2):=by
        apply Real.exp_le_exp.2
        have hAeq:A*Real.log 2=2*Cρ+2+Real.log Λ:=by dsimp [A];field_simp
        rw [mul_comm A x,mul_assoc x A,hAeq]
        nlinarith [mul_le_mul_of_nonneg_left hx (Real.log_nonneg hΛ)]
      _≤Real.exp ((h:ℝ)*Real.log 2):=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlo hl2.le)
      _=(2:ℝ)^h:=by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _≤(d:ℝ)^h:=by gcongr
  have hCρ:4≤Cρ:=by dsimp [Cρ];linarith
  have hExp:Real.exp (ρ+5)≤Real.exp 5*Real.exp ((2*Cρ+2)*x):=by
    rw [←Real.exp_add];apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (show 0≤Cρ by linarith) hx0]
  have hExp2:Real.exp (2*ρ+7)≤Real.exp 7*Real.exp ((2*Cρ+2)*x):=by
    rw [←Real.exp_add];apply Real.exp_le_exp.2;nlinarith
  have hExp3:Real.exp (2*x)≤Real.exp ((2*Cρ+2)*x):=by
    rw [Real.exp_le_exp];nlinarith [mul_nonneg (show 0≤Cρ by linarith) hx0]
  have hExp4:1≤Real.exp (2*x):=Real.one_le_exp (by positivity)
  have hEpos:0<Real.exp ((2*Cρ+2)*x):=Real.exp_pos _
  refine ⟨?_,?_,?_⟩
  · have hP:4*π*C*Real.exp 5/Real.log 2<Λ:=by
      dsimp [Λ]
      have hh:0<(128*C*Real.exp 7+16*C*K+16)/(2*π):=by positivity
      linarith
    rw [div_lt_iff₀ hl2] at hP
    calc 4*π*C*Real.exp (ρ+5)≤4*π*C*(Real.exp 5*Real.exp ((2*Cρ+2)*x)):=mul_le_mul_of_nonneg_left hExp (by positivity)
      _<Λ*Real.exp ((2*Cρ+2)*x)*Real.log 2:=by
        have hh:=mul_lt_mul_of_pos_right hP hEpos
        nlinarith
      _≤_:=mul_le_mul_of_nonneg_right hLower hl2.le
  · rw [show (32:ℝ)/(1/(4*C))=128*C by field_simp;ring]
    have hP:(128*C*Real.exp 7+16*C*K+16)/(2*π)<Λ:=by
      dsimp [Λ]
      have hh:0<4*π*C*Real.exp 5/Real.log 2:=by positivity
      linarith
    rw [div_lt_iff₀ (by positivity)] at hP
    have he1:128*C*Real.exp (2*ρ+7)≤128*C*Real.exp 7*Real.exp ((2*Cρ+2)*x):=by
      have hh:=mul_le_mul_of_nonneg_left hExp2 (show 0≤128*C by positivity);nlinarith
    have he2:16*C*ℓ≤16*C*K*Real.exp ((2*Cρ+2)*x):=by
      have hh:=hℓ.trans (mul_le_mul_of_nonneg_left hExp3 (show 0≤K by linarith))
      have hh':=mul_le_mul_of_nonneg_left hh (show 0≤16*C by positivity);nlinarith
    have he3:16≤16*Real.exp ((2*Cρ+2)*x):=by
      have hh:=mul_le_mul_of_nonneg_left (hExp4.trans hExp3) (by norm_num:0≤(16:ℝ));simpa using hh
    have he4:=mul_lt_mul_of_pos_right hP hEpos
    have he5:=mul_le_mul_of_nonneg_left hLower (show 0≤2*π by positivity)
    linarith
  · have hsinh:Real.sinh (ρ+3)≤Real.exp 3*Real.exp (Cρ*x)/2:=by
      have hh:Real.exp (ρ+3)≤Real.exp 3*Real.exp (Cρ*x):=by rw [←Real.exp_add,Real.exp_le_exp];linarith
      rw [Real.sinh_eq];linarith [Real.exp_pos (-(ρ+3))]
    have hsinh0:0≤Real.sinh (ρ+3):=Real.sinh_nonneg_iff.2 (by linarith)
    have hell:ℓ+15≤(K+15)*Real.exp (2*x):=by nlinarith
    have h1:4*(d:ℝ)^h*(ℓ+15)*(2*π*Real.sinh (ρ+3))
        ≤4*((d:ℝ)*Real.exp (A*Real.log d*x))*((K+15)*Real.exp (2*x))*(2*π*(Real.exp 3*Real.exp (Cρ*x)/2)):=by gcongr
    calc
      _≤_:=h1
      _=Real.exp (Real.log D+(A*Real.log d+2+Cρ)*x):=by
        rw [show (A*Real.log d+2+Cρ)*x=A*Real.log d*x+2*x+Cρ*x by ring]
        rw [Real.exp_add,Real.exp_log (by linarith:0<D),Real.exp_add,Real.exp_add]
        dsimp [D];ring
      _≤_:=by rw [Real.exp_le_exp];dsimp [B];nlinarith [mul_le_mul_of_nonneg_left hx (Real.log_nonneg hDR)]
end GeneralMultibrot.UnboundedActualShortLoopNumbers
