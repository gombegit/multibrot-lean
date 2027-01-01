/- Combine the actual physical B--E polynomial, Stage F uniform
factor, and the parent admissible-to-physical exponential loss. This
is the scalar first-depth bound used by the actual NF Prop10.7. -/
module
public import GeneralMultibrot.ActualStageDepthChoice
public import GeneralMultibrot.ActualNonfixedProp107
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1900000

theorem actual_NF_first_passage_cost {A C F:ℝ}(hA:12≤A)(hC:1≤C)(hF:1≤F)(e:ℕ):
    ∃ C₁₅:ℝ,2≤C₁₅∧∀ D:ℝ,1≤D→∀ Q k J:ℕ,2≤k→k≤Q→2≤J→
      let L:=Real.log (10*(Q:ℝ))
      1≤L→∀ x:ℝ,0≤x→(J:ℝ)≤2*(2+(k:ℝ)+(k:ℝ)*x)→
      F*C*(J:ℝ)^e*(1+A*Real.exp (2*(D*L+1)))≤Real.exp (C₁₅*(D+2)*(L+Real.log (2+x))):=by
  let M:=F*C*(1+A)
  let C₁₅:=M+(e:ℝ)+4
  have hM:1≤M:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF hC) (by linarith)
  refine ⟨C₁₅,by dsimp [C₁₅];linarith [show 0≤(e:ℝ) by positivity],?_⟩
  intro D hD Q k J hk hkQ hJ L hL x hx hJU
  let S:=L+Real.log (2+x)
  have hS:1≤S:=by
    have hLog:=Real.log_nonneg (show 1≤2+x by linarith)
    dsimp [S]
    linarith
  have hLS:L≤S:=by dsimp [S];linarith [Real.log_nonneg (show 1≤2+x by linarith)]
  have hKR:2≤(k:ℝ):=by exact_mod_cast hk
  have hQR:(k:ℝ)≤Q:=by exact_mod_cast hkQ
  have hJ0:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have hJb:(J:ℝ)≤2*(k:ℝ)*(2+x):=hJU.trans (by nlinarith)
  have hJlog:Real.log (J:ℝ)≤S:=by
    have h1:=Real.log_le_log hJ0 hJb
    rw [Real.log_mul (by positivity:0<(2:ℝ)*(k:ℝ)).ne' (by linarith:2+x≠0)] at h1
    have h2:Real.log (2*(k:ℝ))≤L:=Real.log_le_log (by positivity) (by linarith)
    dsimp [S] at *
    linarith
  have hpow:(J:ℝ)^e≤Real.exp ((e:ℝ)*S):=by
    have eq:(J:ℝ)^e=Real.exp ((e:ℝ)*Real.log (J:ℝ)):=by rw [Real.exp_nat_mul,Real.exp_log hJ0]
    rw [eq]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hJlog (by positivity))
  have hEst:1≤Real.exp (2*(D*L+1)):=Real.one_le_exp_iff.2 (by positivity)
  have hAdd:1+A*Real.exp (2*(D*L+1))≤(1+A)*Real.exp (2*(D*L+1)):=by linarith
  have hMS: M≤Real.exp M:=by linarith [Real.add_one_le_exp M]
  have hProd:0≤F*C:=mul_nonneg (by linarith) (by linarith)
  have hP:0≤(J:ℝ)^e:=by positivity
  calc
    _≤F*C*(Real.exp ((e:ℝ)*S))*((1+A)*Real.exp (2*(D*L+1))):=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hProd) hAdd (by positivity) (by positivity)
    _=M*(Real.exp ((e:ℝ)*S)*Real.exp (2*(D*L+1))):=by dsimp [M];ring
    _≤Real.exp M*(Real.exp ((e:ℝ)*S)*Real.exp (2*(D*L+1))):=mul_le_mul_of_nonneg_right hMS (by positivity)
    _=Real.exp (M+(e:ℝ)*S+2*(D*L+1)):=by rw [←Real.exp_add,←Real.exp_add];ring_nf
    _≤_:=Real.exp_le_exp.2 (by
      have hDS:D*L≤D*S:=mul_le_mul_of_nonneg_left hLS (by linarith)
      have h1:M≤M*S:=le_mul_of_one_le_right (by linarith) hS
      have h2:M*S≤M*(D+2)*S:=by
        calc M*S≤(D+2)*(M*S):=le_mul_of_one_le_left (mul_nonneg (by linarith [hM]) (by linarith [hS])) (by linarith)
             _=M*(D+2)*S:=by ring
      have h3:(e:ℝ)*S≤(e:ℝ)*(D+2)*S:=by
        calc (e:ℝ)*S≤(D+2)*((e:ℝ)*S):=le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith [hS])) (by linarith)
             _=(e:ℝ)*(D+2)*S:=by ring
      have h4:2*(D*L+1)≤4*(D+2)*S:=by nlinarith [hDS,mul_nonneg (show 0≤D by linarith) (show 0≤S by linarith)]
      dsimp [C₁₅]
      calc _≤M*(D+2)*S+(e:ℝ)*(D+2)*S+4*(D+2)*S:=by linarith
        _= (M+(e:ℝ)+4)*(D+2)*S:=by ring)

end GeneralMultibrot.ActualMotionQuasisymmetry
