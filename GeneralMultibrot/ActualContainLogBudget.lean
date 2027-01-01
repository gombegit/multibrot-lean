/- The real transport count is logarithmic in the actual small cap
radius. Keep that term rather than assuming the radius is polynomial
in log Q. This yields a fixed power of Bδ for the ordinary record case. -/
module
public import GeneralMultibrot.ActualContainTransportCost
@[expose] public section
noncomputable section
open scoped Real
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.ActualContainLoopMotion
set_option maxHeartbeats 1000000

/-- Uniform actual-loop cost at an arbitrary positive cap radius at
most one. This is the bound needed when δ depends on Q. -/
theorem actual_transport_loop_budget_log {ρ B₀:ℝ}(hρ:0<ρ)(hB:0≤B₀):
    ∃A:ℝ,0<A∧∀{x ε:ℝ}(hx:1≤x)(hε:0<ε)(hε1:ε≤1)
      {m:ℕ}(hm:(m:ℝ)≤1+4/ρ*Real.log (16/ε)),
      loopFactor^(m+2)*(1+Real.exp (B₀*Real.sqrt x))-1≤
        Real.exp (A*(Real.sqrt x+Real.log (16/ε))):=by
  let C:=loopFactor
  have hC:1≤C:=loopFactor_ge
  have hC0:0<C:=by linarith
  have hCLog:0≤Real.log C:=Real.log_nonneg hC
  let A:ℝ:=(3+4/ρ)*Real.log C+B₀+Real.log 2+1
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro x ε hx hε hε1 m hm
  let D:=Real.sqrt x+Real.log (16/ε)
  have hsx:1≤Real.sqrt x:=Real.le_sqrt_of_sq_le (by simpa using hx)
  have hlog:0≤Real.log (16/ε):=Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hD:1≤D:=by dsimp [D];linarith
  have hS:Real.sqrt x≤D:=by dsimp [D];linarith
  have hJ:Real.log (16/ε)≤D:=by dsimp [D];linarith
  have hm':(m:ℝ)+2≤(3+4/ρ)*D:=by
    have h:=mul_le_mul_of_nonneg_left hJ (by positivity:0≤4/ρ)
    nlinarith
  have hExpo:1+Real.exp (B₀*Real.sqrt x)≤2*Real.exp (B₀*Real.sqrt x):=by
    have h:1≤Real.exp (B₀*Real.sqrt x):=Real.one_le_exp_iff.2 (by positivity)
    linarith
  have hBound:C^(m+2)*(2*Real.exp (B₀*Real.sqrt x))≤Real.exp (A*D):=by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Nat.cast_add,Nat.cast_ofNat]
    dsimp only [A]
    rw [Real.log_exp]
    have h:=mul_le_mul_of_nonneg_right hm' hCLog
    have hB':=mul_le_mul_of_nonneg_left hS hB
    have h2:=mul_le_mul_of_nonneg_right hD (Real.log_nonneg (by norm_num:1≤(2:ℝ)))
    nlinarith
  calc _≤C^(m+2)*(1+Real.exp (B₀*Real.sqrt x)):=by dsimp [C];linarith
    _≤C^(m+2)*(2*Real.exp (B₀*Real.sqrt x)):=mul_le_mul_of_nonneg_left hExpo (by positivity)
    _≤_:=hBound

/-- Exact polynomial-in-Bδ budget. In particular W may be
exp(sqrt(log(10Q)))+1/δ; no replacement of δ by a fixed constant. -/
theorem actual_log_budget_le_power {A a:ℝ}(hA:0<A)(ha:0<a)(k:ℕ):
    ∃C:ℝ,1≤C∧∀{x ε W:ℝ},1≤x → 0<ε → Real.exp (Real.sqrt x)≤W → a/W^k≤ε →
      Real.exp (A*(Real.sqrt x+Real.log (16/ε)))≤W^C:=by
  let D:=1+(k:ℝ)+|Real.log (16/a)|
  let C:=1+A*D
  have hD0:0≤D:=by dsimp [D];positivity
  have hC:1≤C:=by dsimp [C];linarith [mul_nonneg hA.le hD0]
  refine ⟨C,hC,?_⟩
  intro x ε W hx hε hW hεmin
  have hW0:0<W:=(Real.exp_pos _).trans_le hW
  have hlogW:Real.sqrt x≤Real.log W:=by rw [←Real.log_exp (Real.sqrt x)];exact Real.log_le_log (Real.exp_pos _) hW
  have hsx:1≤Real.sqrt x:=Real.le_sqrt_of_sq_le (by simpa using hx)
  have hW1:1≤Real.log W:=hsx.trans hlogW
  have hq:16/ε≤(16/a)*W^k:=by
    have h := (div_le_iff₀ (pow_pos hW0 k)).1 hεmin
    apply (div_le_iff₀ hε).2
    calc 16=(16/a)*a:=by field_simp
      _≤(16/a)*(ε*W^k):=mul_le_mul_of_nonneg_left h (by positivity)
      _=(16/a)*W^k*ε:=by ring
  have hlog:Real.log (16/ε)≤|Real.log (16/a)|+(k:ℝ)*Real.log W:=by
    calc _≤Real.log ((16/a)*W^k):=Real.log_le_log (by positivity) hq
      _=Real.log (16/a)+(k:ℝ)*Real.log W:=by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      _≤_:=by linarith [le_abs_self (Real.log (16/a))]
  have hD:Real.sqrt x+Real.log (16/ε)≤D*Real.log W:=by
    dsimp [D]
    nlinarith [mul_nonneg (abs_nonneg (Real.log (16/a))) (sub_nonneg.2 hW1)]
  rw [Real.rpow_def_of_pos hW0,mul_comm (Real.log W) C]
  apply Real.exp_le_exp.2
  dsimp [C]
  have h:=mul_le_mul_of_nonneg_left hD hA.le
  nlinarith

end GeneralMultibrot.ActualContain
