/- Degree-neutral strict clamp and mixed-return scalar margin.
This is the common normalized-coordinate arithmetic after a genuine
large- or small-prior loop has been obtained. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
open Set Filter Topology
namespace GeneralMultibrot.UnboundedActualOrdinaryMixedMargin
set_option maxHeartbeats 2400000

/-- The degree-dependent constant H=A+B+T+1 controls both physical
loop cost and reciprocal capture-radius cost. The power exponent γ
of an extra return factor is explicit; η can be chosen as indicated,
independently of Q and of all absolute periods. -/
theorem actual_mixed_ordinary_margin {A B T D t:ℝ}
    (hA:0≤A)(hB:0≤B)(hT:0≤T)(hD:0<D)(ht:0<t):
    let H:=A+B+T+1
    let η:=1/(200*H)
    ∃Q₀:ℕ,0<η∧∀Q≥Q₀,∀R ε ℓ m γ:ℝ,
      let L:=Real.log (10*(Q:ℝ))
      0≤R → R≤Real.sqrt L+η*L → 0<ε → 0≤ℓ → 1≤m →
      0≤γ → γ≤1/100 → Real.log (16/ε)≤T*R →
      ℓ≤Real.exp (A*R) → m≤Real.exp (B*R+γ*L) →
      ℓ≤(Q:ℝ)^(1/10:ℝ)∧m*(1+ℓ)≤(Q:ℝ)^(1/10:ℝ)∧
      D*m*(1+ℓ)/(Q:ℝ)<ε/16 ∧ D*m*(1+ℓ)/(Q:ℝ)<t ∧
      D*m*(1+ℓ)/(Q:ℝ)≤D*(Q:ℝ)^(-9/10:ℝ):=by
  let H:=A+B+T+1
  have hH:1≤H:=by unfold H;linarith
  let η:=1/(200*H)
  have hη:0<η:=by unfold η;positivity
  let Rmin:=max 10 (200*H)
  have hRmin:10≤Rmin:=le_max_left _ _
  let Q₀:ℕ:=⌈Real.exp (Rmin^2)/10+10+(2*D+1)^2+(2*D/t+1)^2⌉₊
  refine ⟨Q₀,hη,?_⟩
  intro Q hQ R ε ℓ m γ L hR hRbig hε hℓ hm hγ hγ1 hLog hEll hM
  have hQ0:Real.exp (Rmin^2)/10+10+(2*D+1)^2+(2*D/t+1)^2≤(Q:ℝ):=
    (Nat.le_ceil _).trans (by exact_mod_cast hQ)
  have hQ10:(10:ℝ)≤Q:=by linarith only [hQ0,Real.exp_pos (Rmin^2),sq_nonneg (2*D+1),sq_nonneg (2*D/t+1)]
  have hQp:0<(Q:ℝ):=by linarith only [hQ10]
  have hL0:0≤L:=Real.log_nonneg (by linarith only [hQ10])
  have hLogQ:0≤Real.log (Q:ℝ):=Real.log_nonneg (by linarith only [hQ10])
  have hLQ:L≤2*Real.log (Q:ℝ):=by
    unfold L
    rw [Real.log_mul (by norm_num) hQp.ne']
    linarith only [Real.log_le_log (by norm_num:0<(10:ℝ)) hQ10]
  have hLmin:Rmin^2≤L:=by
    unfold L
    exact (Real.le_log_iff_exp_le (by positivity)).2
      (by linarith only [hQ0,sq_nonneg (2*D+1),sq_nonneg (2*D/t+1)])
  have hRp:Rmin≤Real.sqrt L:=(Real.le_sqrt (by linarith only [hRmin]) hL0).2 hLmin
  have hR10:10≤Real.sqrt L:=hRmin.trans hRp
  have hRs:(Real.sqrt L)^2=L:=Real.sq_sqrt hL0
  have hQlog20:20≤Real.log (Q:ℝ):=by
    nlinarith only [hLQ,hR10,hRs,sq_nonneg (Real.sqrt L-10)]
  have hHsqrt:H*Real.sqrt L≤L/200:=by
    have h1:200*H≤Real.sqrt L:=(le_max_right _ _).trans hRp
    have h2:=mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
    nlinarith only [h2,hRs]
  have hHη:H*η=1/200:=by unfold η;field_simp [show H≠0 by linarith only [hH]]
  have hHR:H*R≤L/100:=calc
    _≤H*(Real.sqrt L+η*L):=mul_le_mul_of_nonneg_left hRbig (by linarith only [hH])
    _=H*Real.sqrt L+(H*η)*L:=by ring
    _≤_:=by rw [hHη];linarith only [hHsqrt]
  have hγL:γ*L≤L/100:=calc
    _≤(1/100:ℝ)*L:=mul_le_mul_of_nonneg_right hγ1 hL0
    _=_:=by ring
  let S:=H*R+γ*L
  have hS0:0≤S:=by unfold S;positivity
  have hSL:S≤L/50:=by unfold S;linarith only [hHR,hγL]
  let X:=Real.exp S
  have hX0:0<X:=Real.exp_pos _
  have hXsq:X^2≤(Q:ℝ):=by
    rw [show X^2=Real.exp (2*S) by unfold X;rw [←Real.exp_nat_mul] <;> norm_num]
    calc _≤Real.exp (Real.log (Q:ℝ)):=Real.exp_le_exp.2 (by linarith only [hSL,hLQ,hLogQ])
         _=_:=Real.exp_log hQp
  have hEll1:1+ℓ≤2*Real.exp (A*R):=by
    have h1:1≤Real.exp (A*R):=Real.one_le_exp (mul_nonneg hA hR)
    linarith only [h1,hEll]
  have hProd:m*(1+ℓ)≤2*Real.exp ((A+B)*R+γ*L):=calc
    _≤Real.exp (B*R+γ*L)*(2*Real.exp (A*R)):=mul_le_mul hM hEll1 (by linarith only [hℓ]) (by positivity)
    _=2*(Real.exp (B*R+γ*L)*Real.exp (A*R)):=by ring
    _=_:=by rw [←Real.exp_add,show B*R+γ*L+A*R=(A+B)*R+γ*L by ring]
  have hExpAB:Real.exp ((A+B)*R+γ*L)≤X:=by
    exact Real.exp_le_exp.2 (by unfold S H;nlinarith only [mul_nonneg hT hR,hR])
  have hProdX:m*(1+ℓ)≤2*X:=hProd.trans (mul_le_mul_of_nonneg_left hExpAB (by norm_num))
  have hProdPower:m*(1+ℓ)≤(Q:ℝ)^(1/10:ℝ):=calc
    _≤2*X:=hProdX
    _=Real.exp (Real.log 2+S):=by
      change 2*Real.exp S=_
      rw [Real.exp_add (Real.log 2) S,Real.exp_log (by norm_num:0<(2:ℝ))]
    _≤Real.exp (Real.log (Q:ℝ)*(1/10:ℝ)):=Real.exp_le_exp.2 (by
      have hl:Real.log 2≤1:=(Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [hl,hSL,hLQ,hQlog20])
    _=_:=(Real.rpow_def_of_pos hQp (1/10:ℝ)).symm
  have hEllP:ℓ≤(Q:ℝ)^(1/10:ℝ):=by
    refine (show ℓ≤m*(1+ℓ) from ?_).trans hProdPower
    calc ℓ≤1+ℓ:=by linarith
         _≤m*(1+ℓ):=le_mul_of_one_le_left (by linarith only [hℓ]) hm
  have hεInv:16/ε≤Real.exp (T*R):=(Real.log_le_iff_le_exp (by positivity)).1 hLog
  have hNumε:D*m*(1+ℓ)*(16/ε)≤2*D*X:=calc
    _=D*(m*(1+ℓ))*(16/ε):=by ring
    _≤D*(2*Real.exp ((A+B)*R+γ*L))*Real.exp (T*R):=
      mul_le_mul (mul_le_mul_of_nonneg_left hProd hD.le) hεInv (by positivity) (by positivity)
    _=2*D*(Real.exp ((A+B)*R+γ*L)*Real.exp (T*R)):=by ring
    _=2*D*Real.exp ((A+B+T)*R+γ*L):=by rw [←Real.exp_add,show (A+B)*R+γ*L+T*R=(A+B+T)*R+γ*L by ring]
    _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by unfold S H;linarith only [hR])) (by positivity)
  have hStrict (Y:ℝ)(hY0:0≤Y)(hY:Y^2<(Q:ℝ)):Y*X<(Q:ℝ):=by
    nlinarith only [hXsq,hY,sq_nonneg (Y-X)]
  have hDsq:(2*D)^2<(Q:ℝ):=by
    nlinarith only [hQ0,hD,Real.exp_pos (Rmin^2),sq_nonneg (2*D/t+1)]
  have hDtsq:(2*D/t)^2<(Q:ℝ):=by
    have hp:0<2*D/t:=by positivity
    nlinarith only [hQ0,hp,Real.exp_pos (Rmin^2),sq_nonneg (2*D+1)]
  have hStrictε:2*D*X<(Q:ℝ):=hStrict (2*D) (by positivity) hDsq
  have hStrictT:(2*D/t)*X<(Q:ℝ):=hStrict (2*D/t) (by positivity) hDtsq
  have hRadiusε:D*m*(1+ℓ)/(Q:ℝ)<ε/16:=by
    have h1:(D*m*(1+ℓ)*16)/ε<(Q:ℝ):=by
      calc _=D*m*(1+ℓ)*(16/ε):=by ring
           _<_:=hNumε.trans_lt hStrictε
    have h2:=(div_lt_iff₀ hε).1 h1
    apply (div_lt_iff₀ hQp).2
    linarith only [h2]
  have hRadiusT:D*m*(1+ℓ)/(Q:ℝ)<t:=by
    have h1:D*m*(1+ℓ)≤2*D*X:=calc
      _=D*(m*(1+ℓ)):=by ring
      _≤D*(2*X):=mul_le_mul_of_nonneg_left hProdX hD.le
      _=_:=by ring
    have h2:2*D*X<(Q:ℝ)*t:=by
      have he:(2*D/t)*X=(2*D*X)/t:=by ring
      exact (div_lt_iff₀ ht).1 (by rwa [←he])
    apply (div_lt_iff₀ hQp).2
    rw [mul_comm t (Q:ℝ)]
    exact h1.trans_lt h2
  have hDiameter:D*m*(1+ℓ)/(Q:ℝ)≤D*(Q:ℝ)^(-9/10:ℝ):=calc
    _=(D*(m*(1+ℓ)))/(Q:ℝ):=by ring
    _≤D*(Q:ℝ)^(1/10:ℝ)/(Q:ℝ):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hProdPower hD.le) hQp.le
    _=_:=by
      rw [show (-9/10:ℝ)=1/10-1 by norm_num,Real.rpow_sub hQp,Real.rpow_one,mul_div_assoc]
  exact ⟨hEllP,hProdPower,hRadiusε,hRadiusT,hDiameter⟩

/-- A pure power bound for the extra return passes the common
exponential hypothesis directly (B may be zero). -/
lemma power_return_to_exp {Q:ℕ}{m B R γ:ℝ}(hQ:1≤Q)(hB:0≤B)(hR:0≤R)(hγ:0≤γ)
    (hm:m≤(Q:ℝ)^γ):m≤Real.exp (B*R+γ*Real.log (10*(Q:ℝ))):=by
  have hQp:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  refine hm.trans ?_
  rw [Real.rpow_def_of_pos hQp]
  apply Real.exp_le_exp.2
  rw [Real.log_mul (by norm_num) hQp.ne']
  nlinarith only [mul_nonneg hB hR,mul_nonneg hγ (Real.log_nonneg (by norm_num:1≤(10:ℝ)))]

end GeneralMultibrot.UnboundedActualOrdinaryMixedMargin
