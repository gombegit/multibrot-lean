/- Uniform round-capture numerical budget for arbitrary k≥2.
The cost retains log k and log(1/δ), hence is useful when the
previous denominator is at most a sufficiently small power of Q. -/
module
public import GeneralMultibrot.UnboundedActualOddCaptureSchedule
@[expose] public section
noncomputable section
open Set Filter Topology
open GeneralMultibrot.UnboundedActualOddCaptureSchedule
open GeneralMultibrot.UnboundedActualCaptureNumbers
namespace GeneralMultibrot.UnboundedActualSmallPriorSchedule
set_option maxHeartbeats 4200000

theorem small_prior_capture_schedule {a σ ρ C₁₇ R₀ E:ℝ}(ha:0<a)(ha1:a≤1)(hσ:0<σ)
    (hρ:0<ρ)(hC17:0≤C₁₇)(hR₀:0<R₀)(hR₀1:R₀≤1)(hE:1≤E):
    ∃T:ℝ,∃Q₀:ℕ,1≤T∧∀Q≥Q₀,∀k:ℕ,2≤k → k≤Q →
      ∀δ:ℝ,0<δ → δ≤1 →
      let L:=Real.log (10*(Q:ℝ))
      let R:=Real.sqrt L+Real.log (k:ℝ)+Real.log (1/δ)
      let x:=a*δ^2/(8*(k:ℝ))
      let v:=a*δ^2/(2*(k:ℝ))
      let j₀:=⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*k*Real.log (2/(R₀*x^E/32))⌉₊
      ∃ε:ℝ,∃N:ℕ,1≤L∧0<ε∧ε≤1/2∧ε≤a*δ^2∧2≤N∧ε≤σ/((4*N:ℕ):ℝ)^2∧
      Real.log (16/ε)≤T*R∧(N:ℝ)≤Real.exp (T*R)∧⌈4*L^2⌉₊+1≤N∧
      (∀M:ℕ,(M:ℝ)≤1+8/ρ*Real.log (16/ε)→
        j₀+(M+1)*⌈(E-1)*Real.log (1/x)/v⌉₊+⌈40*Real.log (1/ε)/v⌉₊≤N):=by
  let A:=Ck C₁₇ R₀ E a
  have hA:0≤A:=Ck_nonneg hC17 hR₀ hR₀1 (by linarith) ha
  let c₀:=min 1 (min σ a)
  have hc₀:0<c₀:=by unfold c₀;positivity
  have hc₀1:c₀≤1:=min_le_left _ _
  have hc₀σ:c₀≤σ:=(min_le_right _ _).trans (min_le_left _ _)
  have hc₀a:c₀≤a:=(min_le_right _ _).trans (min_le_right _ _)
  let Clog:=Real.log (1024/c₀)+12
  have hClog:1≤Clog:=by
    have hl:0≤Real.log (1024/c₀):=Real.log_nonneg (by rw [le_div_iff₀ hc₀];linarith)
    unfold Clog;linarith
  let Cx:=Real.log (8/a)+2
  have hCx:0<Cx:=by
    have hl:0≤Real.log (8/a):=Real.log_nonneg (by rw [le_div_iff₀ ha];linarith)
    unfold Cx;linarith
  let Cℓ:=Real.log 2+3*Cx
  have hCℓ:0<Cℓ:=by unfold Cℓ;positivity
  let CM:=2+8/ρ*Clog
  have hCM:0≤CM:=by unfold CM;positivity
  let CJ:=10+A+A*Cℓ+CM*(1+A*Cℓ)+1+A*(Cℓ+40*Clog)
  have hCJ:0<CJ:=by unfold CJ;positivity
  let T:=max 6 Clog
  have hT:1≤T:=by unfold T;linarith [le_max_left (6:ℝ) Clog]
  obtain ⟨W,hW⟩:=eventually_atTop.1 (eventual_poly_le_exp CJ 4)
  let Rmin:=max 1 W
  have hRmin:1≤Rmin:=le_max_left _ _
  let Q₀:ℕ:=⌈Real.exp (Rmin^2)/10+4⌉₊
  refine ⟨T,Q₀,hT,?_⟩
  intro Q hQ k hk2 hkQ δ hδ hδ1
  let L:=Real.log (10*(Q:ℝ))
  let Rpre:=Real.sqrt L
  let w:=Real.log (k:ℝ)
  let u:=Real.log (1/δ)
  let R:=Rpre+w+u
  have hQ0:Real.exp (Rmin^2)/10+4≤(Q:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hQ)
  have hQpos:0<(Q:ℝ):=by linarith [Real.exp_pos (Rmin^2)]
  have hLmin:Rmin^2≤L:=by
    unfold L
    exact (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  have hL0:0≤L:=le_trans (sq_nonneg _) hLmin
  have hRpreBig:Rmin≤Rpre:=(Real.le_sqrt (by linarith) hL0).2 hLmin
  have hRp1:1≤Rpre:=hRmin.trans hRpreBig
  have hRs:Rpre^2=L:=Real.sq_sqrt hL0
  have hL1:1≤L:=by rw [←hRs];nlinarith only [hRp1]
  have hk2R:(2:ℝ)≤k:=by exact_mod_cast hk2
  have hk0:0<(k:ℝ):=by linarith
  have hw:0≤w:=Real.log_nonneg (by linarith)
  have hu:0≤u:=Real.log_nonneg (by rw [le_div_iff₀ hδ];linarith)
  have hRpR:Rpre≤R:=by unfold R;linarith only [hw,hu]
  have hR:1≤R:=hRp1.trans hRpR
  have hR2:L≤R^2:=by rw [←hRs];exact pow_le_pow_left₀ (by linarith only [hRp1]) hRpR _
  have hR4:1≤R^4:=one_le_pow₀ hR
  have hRR4:R≤R^4:=le_self_pow₀ hR (by norm_num)
  have hRpoly:CJ*R^4≤Real.exp R:=hW _ ((le_max_right _ _).trans (hRpreBig.trans hRpR))
  let N:=⌈Real.exp (5*R)⌉₊
  have hNlo:Real.exp (5*R)≤(N:ℝ):=Nat.le_ceil _
  have hN2:2≤N:=by
    have hh:2≤Real.exp (5*R):=by linarith only [Real.add_one_le_exp (5*R),hR]
    exact_mod_cast hh.trans hNlo
  have hNR:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hNhi:(N:ℝ)≤2*Real.exp (5*R):=by
    have h1:1≤Real.exp (5*R):=Real.one_le_exp (by positivity)
    have hh:(N:ℝ)≤Real.exp (5*R)+1:=(Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    linarith only [h1,hh]
  have hNbound:(N:ℝ)≤Real.exp (T*R):=by
    have hh:2≤Real.exp R:=by linarith only [Real.add_one_le_exp R,hR]
    calc _≤2*Real.exp (5*R):=hNhi
         _≤Real.exp R*Real.exp (5*R):=mul_le_mul_of_nonneg_right hh (by positivity)
         _=Real.exp (6*R):=by rw [←Real.exp_add];congr 1;ring
         _≤_:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let ε₀:=c₀*δ^2
  have hδ2:δ^2≤1:=by nlinarith
  have hε₀:0<ε₀:=by unfold ε₀;positivity
  have hε₀1:ε₀≤1:=(mul_le_of_le_one_right hc₀.le hδ2).trans hc₀1
  have hε₀σ:ε₀≤σ:=(mul_le_of_le_one_right hc₀.le hδ2).trans hc₀σ
  have hε₀a:ε₀≤a*δ^2:=mul_le_mul_of_nonneg_right hc₀a (by positivity)
  let ε:=ε₀/(16*(N:ℝ)^2)
  have hε:0<ε:=by unfold ε;positivity
  have hε1:ε≤1/2:=by
    unfold ε;rw [div_le_iff₀ (by positivity)]
    have hN2':(2:ℝ)≤N:=by exact_mod_cast hN2
    nlinarith only [hε₀1,hN2']
  have hεa:ε≤a*δ^2:=by
    have hh:1≤16*(N:ℝ)^2:=by
      have hN2':(2:ℝ)≤N:=by exact_mod_cast hN2
      nlinarith only [hN2']
    exact (div_le_self hε₀.le hh).trans hε₀a
  have hεσ:ε≤σ/((4*N:ℕ):ℝ)^2:=by
    unfold ε;push_cast
    rw [mul_pow,show (4:ℝ)^2=16 by norm_num]
    exact div_le_div_of_nonneg_right hε₀σ (by positivity)
  have hLogN:Real.log (N:ℝ)≤Real.log 2+5*R:=by
    have hh:=Real.log_le_log hNR hNhi
    rwa [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hh
  have hLog:Real.log (16/ε)≤Clog*R:=by
    have hEq:16/ε=(256/ε₀)*(N:ℝ)^2:=by unfold ε;field_simp;ring
    rw [hEq,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have hE:Real.log (256/ε₀)+2*Real.log 2=Real.log (1024/ε₀):=by
      have h4:Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
      rw [←h4,←Real.log_mul (by positivity) (by norm_num)];congr 1;ring
    have hεlog:Real.log (1024/ε₀)=Real.log (1024/c₀)+2*u:=by
      rw [show 1024/ε₀=(1024/c₀)*(1/δ)^2 by unfold ε₀;field_simp]
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      norm_num [u]
    have huR:u≤R:=by unfold R;linarith only [hRp1,hw]
    have hC0:0≤Real.log (1024/c₀):=Real.log_nonneg (by rw [le_div_iff₀ hc₀];linarith)
    unfold Clog
    nlinarith only [hLogN,hE,hεlog,huR,mul_nonneg hC0 (show 0≤R-1 by linarith only [hR])]
  have hLog2:Real.log (2/ε)≤Clog*R:=(Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε.le)).trans hLog
  have hDepth:⌈4*L^2⌉₊+1≤N:=by
    have hceil:(⌈4*L^2⌉₊:ℝ)≤4*L^2+1:=(Nat.ceil_lt_add_one (by positivity)).le
    have hLsq:L^2≤R^4:=calc
      _≤(R^2)^2:=pow_le_pow_left₀ hL0 hR2 _
      _=_:=by ring
    have hCJ6:6≤CJ:=by
      unfold CJ
      have hs0:0≤A*Cℓ:=by positivity
      have hs1:0≤CM*(1+A*Cℓ):=by positivity
      have hs2:0≤A*(Cℓ+40*Clog):=by positivity
      linarith only [hA,hs0,hs1,hs2]
    have h:((⌈4*L^2⌉₊+1:ℕ):ℝ)≤(N:ℝ):=by
      push_cast
      calc _≤4*L^2+2:=by linarith only [hceil]
           _≤4*R^4+2:=by linarith only [hLsq]
           _≤CJ*R^4:=by nlinarith only [hCJ6,hR4,mul_nonneg (show 0≤CJ-6 by linarith only [hCJ6]) (show 0≤R^4 by positivity)]
           _≤Real.exp R:=hRpoly
           _≤Real.exp (5*R):=Real.exp_le_exp.2 (by linarith only [hR])
           _≤N:=hNlo
    exact Nat.cast_le.1 h
  refine ⟨ε,N,hL1,hε,hε1,hεa,hN2,hεσ,hLog.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),hNbound,hDepth,?_⟩
  intro M hM
  let x:=a*δ^2/(8*(k:ℝ))
  have hx:0<x:=by unfold x;positivity
  have hx1:x≤1:=by unfold x;rw [div_le_one (by positivity)];nlinarith only [ha1,hδ2,hk2R,mul_le_mul_of_nonneg_right hδ2 ha.le]
  have hM':((M+1:ℕ):ℝ)≤CM*R:=by
    push_cast;unfold CM
    nlinarith only [hM,hR,mul_le_mul_of_nonneg_left hLog (show 0≤8/ρ by positivity)]
  have hLogx:Real.log (1/x)≤Cx*R:=by
    have he:1/x=(8/a)*(k:ℝ)*(1/δ)^2:=by unfold x;field_simp
    rw [he,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have hl:0≤Real.log (8/a):=Real.log_nonneg (by rw [le_div_iff₀ ha];linarith)
    unfold Cx
    change Real.log (8/a)+w+2*u≤(Real.log (8/a)+2)*R
    have hwu:w+2*u≤2*R:=by unfold R;linarith only [hRp1,hw]
    nlinarith only [hwu,mul_nonneg hl (show 0≤R-1 by linarith only [hR])]
  let ℓ:=Real.log (2/(1*x^3))
  have hEl:=ell_facts hx hx1
  have hxLog0:0≤Real.log (1/x):=hEl.1
  have hℓ0:0≤ℓ:=by unfold ℓ;rw [hEl.2.1];positivity
  have hℓ:ℓ≤Cℓ*R:=by
    unfold ℓ Cℓ;rw [hEl.2.1]
    have hlog:0≤Real.log 2:=Real.log_nonneg (by norm_num)
    nlinarith only [hLogx,mul_nonneg hlog (show 0≤R-1 by linarith only [hR])]
  let Y:=Real.exp (2*R)
  have hY1:1≤Y:=Real.one_le_exp (by positivity)
  have hkY:(k:ℝ)≤Y:=by
    have hh:Real.exp w=(k:ℝ):=Real.exp_log hk0
    rw [←hh];exact Real.exp_le_exp.2 (by unfold R;linarith only [hRp1,hw,hu])
  have hKDY:(k:ℝ)*(1/δ)^2≤Y:=by
    have hkw:Real.exp w=(k:ℝ):=Real.exp_log hk0
    have huE:Real.exp u=1/δ:=Real.exp_log (by positivity)
    rw [←hkw,←huE,←Real.exp_nat_mul,←Real.exp_add]
    exact Real.exp_le_exp.2 (by unfold R;push_cast;linarith only [hRp1,hw])
  have hCore: (2*L^2+A*Real.sqrt L+A*k*ℓ)+((M+1:ℕ):ℝ)*(1+A*k*(1/δ)^2*ℓ)+
      (1+A*k*(1/δ)^2*(ℓ+40*Real.log (2/ε)))≤CJ*R^4*Y:=by
    have h1:2*L^2≤2*R^4*Y:=by
      have hLsq:L^2≤R^4:=calc _≤(R^2)^2:=pow_le_pow_left₀ hL0 hR2 _
                             _=_:=by ring
      exact (mul_le_mul_of_nonneg_left hLsq (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hY1)
    have h2:A*Real.sqrt L≤A*R^4*Y:=(mul_le_mul_of_nonneg_left (hRpR.trans hRR4) hA).trans (le_mul_of_one_le_right (by positivity) hY1)
    have h3:A*k*ℓ≤A*Cℓ*R^4*Y:=calc
      _≤A*Y*(Cℓ*R):=mul_le_mul (mul_le_mul_of_nonneg_left hkY hA) hℓ hℓ0 (by positivity)
      _=(A*Cℓ)*R*Y:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRR4 (by positivity)) (by positivity)
    have hturn:A*k*(1/δ)^2*ℓ≤(A*Cℓ)*R*Y:=calc
      _=A*((k:ℝ)*(1/δ)^2)*ℓ:=by ring
      _≤A*Y*(Cℓ*R):=mul_le_mul (mul_le_mul_of_nonneg_left hKDY hA) hℓ hℓ0 (by positivity)
      _=_:=by ring
    have hRY:1≤R*Y:=hR.trans (le_mul_of_one_le_right (by positivity) hY1)
    have hR2R4:R^2≤R^4:=pow_le_pow_right₀ hR (by norm_num)
    have h4:((M+1:ℕ):ℝ)*(1+A*k*(1/δ)^2*ℓ)≤CM*(1+A*Cℓ)*R^4*Y:=calc
      _≤(CM*R)*(1+(A*Cℓ)*R*Y):=mul_le_mul hM' (by linarith only [hturn]) (by positivity) (by positivity)
      _≤(CM*R)*((1+A*Cℓ)*(R*Y)):=mul_le_mul_of_nonneg_left (by linarith only [hRY]) (by positivity)
      _=(CM*(1+A*Cℓ))*R^2*Y:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2R4 (by positivity)) (by positivity)
    have hlast:ℓ+40*Real.log (2/ε)≤(Cℓ+40*Clog)*R:=by linarith only [hℓ,hLog2]
    have hl0:0≤ℓ+40*Real.log (2/ε):=by
      have hh:0≤Real.log (2/ε):=Real.log_nonneg (by rw [le_div_iff₀ hε];linarith)
      positivity
    have h5:1+A*k*(1/δ)^2*(ℓ+40*Real.log (2/ε))≤(1+A*(Cℓ+40*Clog))*R^4*Y:=calc
      _=1+A*((k:ℝ)*(1/δ)^2)*(ℓ+40*Real.log (2/ε)):=by ring
      _≤1+A*Y*((Cℓ+40*Clog)*R):=by
        have hh:=mul_le_mul (mul_le_mul_of_nonneg_left hKDY hA) hlast hl0 (show 0≤A*Y by positivity)
        linarith only [hh]
      _=1+(A*(Cℓ+40*Clog))*R*Y:=by ring
      _≤(1+A*(Cℓ+40*Clog))*(R*Y):=by linarith only [hRY]
      _≤_:=by rw [mul_assoc (1+A*(Cℓ+40*Clog))];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRR4 (by positivity)) (by positivity)
    unfold CJ
    linarith only [h1,h2,h3,h4,h5,show 0≤R^4*Y by positivity]
  have hCount:=small_bound hC17 hR₀ hR₀1 hE ha ha1 hk2R hδ hδ1 hL0 hε (by linarith only [hε1]) (show (0:ℝ)≤40 by norm_num) M
  have hCeil:((⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*k*Real.log (2/(R₀*x^E/32))⌉₊+
      (M+1)*⌈(E-1)*Real.log (1/x)/(a*δ^2/(2*k))⌉₊+⌈40*Real.log (1/ε)/(a*δ^2/(2*k))⌉₊:ℕ):ℝ)≤(N:ℝ):=by
    refine hCount.trans (hCore.trans ?_)
    calc CJ*R^4*Y≤Real.exp R*Y:=mul_le_mul_of_nonneg_right hRpoly (by positivity)
         _=Real.exp (3*R):=by unfold Y;rw [←Real.exp_add];congr 1;ring
         _≤Real.exp (5*R):=Real.exp_le_exp.2 (by linarith only [hR])
         _≤N:=hNlo
  exact Nat.cast_le.1 hCeil

end GeneralMultibrot.UnboundedActualSmallPriorSchedule
