/- Large prior denominator scalar capture budget, including polynomially
small designated-root separation. Degree-only exponents are explicit;
no finite enumeration of Q, k or period. -/
module
public import GeneralMultibrot.UnboundedActualOddCaptureSchedule
@[expose] public section
noncomputable section
open Set Filter Topology
open GeneralMultibrot.UnboundedActualOddCaptureSchedule
namespace GeneralMultibrot.UnboundedActualLargePriorSchedule
set_option maxHeartbeats 4200000

theorem large_prior_capture_schedule {a σ ρ C₁₇ B₀ Acenter K Kprior θ:ℝ}
    (ha:0<a)(hσ:0<σ)(hρ:0<ρ)(hC17:0≤C₁₇)(hθ:0<θ)
    (hB₀:1≤B₀)(hAcenter:1≤Acenter)(hK:32≤K)(hPrior:0≤Kprior)
    {m CE:ℕ}(hm:1≤m)(hCE:1≤CE):
    ∃b T:ℝ,∃Q₀:ℕ,0<b∧b≤1∧1≤T∧∀Q≥Q₀,∀k:ℕ,k≤Q →
      let L:=Real.log (10*(Q:ℝ))
      θ*L≤Real.log (k:ℝ) → ∀δ:ℝ,0<δ → δ≤1 → Real.log (1/δ)≤b*L →
      ∃Bδ aL ε:ℝ,∃N:ℕ,
      Kprior<(k:ℝ)∧2≤k∧1≤L∧Real.log (10*(k:ℝ))≤L∧
      2≤Bδ∧1/δ≤Bδ∧Real.log (1/δ)≤L∧Real.exp (Real.sqrt L)≤Bδ∧
      B₀*Acenter*L≤Bδ∧K≤Bδ∧Bδ^(m+1)≤(k:ℝ)∧Bδ^CE≤(k:ℝ)∧
      Bδ^CE≤aL∧200000000*Bδ^m≤aL∧(448*Real.log (16/ε))^2≤aL∧
      2*(Bδ*Bδ^CE)^CE<(k:ℝ)∧2*(Bδ*(Bδ*aL)^CE)^CE<(k:ℝ)∧
      0<ε∧ε≤1/2∧ε≤a*δ^2∧2≤N∧ε≤σ/((4*N:ℕ):ℝ)^2∧
      Real.log (16/ε)≤T*(Real.sqrt L+Real.log (1/δ))∧(N:ℝ)≤Real.exp (T*(Real.sqrt L+Real.log (1/δ)))∧⌈4*L^2⌉₊+1≤N∧
      (∀M:ℕ,(M:ℝ)≤1+8/ρ*Real.log (16/ε)→
        ⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*(Bδ*Bδ^CE)^CE⌉₊
        +(M+1)*⌈4*(Bδ*Bδ^CE)^CE/(a*δ^2)⌉₊+
        ⌈4*(Bδ*(Bδ*aL)^CE)^CE/(a*δ^2)⌉₊≤N):=by
  let mA:=m+CE+1
  let s₁:=CE*(1+CE)
  let s₂:=CE*(1+CE*(1+mA))
  have hs1:s₁≤s₂:=by
    unfold s₁ s₂
    exact Nat.mul_le_mul_left CE (Nat.add_le_add_left (Nat.le_mul_of_pos_right CE (by omega:0<1+mA)) 1)
  have hsm:m+1≤s₂:=by
    have h1:m+1≤1+mA:=by unfold mA;omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (by omega:0<CE)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega:0<CE))))
  have hsCE:CE≤s₂:=by unfold s₂;exact Nat.le_mul_of_pos_right _ (by omega)
  let t:ℝ:=2*(s₂:ℝ)+4
  have ht:2≤t:=by unfold t;linarith [Nat.cast_nonneg (α:=ℝ) s₂]
  let b:=min 1 (θ/(8*((s₂:ℝ)+1)))
  have hb:0<b:=by unfold b;positivity
  have hb1:b≤1:=min_le_left _ _
  have hbθ:b≤θ/(8*((s₂:ℝ)+1)):=min_le_right _ _
  have hb4:2*(s₂:ℝ)*b≤θ/4:=by
    have hx:0≤(s₂:ℝ):=Nat.cast_nonneg _
    have hh:= (le_div_iff₀ (show 0<8*((s₂:ℝ)+1) by positivity)).1 hbθ
    nlinarith only [hh,hb]
  let c₀:=min 1 (min σ a)
  have hc₀:0<c₀:=by unfold c₀;positivity
  have hc₀1:c₀≤1:=min_le_left _ _
  have hc₀σ:c₀≤σ:=(min_le_right _ _).trans (min_le_left _ _)
  have hc₀a:c₀≤a:=(min_le_right _ _).trans (min_le_right _ _)
  let Clog:=Real.log (1024/c₀)+2+2*t
  have hClog:1≤Clog:=by
    have h1:1≤1024/c₀:=by rw [le_div_iff₀ hc₀];linarith
    unfold Clog;linarith [Real.log_nonneg h1]
  let CM:=2+8/ρ*Clog
  have hCM:0≤CM:=by unfold CM;positivity
  let Cb:=4/a
  have hCb:0<Cb:=by unfold Cb;positivity
  let CJ:=2+2*C₁₇+2+CM*(1+Cb)+1+Cb
  have hCJ:0<CJ:=by unfold CJ;positivity
  let T:=max (t+1) Clog
  have hT:1≤T:=by unfold T;linarith [le_max_left (t+1) Clog]
  have hTt:t+1≤T:=le_max_left _ _
  have hTlog:Clog≤T:=le_max_right _ _
  have hPoly0:=eventual_poly_le_exp (B₀*Acenter) 2
  have hPoly1:=eventual_poly_le_exp ((448*Clog)^2) 2
  have hPoly2:=eventual_poly_le_exp CJ 4
  have hBigC:=eventual_poly_le_exp (max (max K 200000000) (max (Kprior+4) 2)) 0
  obtain ⟨R₀,hR₀⟩:=eventually_atTop.1 (hPoly0.and (hPoly1.and (hPoly2.and hBigC)))
  let Rmin:=max 1 (max R₀ (8*((s₂:ℝ)+1)/θ))
  have hRmin:1≤Rmin:=le_max_left _ _
  let Q₀:ℕ:=⌈Real.exp (Rmin^2)/10+4⌉₊
  refine ⟨b,T,Q₀,hb,hb1,hT,?_⟩
  intro Q hQQ k hkQ L hkθ δ hδ hδ1 hvB
  have hQ₀:Real.exp (Rmin^2)/10+4≤(Q:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hQQ)
  have hQ4:4≤Q:=by
    have h:(4:ℝ)≤Q:=by linarith [Real.exp_pos (Rmin^2)]
    exact_mod_cast h
  have hQpos:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  have hL:Rmin^2≤L:=by
    unfold L
    exact (Real.le_log_iff_exp_le (mul_pos (by norm_num) hQpos)).2 (by linarith)
  have hLR:0≤L:=le_trans (sq_nonneg _) hL
  let Rpre:=Real.sqrt L
  have hRs:Rpre^2=L:=Real.sq_sqrt hLR
  have hRpreBig:Rmin≤Rpre:=(Real.le_sqrt (by linarith : 0≤Rmin) hLR).2 hL
  have hRpre:1≤Rpre:=hRmin.trans hRpreBig
  have hL1:1≤L:=by rw [←hRs];nlinarith only [hRpre]
  let v:=Real.log (1/δ)
  have hv:0≤v:=Real.log_nonneg (by rw [le_div_iff₀ hδ];linarith)
  let R:=Rpre+v
  have hRpR:Rpre≤R:=by unfold R;linarith only [hv]
  have hR:1≤R:=hRpre.trans hRpR
  have hRlarge:8*((s₂:ℝ)+1)/θ≤Rpre:=(le_max_right _ _).trans ((le_max_right _ _).trans hRpreBig)
  have hRpoly:R₀≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans (hRpreBig.trans hRpR))
  have hLR2:L≤R^2:=by rw [←hRs];exact pow_le_pow_left₀ (by linarith only [hRpre]) hRpR _
  obtain ⟨hPoly0R,hPoly1R,hPoly2R,hBigCR⟩:=hR₀ R hRpoly
  have hBigC':max (max K 200000000) (max (Kprior+4) 2)≤Real.exp R:=by simpa using hBigCR
  have hkpos:0<(k:ℝ):=by
    by_contra! h
    have h0:k=0:=by exact_mod_cast (le_antisymm h (Nat.cast_nonneg _))
    rw [h0,Nat.cast_zero,Real.log_zero] at hkθ
    have hp:0<θ*L:=by positivity
    linarith only [hkθ,hp]
  let ε₀:=c₀*δ^2
  have hε₀:0<ε₀:=by unfold ε₀;positivity
  have hδ2:δ^2≤1:=by nlinarith only [hδ,hδ1,sq_nonneg δ]
  have hε₀1:ε₀≤1:=(mul_le_of_le_one_right hc₀.le hδ2).trans hc₀1
  have hε₀σ:ε₀≤σ:=(mul_le_of_le_one_right hc₀.le hδ2).trans hc₀σ
  have hε₀δ:ε₀≤a*δ^2:=mul_le_mul_of_nonneg_right hc₀a (by positivity)
  let Bδ:=Real.exp (2*R)
  let aL:=Bδ^mA
  let N:=⌈Real.exp (t*R)⌉₊
  let ε:=ε₀/(16*(N:ℝ)^2)
  have hB1:1≤Bδ:=by unfold Bδ;exact Real.one_le_exp (by positivity)
  have hBE:Real.exp R≤Bδ:=Real.exp_le_exp.2 (by linarith only [hR])
  have h200:200000000≤Bδ:=((le_max_right _ _).trans (le_max_left _ _)).trans (hBigC'.trans hBE)
  have hB2:2≤Bδ:=((le_max_right _ _).trans (le_max_right _ _)).trans (hBigC'.trans hBE)
  have hKB:K≤Bδ:=((le_max_left _ _).trans (le_max_left _ _)).trans (hBigC'.trans hBE)
  have hδB:1/δ≤Bδ:=by
    have hvE:Real.exp v=1/δ:=Real.exp_log (by positivity)
    rw [←hvE]
    exact (Real.exp_le_exp.2 (by unfold R;linarith only [hRpre])).trans hBE
  have hBase:B₀*Acenter*L≤Bδ:=(mul_le_mul_of_nonneg_left hLR2 (by positivity)).trans (hPoly0R.trans hBE)
  have hδL:Real.log (1/δ)≤L:=hvB.trans (mul_le_of_le_one_left hLR hb1)
  have hkL:Real.log (10*(k:ℝ))≤L:=Real.log_le_log (mul_pos (by norm_num) hkpos) (by gcongr)
  have hN2:2≤N:=by
    have hExp2:2<Real.exp (t*R):=by
      apply (Real.log_lt_iff_lt_exp (by norm_num)).1
      have hh:Real.log 2≤1:=(Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      nlinarith [mul_nonneg (show 0≤t-2 by linarith) (show 0≤R by linarith)]
    have h: (2:ℝ)≤N:=hExp2.le.trans (Nat.le_ceil _)
    exact_mod_cast h
  have hNR:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hNlo:Real.exp (t*R)≤(N:ℝ):=Nat.le_ceil _
  have hNhi:(N:ℝ)≤2*Real.exp (t*R):=by
    have h1:1≤Real.exp (t*R):=Real.one_le_exp (by positivity)
    have hh: (N:ℝ)≤Real.exp (t*R)+1:=(Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    linarith
  have hNbound:(N:ℝ)≤Real.exp (T*R):=by
    have h2:2*Real.exp (t*R)≤Real.exp ((t+1)*R):=by
      have h2':(2:ℝ)≤Real.exp R:=by linarith only [hR,Real.add_one_le_exp R]
      calc _≤Real.exp (t*R)*Real.exp R:=by
             rw [mul_comm (2:ℝ)]
             exact mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le
           _=Real.exp ((t+1)*R):=by rw [←Real.exp_add];congr 1;ring
    exact hNhi.trans (h2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hTt (by linarith only [hR]))))
  have hεP:0<ε:=by unfold ε;positivity
  have hε1:ε≤1/2:=by
    unfold ε;rw [div_le_iff₀ (by positivity)]
    have hN2':(2:ℝ)≤N:=by exact_mod_cast hN2
    nlinarith
  have hεa:ε≤a*δ^2:=by
    have hD:1≤16*(N:ℝ)^2:=by
      have hN2':(2:ℝ)≤N:=by exact_mod_cast hN2
      nlinarith
    exact (div_le_self hε₀.le hD).trans hε₀δ
  have hεσ:ε≤σ/((4*N:ℕ):ℝ)^2:=by
    unfold ε
    push_cast
    rw [mul_pow,show (4:ℝ)^2=16 by norm_num]
    exact div_le_div_of_nonneg_right hε₀σ (by positivity)
  have hLogN:Real.log (N:ℝ)≤Real.log 2+t*R:=by
    have h:=Real.log_le_log hNR hNhi
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at h
    exact h
  have hLog:Real.log (16/ε)≤Clog*R:=by
    have hEq:16/ε=(256/ε₀)*(N:ℝ)^2:=by unfold ε;field_simp;ring
    rw [hEq,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have hC:0≤Real.log (1024/c₀):=Real.log_nonneg (by rw [le_div_iff₀ hc₀];linarith)
    have hE:Real.log (256/ε₀)+2*Real.log 2=Real.log (1024/ε₀):=by
      have h4:Real.log 4=2*Real.log 2:=by
        rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
        norm_num
      rw [←h4,←Real.log_mul (by positivity) (by norm_num)];congr 1;ring
    have hεlog:Real.log (1024/ε₀)=Real.log (1024/c₀)+2*v:=by
      rw [show 1024/ε₀=(1024/c₀)*(1/δ)^2 by unfold ε₀;field_simp]
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      norm_num [v]
    unfold Clog
    have hvR:v≤R:=by unfold R;linarith only [hRpre]
    nlinarith only [hLogN,hE,hεlog,hvR,mul_nonneg hC (show 0≤R-1 by linarith only [hR])]
  have hLogNon:0≤Real.log (16/ε):=Real.log_nonneg (by rw [le_div_iff₀ hεP];linarith)
  have haLCE:Bδ^CE≤aL:=pow_le_pow_right₀ hB1 (by unfold mA;omega)
  have haLm:200000000*Bδ^m≤aL:=calc
    _≤Bδ*Bδ^m:=mul_le_mul_of_nonneg_right h200 (by positivity)
    _=Bδ^(m+1):=by rw [pow_succ];ring
    _≤aL:=pow_le_pow_right₀ hB1 (by unfold mA;omega)
  have hALLog:(448*Real.log (16/ε))^2≤aL:=calc
    _≤(448*Clog*R)^2:=by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hLog (by norm_num)
    _=(448*Clog)^2*R^2:=by ring
    _≤Real.exp R:=hPoly1R
    _≤Bδ:=hBE
    _≤aL:=by calc Bδ=Bδ^1:=by rw [pow_one]
                   _≤aL:=pow_le_pow_right₀ hB1 (by unfold mA;omega)
  have hs₂:Bδ^(s₂)=Real.exp (2*(s₂:ℝ)*R):=exp_nat_power _ _
  have haL'' : (Bδ*(Bδ*aL)^CE)^CE=Bδ^s₂:=by
    unfold aL s₂
    rw [←pow_succ' Bδ,←pow_mul,←pow_succ',←pow_mul]
    congr 1;ring
  have ha₁':(Bδ*Bδ^CE)^CE=Bδ^s₁:=by
    unfold s₁
    rw [←pow_succ',←pow_mul]
    congr 1;ring
  have hKbig:2*Bδ^s₂<(k:ℝ):=by
    have hθR:8*((s₂:ℝ)+1)≤θ*Rpre:=by
      have hh:8*((s₂:ℝ)+1)≤Rpre*θ:=(div_le_iff₀ hθ).1 hRlarge
      linarith only [hh]
    have hRpart:2*(s₂:ℝ)*Rpre≤θ/4*L:=by
      have hh:2*(s₂:ℝ)≤θ/4*Rpre:=by linarith only [hθR]
      calc _≤(θ/4*Rpre)*Rpre:=mul_le_mul_of_nonneg_right hh (by positivity)
           _=θ/4*L:=by rw [←hRs];ring
    have hvpart:2*(s₂:ℝ)*v≤θ/4*L:=calc
      _≤2*(s₂:ℝ)*(b*L):=mul_le_mul_of_nonneg_left hvB (by positivity)
      _=(2*(s₂:ℝ)*b)*L:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hb4 hLR
    have hθL:8≤θ*L:=by
      have hh:8≤θ*Rpre:=by linarith only [hθR,Nat.cast_nonneg (α:=ℝ) s₂]
      calc _≤θ*Rpre:=hh
           _≤(θ*Rpre)*Rpre:=le_mul_of_one_le_right (by positivity) hRpre
           _=θ*L:=by rw [←hRs];ring
    have htot:Real.log 2+2*(s₂:ℝ)*R<Real.log (k:ℝ):=by
      have hlog2:Real.log 2≤1:=(Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      unfold R
      linarith only [hRpart,hvpart,hθL,hlog2,hkθ]
    have hh:=Real.exp_lt_exp.2 htot
    rw [Real.exp_add,Real.exp_log (by norm_num),Real.exp_log hkpos,←hs₂] at hh
    exact hh
  have hk2:2≤k:=by
    have hS:1≤s₂:=hCE.trans hsCE
    have hPk:1≤Bδ^s₂:=one_le_pow₀ hB1
    have hh:(2:ℝ)≤k:=by nlinarith only [hKbig,hPk]
    exact_mod_cast hh
  have hkBudget:Bδ^(m+1)≤(k:ℝ):=
    (pow_le_pow_right₀ hB1 hsm).trans (by nlinarith only [hKbig,show 0≤Bδ^s₂ by positivity])
  have hkCE:Bδ^CE≤(k:ℝ):=
    (pow_le_pow_right₀ hB1 hsCE).trans (by nlinarith only [hKbig,show 0≤Bδ^s₂ by positivity])
  have hkBig:2*(Bδ*Bδ^CE)^CE<(k:ℝ):=by
    rw [ha₁']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hs1) (by norm_num)).trans_lt hKbig
  have hkLarge:2*(Bδ*(Bδ*aL)^CE)^CE<(k:ℝ):=by rw [haL'']; exact hKbig
  have hkPrior:Kprior<(k:ℝ):=by
    have h:Kprior+4≤Bδ:=((le_max_left _ _).trans (le_max_right _ _)).trans (hBigC'.trans hBE)
    have hS:1≤s₂:=hCE.trans hsCE
    have hBB:Bδ≤Bδ^s₂:=by simpa only [pow_one] using (pow_le_pow_right₀ hB1 hS)
    nlinarith only [h,hBB,hKbig]
  have hlBudget:⌈4*L^2⌉₊+1≤N:=by
    have hceil:(⌈4*L^2⌉₊:ℝ)≤4*L^2+1:=(Nat.ceil_lt_add_one (by positivity)).le
    have hCM2:2≤CM:=by
      unfold CM
      have hPos:0≤8/ρ*Clog:=by positivity
      linarith only [hPos]
    have hProd:2≤CM*(1+Cb):=by
      exact hCM2.trans (le_mul_of_one_le_right (by linarith only [hCM2]) (by linarith only [hCb]))
    have hCJ6:6≤CJ:=by
      unfold CJ
      linarith only [hProd,hC17,hCb]
    have hR4:1≤R^4:=one_le_pow₀ hR
    have h:((⌈4*L^2⌉₊+1:ℕ):ℝ)≤(N:ℝ):=by
      push_cast
      calc _≤4*L^2+2:=by linarith only [hceil]
           _≤4*R^4+2:=by
             have hsq:L^2≤R^4:=calc
               _≤(R^2)^2:=pow_le_pow_left₀ hLR hLR2 _
               _=_:=by ring
             linarith only [hsq]
           _≤CJ*R^4:=by nlinarith only [hCJ6,hR4,mul_nonneg (show 0≤CJ-6 by linarith only [hCJ6]) (show 0≤R^4 by positivity)]
           _≤Real.exp R:=hPoly2R
           _≤Real.exp (t*R):=Real.exp_le_exp.2 (by nlinarith only [hR,ht,mul_nonneg (show 0≤t-2 by linarith only [ht]) (show 0≤R by linarith only [hR])])
           _≤N:=hNlo
    exact_mod_cast h
  refine ⟨Bδ,aL,ε,N,hkPrior,hk2,hL1,hkL,hB2,hδB,hδL,(Real.exp_le_exp.2 hRpR).trans hBE,hBase,hKB,hkBudget,hkCE,haLCE,haLm,hALLog,hkBig,hkLarge,hεP,hε1,hεa,hN2,hεσ,
    hLog.trans (mul_le_mul_of_nonneg_right hTlog (by linarith)),hNbound,hlBudget,?_⟩
  intro M hM
  have hM' : ((M+1:ℕ):ℝ)≤CM*R:=by
    push_cast
    unfold CM
    nlinarith only [hM,hR,mul_le_mul_of_nonneg_left hLog (show 0≤8/ρ by positivity)]
  have hA₁:1≤(Bδ*Bδ^CE)^CE:=by rw [ha₁'];exact one_le_pow₀ hB1
  have hA₂:0≤(Bδ*(Bδ*aL)^CE)^CE:=by positivity
  have hCount:=GeneralMultibrot.UnboundedActualCaptureNumbers.large_bound hC17 ha hδ hLR hA₁ hA₂ M
  let Cc:=4/(a*δ^2)
  have hCc:0<Cc:=by unfold Cc;positivity
  have hCδ:4/a*(1/δ)^2=Cc:=by unfold Cc;field_simp
  have hδSq:(1/δ)^2≤Bδ:=by
    have hvE:Real.exp v=1/δ:=Real.exp_log (by positivity)
    rw [←hvE,←Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by unfold R;push_cast;linarith only [hRpre])
  have hCcB:Cc≤Cb*Bδ:=by rw [←hCδ];exact mul_le_mul_of_nonneg_left hδSq (by positivity)
  let Y:=Bδ^(s₂+1)
  have hY1:1≤Y:=one_le_pow₀ hB1
  have hYp:Bδ^s₂≤Y:=pow_le_pow_right₀ hB1 (by omega)
  have hP:Bδ^s₁≤Bδ^s₂:=pow_le_pow_right₀ hB1 hs1
  have hPY:Bδ^s₁≤Y:=hP.trans hYp
  have hCY₂:Cc*Bδ^s₂≤Cb*Y:=by
    calc _≤(Cb*Bδ)*Bδ^s₂:=mul_le_mul_of_nonneg_right hCcB (by positivity)
         _=Cb*Y:=by unfold Y;rw [pow_succ'];ring
  have hCY₁:Cc*Bδ^s₁≤Cb*Y:=(mul_le_mul_of_nonneg_left hP hCc.le).trans hCY₂
  have hR4:1≤R^4:=one_le_pow₀ hR
  have hR4':R≤R^4:=by exact le_self_pow₀ hR (by norm_num)
  have hCore: (2*L^2+C₁₇*Real.sqrt L+C₁₇*Bδ^s₁+1)+((M+1:ℕ):ℝ)*(1+Cc*Bδ^s₁)+(1+Cc*Bδ^s₂)
      ≤CJ*R^4*Y:=by
    have h1:2*L^2≤2*R^4*Y:=by
      have hsq:L^2≤R^4:=calc
        _≤(R^2)^2:=pow_le_pow_left₀ hLR hLR2 _
        _=_:=by ring
      exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hY1)
    have h2:C₁₇*Real.sqrt L≤C₁₇*R^4*Y:=by
      calc _≤C₁₇*R^4:=mul_le_mul_of_nonneg_left (hRpR.trans hR4') hC17
           _≤_:=le_mul_of_one_le_right (by positivity) hY1
    have h3:C₁₇*Bδ^s₁≤C₁₇*R^4*Y:=by
      calc _≤C₁₇*Y:=mul_le_mul_of_nonneg_left hPY hC17
           _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hR4) hC17
    have h4:1≤1*R^4*Y:=by
      calc _≤1*R^4:=by simpa only [one_mul] using hR4
           _≤_:=le_mul_of_one_le_right (by positivity) hY1
    have h5:((M+1:ℕ):ℝ)*(1+Cc*Bδ^s₁)≤(CM*(1+Cb))*R^4*Y:=by
      calc _≤(CM*R)*(1+Cb*Y):=mul_le_mul hM' (by linarith only [hCY₁]) (by positivity) (by positivity)
           _≤(CM*R^4)*((1+Cb)*Y):=by
             apply mul_le_mul (by gcongr) (by nlinarith only [hY1]) (by positivity) (by positivity)
           _=_:=by ring
    have h6:1+Cc*Bδ^s₂≤(1+Cb)*R^4*Y:=by
      calc _≤1+Cb*Y:=by linarith only [hCY₂]
           _≤(1+Cb)*Y:=by nlinarith only [hY1]
           _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hR4) (by positivity)
    unfold CJ
    linarith only [h1,h2,h3,h4,h5,h6,show 0≤R^4*Y by positivity]
  have hYexp:Y=Real.exp (2*((s₂+1:ℕ):ℝ)*R):=exp_nat_power _ _
  have hCeil:((⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*(Bδ*Bδ^CE)^CE⌉₊+(M+1)*⌈4*(Bδ*Bδ^CE)^CE/(a*δ^2)⌉₊+
        ⌈4*(Bδ*(Bδ*aL)^CE)^CE/(a*δ^2)⌉₊:ℕ):ℝ)≤(N:ℝ):=by
    refine hCount.trans ?_
    rw [hCδ,ha₁',haL'']
    refine hCore.trans ?_
    calc CJ*R^4*Y≤Real.exp R*Y:=mul_le_mul_of_nonneg_right hPoly2R (by positivity)
         _=Real.exp (R+2*((s₂+1:ℕ):ℝ)*R):=by rw [hYexp,←Real.exp_add]
         _≤Real.exp (t*R):=Real.exp_le_exp.2 (by unfold t;push_cast;nlinarith only [hR])
         _≤N:=hNlo
  exact Nat.cast_le.1 hCeil

end GeneralMultibrot.UnboundedActualLargePriorSchedule
