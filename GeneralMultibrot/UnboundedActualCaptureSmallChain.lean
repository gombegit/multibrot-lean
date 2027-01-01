/- Actual small-denominator radial chain capture and final full
critical-prefix exclusion, using genuine physical round inverse disks.
The exact scalar factors come from the actual relative-return bounds. -/
module
public import GeneralMultibrot.UnboundedActualRoundCaptureSteps
public import GeneralMultibrot.UnboundedActualTransportMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualRoundCaptureSteps GeneralMultibrot.UnboundedActualRoundCapture
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.UnboundedActualTransportMarks
open GeneralMultibrot.CriticalValueBlaschkeMotion
namespace GeneralMultibrot.UnboundedActualCaptureSmallChain
set_option maxHeartbeats 1900000

/-- Ratio between the actual first-period critical disk and the disk
cut by any finite positive prefix; the bound is uniform in its length. -/
theorem actual_small_radius_mark_ratio {d n M:ℕ}(hd:2≤d)(hnM:n≤M)
    {H:Set ℂ}(F:Family d n H)(s:H){α:ℂ}(hα:α∉interior (filledJuliaSet d s))
    {η:ℂ}(hη:‖η‖=1){ε:ℝ}(hε:0<ε)(hε1:ε≤1/2)
    (hMult:cycleMultiplier d (s:ℂ) (F.a s) n=(((1-ε/16:ℝ):ℂ)*η)^(d-1))
    {r r':ℝ}{g:ℂ → ℂ}{v:ℝ}(R:RoundAt d (s:ℂ) α n n r g v)(R':RoundAt d (s:ℂ) α n M r' g v):
    ε^(40:ℝ)*r≤r':=by
  obtain ⟨j,hj,hjM,hjE⟩:=R'.eq
  obtain ⟨i,hi,hin,hD⟩:=actual_transport_marks_distance hd F s hα hj
  have hRad:=actual_critical_radius_le_marked_coordinate hd F s hMult
  rw [norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one] at hRad
  have hCoef:(ε:ℝ)^(40:ℕ)≤(1-‖F.u s‖)^4/16:=by
    have hε0:0≤ε:=hε.le
    have h36:ε^36≤(1/2:ℝ)^36:=pow_le_pow_left₀ hε0 hε1 _
    have hh:ε^40≤ε^4/1048576:=by
      rw [show (40:ℕ)=36+4 by omega,pow_add]
      calc ε^36*ε^4≤(1/2:ℝ)^36*ε^4:=mul_le_mul_of_nonneg_right h36 (by positivity)
           _≤(1/1048576:ℝ)*ε^4:=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
           _=ε^4/1048576:=by ring
    have h4:(ε/16)^4/16≤(1-‖F.u s‖)^4/16:=by gcongr;linarith
    exact hh.trans (by convert h4 using 1 <;> ring)
  have hr:=R.pos
  rw [show (40:ℝ)=((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc ε^40*r≤((1-‖F.u s‖)^4/16)*r:=mul_le_mul_of_nonneg_right hCoef hr.le
       _≤((1-‖F.u s‖)^4/16)*‖criticalOrbit d (s:ℂ) i-α‖:=mul_le_mul_of_nonneg_left (R.le i hi hin) (by positivity)
       _≤‖criticalOrbit d (s:ℂ) j-α‖:=hD
       _=r':=hjE.symm

lemma many_small_turns {v x E:ℝ}(hv:0<v)(hv1:v≤1/2)(hx:0<x)(hx1:x≤1)(hE:1≤E):
    (1-v)^⌈(E-1)*Real.log (1/x)/v⌉₊*x≤x^E:=by
  let m:=⌈(E-1)*Real.log (1/x)/v⌉₊
  have hv0:0≤1-v:=by linarith
  have hExp:(1-v)^m≤Real.exp (-(v*m)):=by
    calc _≤(Real.exp (-v))^m:=pow_le_pow_left₀ hv0 (by linarith [Real.add_one_le_exp (-v)]) _
         _=_:=by rw [←Real.exp_nat_mul];ring_nf
  have hM: (E-1)*Real.log (1/x)≤v*m:=by
    have hh:((E-1)*Real.log (1/x))/v≤m:=Nat.le_ceil _
    nlinarith [(div_le_iff₀ hv).1 hh]
  have hLog:Real.exp (-((E-1)*Real.log (1/x)))*x=x^E:=by
    rw [one_div,Real.log_inv,mul_neg,neg_neg,←Real.log_rpow hx,Real.exp_log (Real.rpow_pos_of_pos hx _),←Real.rpow_add_one hx.ne']
    ring_nf
  exact (mul_le_mul_of_nonneg_right (hExp.trans (Real.exp_le_exp.2 (by linarith))) hx.le).trans_eq hLog

lemma many_mark_turns {v ε Cm:ℝ}(hv:0<v)(hv1:v≤1/2)(hε:0<ε)(hε1:ε≤1)(hCm:0≤Cm):
    (1-v)^⌈Cm*Real.log (1/ε)/v⌉₊≤ε^Cm:=by
  let m:=⌈Cm*Real.log (1/ε)/v⌉₊
  have hExp:(1-v)^m≤Real.exp (-(v*m)):=by
    calc _≤(Real.exp (-v))^m:=pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-v)]) _
         _=_:=by rw [←Real.exp_nat_mul];ring_nf
  have hM:Cm*Real.log (1/ε)≤v*m:=by
    have hh:Cm*Real.log (1/ε)/v≤m:=Nat.le_ceil _
    nlinarith [(div_le_iff₀ hv).1 hh]
  have hLog:Real.exp (-(Cm*Real.log (1/ε)))=ε^Cm:=by
    rw [one_div,Real.log_inv,mul_neg,neg_neg,←Real.log_rpow hε,Real.exp_log (Real.rpow_pos_of_pos hε _)]
  exact (hExp.trans (Real.exp_le_exp.2 (by linarith))).trans_eq hLog

/-- Small denominator schedule, with all motion done by actual
Schottky ratios in the genuine critical-puncture disks. -/
theorem actual_small_capture_chain {d n N count j₀ J₀ Ncrit:ℕ}(hd:0<d)(hnM:n≤Ncrit)
    {c α:ℂ → ℂ}{Y:Bool → ℝ → ℂ → ℂ}{φ:ℕ → ℂ → ℂ}{sEnd:ℕ → ℂ}
    (hTime:∀i,sEnd i∈ball (0:ℂ) (1/2))(hLink:∀i,i<count → φ i (sEnd i)=φ (i+1) 0)(hZero:φ 0 0=0)
    {r r':ℂ → ℝ}{g:ℂ → ℂ → ℂ}{v x E ε Cm:ℝ}
    (hv0:0<v)(hv:v≤1/2)(hx0:0<x)(hx:x≤v/4)(hE1:1≤E)(hε:0<ε)(hε1:ε≤1)(hCm:0≤Cm)
    (hE:∀ q:ℂ → ℂ,DifferentiableOn ℂ q (ball 0 1)  → 
      (∀s∈ball (0:ℂ) 1,q s≠0∧q s≠1) → ∀a:ℝ,0<a → a≤1/3 → ‖q 0‖≤a^E → 
      ∀s∈ball (0:ℂ) (1/2),‖q s‖<a)
    (hc:∀i,DifferentiableOn ℂ (c∘φ i) (ball 0 1))(hα:∀i,DifferentiableOn ℂ (α∘φ i) (ball 0 1))
    (hαP:∀i s,s∈ball (0:ℂ) 1 → (criticalIter d (c (φ i s)))^[n] (α (φ i s))=α (φ i s))
    (hY:∀i σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ) → DifferentiableOn ℂ (Y σ t∘φ i) (ball 0 1))
    (hRays:∀i s,s∈ball (0:ℂ) 1 → RaysAt d (c (φ i s)) n (fun σ t=>Y σ t (φ i s)) ((N+2)*n:ℕ))
    (hYα:∀i s,s∈ball (0:ℂ) 1 → ∀σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ) → Y σ t (φ i s)≠α (φ i s))
    (hYZ:∀i s,s∈ball (0:ℂ) 1 → ∀σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ) → ∀l:ℕ,1≤l → l≤Ncrit → Y σ t (φ i s)≠criticalOrbit d (c (φ i s)) l)
    (hZα:∀i s,s∈ball (0:ℂ) 1 → ∀l:ℕ,1≤l → l≤n → criticalOrbit d (c (φ i s)) l≠α (φ i s))
    (hZα':∀s∈ball (0:ℂ) 1,∀l:ℕ,1≤l → l≤Ncrit → criticalOrbit d (c (φ count s)) l≠α (φ count s))
    (hRound:∀i s,s∈ball (0:ℂ) (1/2) → RoundAt d (c (φ i s)) (α (φ i s)) n n (r (φ i s)) (g (φ i s)) v)
    (hRound':∀s∈ball (0:ℂ) (1/2),RoundAt d (c (φ count s)) (α (φ count s)) n Ncrit (r' (φ count s)) (g (φ count s)) v)
    (hRatio:ε^Cm*r (φ count 0)≤r' (φ count 0))
    (hSeed:Captures (criticalIter d (c 0))^[n] n (α 0) (fun σ t=>Y σ t 0)
      (ball (α 0) (x^E*r 0)) j₀ (g 0))
    (hJ:J₀=j₀+count*⌈(E-1)*Real.log (1/x)/v⌉₊+⌈Cm*Real.log (1/ε)/v⌉₊)(hJN:J₀≤N):
    ∀s∈ball (0:ℂ) (1/2),
      (∀l:ℕ,1≤l → l≤Ncrit → criticalOrbit d (c (φ count s)) l∉ball (α (φ count s)) (x*r' (φ count s)))∧
      Captures (criticalIter d (c (φ count s)))^[n] n (α (φ count s)) (fun σ t=>Y σ t (φ count s))
        (ball (α (φ count s)) (x*r' (φ count s))) J₀ (g (φ count s)):=by
  let ms:=⌈(E-1)*Real.log (1/x)/v⌉₊
  let ml:=⌈Cm*Real.log (1/ε)/v⌉₊
  let X:=x^E
  have hX0:0<X:=Real.rpow_pos_of_pos hx0 _
  have hx1:x≤1:=by linarith
  have hXx:X≤x:=by
    calc X≤x^(1:ℝ):=Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hE1
         _=x:=Real.rpow_one x
  have hJ':J₀=j₀+count*ms+ml:=hJ
  have hms:(1-v)^ms*x≤X:=many_small_turns hv0 hv hx0 hx1 hE1
  have h0:(0:ℂ)∈ball 0 (1/2):=mem_ball_self (by norm_num)
  have hInd:∀i≤count,Captures (criticalIter d (c (φ i 0)))^[n] n (α (φ i 0)) (fun σ t=>Y σ t (φ i 0))
      (ball (α (φ i 0)) (X*r (φ i 0))) (j₀+i*ms) (g (φ i 0)):=by
    intro i;induction i with
    |zero=>intro _;simpa [hZero,X] using hSeed
    |succ i ih=>
      intro hi
      have hj:j₀+i*ms≤N:=by have h:=Nat.mul_le_mul_right ms (show i≤count by omega);omega
      have hj':j₀+i*ms+ms≤N:=by have h:=Nat.mul_le_mul_right ms hi;rw [Nat.succ_mul] at h;omega
      have hPrev:=ih (by omega)
      have hStep:=actual_small_capture_step hd (c:=c∘φ i) (α:=α∘φ i) (Y:=fun σ t=>Y σ t∘φ i)
        (hc i) (hα i) (hαP i) (hY i) (hRays i) (hYα i)
        (fun s hs σ t ht l hl hln=>hYZ i s hs σ t ht l hl (hln.trans hnM)) (hZα i)
        (r:=r∘φ i) (g:=g∘φ i) hE (hRound i) hv0 hv hx0 hx hj hPrev (sEnd i) (hTime i)
      have hNext:=actual_round_shrink hd (hRound i (sEnd i) (hTime i))
        (hRays i (sEnd i) (ball_subset_ball (by norm_num) (hTime i))) hv0 hv hX0 hx hXx hj' hms hStep
      rw [hLink i (by omega)] at hNext
      simpa only [Nat.succ_mul,Nat.add_assoc] using hNext
  have hLast:=hInd count le_rfl
  have hr:0<r (φ count 0):=(hRound count 0 h0).pos
  have hr':0<r' (φ count 0):=(hRound' 0 h0).pos
  have hrr:r' (φ count 0)≤r (φ count 0):=by
    obtain ⟨l,hl,hln,he⟩:=(hRound count 0 h0).eq
    rw [he];exact (hRound' 0 h0).le l hl (hln.trans hnM)
  let X':=X*r' (φ count 0)/r (φ count 0)
  have hX'0:0<X':=by unfold X';positivity
  have hX'X:X'≤X:=by unfold X';rw [div_le_iff₀ hr];gcongr
  have hml:(1-v)^ml*X≤X':=by
    have hh:=(many_mark_turns hv0 hv hε hε1 hCm)
    dsimp [X']
    apply (le_div_iff₀ hr).2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hX0.le) hr.le).trans (by nlinarith [mul_le_mul_of_nonneg_left hRatio hX0.le])
  have hBuf:=actual_round_shrink hd (hRound count 0 h0) (hRays count 0 (mem_ball_self one_pos)) hv0 hv hX'0 (hXx.trans hx) hX'X (show j₀+count*ms+ml≤N by omega) hml hLast
  have hXeq:X'*r (φ count 0)=X*r' (φ count 0):=by unfold X';field_simp
  rw [hXeq,←hJ'] at hBuf
  intro s hs
  have hFinal:=actual_small_capture_step hd (c:=c∘φ count) (α:=α∘φ count) (Y:=fun σ t=>Y σ t∘φ count)
    (hc count) (hα count) (hαP count) (hY count) (hRays count) (hYα count) (hYZ count) hZα'
    (r:=r'∘φ count) (g:=g∘φ count) hE hRound' hv0 hv hx0 hx hJN hBuf s hs
  refine ⟨fun l hl hln hm=>?_,hFinal⟩
  have hL:‖criticalOrbit d (c (φ count s)) l-α (φ count s)‖<x*r' (φ count s):=mem_ball_iff_norm.1 hm
  have hR:0<r' (φ count s):=(hRound' s hs).pos
  have hCmp: r' (φ count s)≤‖criticalOrbit d (c (φ count s)) l-α (φ count s)‖:=(hRound' s hs).le l hl hln
  exact (not_lt_of_ge hCmp) (hL.trans_le (mul_le_of_le_one_left hR.le hx1))

end GeneralMultibrot.UnboundedActualCaptureSmallChain
