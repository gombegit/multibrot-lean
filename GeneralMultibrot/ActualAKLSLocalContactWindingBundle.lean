module
public import GeneralMultibrot.ActualAKLSExteriorArcOrder
public import GeneralMultibrot.CanonicalWinding
public import Mathlib.Algebra.Ring.Periodic
public import GeneralMultibrot.ActualArcOrderCore
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.WholeCopy

@[expose] public section
noncomputable section


open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ArcOrder GeneralMultibrot.ActualAKLSExteriorArcOrder
open GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualInvariantAccessWinding
set_option maxHeartbeats 4500000

private def squeezeSlope (z:ℂ):ℂ:=(z.re:ℂ)+((z.im/max 1 |z.re|:ℝ):ℂ)*I

private theorem squeezeSlope_continuous:Continuous squeezeSlope:=by
  unfold squeezeSlope
  have h:Continuous (fun z:ℂ=>z.im/max 1 |z.re|):=
    continuous_im.div (continuous_const.max continuous_re.abs) (fun z=>(lt_of_lt_of_le one_pos (le_max_left 1 |z.re|)).ne')
  exact continuous_ofReal.comp continuous_re |>.add ((continuous_ofReal.comp h).mul continuous_const)

private theorem squeezeSlope_injective:Injective squeezeSlope:=by
  intro z w he
  have hR:z.re=w.re:=by simpa [squeezeSlope] using congrArg Complex.re he
  have hI:z.im/max 1 |z.re|=w.im/max 1 |w.re|:=by simpa [squeezeSlope] using congrArg Complex.im he
  rw [hR] at hI
  exact Complex.ext hR ((div_left_inj₀ (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))).1 hI)

private theorem slope_top {g:ℝ→ℂ}{a C:ℝ}
    (hR:Tendsto (fun t=>(g t).re) atTop atTop)
    (hB:∀t,|(g t).im-a*(g t).re|≤C):
    Tendsto (fun t=>(squeezeSlope (g t)).im) atTop (𝓝 a):=by
  have hC:0≤C:=(abs_nonneg _).trans (hB 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hR.eventually_gt_atTop (max 1 (C/ε))] with t ht
  have hPos:0<(g t).re:=zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
  have hMax:max 1 |(g t).re|=(g t).re:=by
    rw [abs_of_pos hPos,max_eq_right ((le_max_left _ _).trans ht.le)]
  change dist ((squeezeSlope (g t)).im) a<ε
  have hIm:(squeezeSlope (g t)).im=(g t).im/max 1 |(g t).re|:=by simp [squeezeSlope]
  rw [hIm,hMax,Real.dist_eq]
  have he:(g t).im/(g t).re-a=((g t).im-a*(g t).re)/(g t).re:=by field_simp [hPos.ne']
  rw [he,abs_div,abs_of_pos hPos,div_lt_iff₀ hPos]
  exact (hB t).trans_lt (by nlinarith [(div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt ht)])

private theorem slope_bot {g:ℝ→ℂ}{a C:ℝ}
    (hR:Tendsto (fun t=>(g t).re) atBot atBot)
    (hB:∀t,|(g t).im-a*(g t).re|≤C):
    Tendsto (fun t=>(squeezeSlope (g t)).im) atBot (𝓝 (-a)):=by
  have hC:0≤C:=(abs_nonneg _).trans (hB 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hR':Tendsto (fun t=>(g t).re) atBot atBot:=hR
  filter_upwards [hR'.eventually_lt_atBot (-(max 1 (C/ε)))] with t ht
  have hPos:0< -(g t).re:=by linarith [le_max_left (1:ℝ) (C/ε)]
  have hMax:max 1 |(g t).re|= -(g t).re:=by
    rw [abs_of_neg (by linarith: (g t).re<0),max_eq_right (by linarith [le_max_left (1:ℝ) (C/ε)])]
  change dist ((squeezeSlope (g t)).im) (-a)<ε
  have hIm:(squeezeSlope (g t)).im=(g t).im/max 1 |(g t).re|:=by simp [squeezeSlope]
  rw [hIm,hMax,Real.dist_eq]
  have he:(g t).im/(-(g t).re)-(-a)=((g t).im-a*(g t).re)/(-(g t).re):=by
    field_simp [show (g t).re≠0 by linarith]
    ring
  rw [he,abs_div,abs_of_pos hPos,div_lt_iff₀ hPos]
  have hCε:C/ε< -(g t).re:=by linarith [le_max_right (1:ℝ) (C/ε)]
  exact (hB t).trans_lt (by nlinarith [(div_lt_iff₀ hε).1 hCε])

/-- Continuous log-plane lines with different linear slopes and
bounded residuals must intersect. Apply verified arc ordering after
an injective coordinate squeeze that sends limiting slopes at the
two ends to opposite finite values. -/
theorem actual_distinct_log_slopes_intersect {g h:ℝ→ℂ}(hg:Continuous g)(hh:Continuous h)
    (hgB:Tendsto (fun t=>(g t).re) atBot atBot)(hhB:Tendsto (fun t=>(h t).re) atBot atBot)
    (hgT:Tendsto (fun t=>(g t).re) atTop atTop)(hhT:Tendsto (fun t=>(h t).re) atTop atTop)
    {a b C D:ℝ}(ha:∀t,|(g t).im-a*(g t).re|≤C)(hb:∀t,|(h t).im-b*(h t).re|≤D)
    (hne:a≠b):∃s t:ℝ,g s=h t:=by
  by_contra! he
  let G:=squeezeSlope∘g
  let H:=squeezeSlope∘h
  have hGRe(t:ℝ):(G t).re=(g t).re:=by simp [G,squeezeSlope]
  have hHRe(t:ℝ):(H t).re=(h t).re:=by simp [H,squeezeSlope]
  have hGB:Arc G:=⟨squeezeSlope_continuous.comp hg,by simpa only [hGRe] using hgB⟩
  have hHB:Arc H:=⟨squeezeSlope_continuous.comp hh,by simpa only [hHRe] using hhB⟩
  have hGT:Tendsto (fun t=>(G t).re) atTop atTop:=by simpa only [hGRe] using hgT
  have hHT:Tendsto (fun t=>(H t).re) atTop atTop:=by simpa only [hHRe] using hhT
  have hDis:Dis G H:=fun s t e=>he s t (squeezeSlope_injective e)
  rcases lt_or_gt_of_ne hne with hab|hba
  · have h:=actual_proper_arc_ends_order hGB hHB hDis hGT hHT
      (slope_bot hgB ha) (slope_bot hhB hb) (slope_top hgT ha) (slope_top hhT hb) hab
    linarith
  · have h:=actual_proper_arc_ends_order hHB hGB hDis.symm hHT hGT
      (slope_bot hhB hb) (slope_bot hgB ha) (slope_top hhT hb) (slope_top hgT ha) hba
    linarith

/-- A genuine additive return of a logarithmic access automatically
implies the required bounded affine error and real-end limits. -/
theorem actual_additive_log_line_bounds {L:ℝ→ℂ}{v:ℂ}(hL:Continuous L)
    (hStep:∀t,L (t+1)=L t+v)(hv:0<v.re):
    (∀j:ℤ,∀t:ℝ,L (t+(j:ℝ))=L t+(j:ℂ)*v)∧
      Tendsto (fun t=>(L t).re) atBot atBot ∧
      Tendsto (fun t=>(L t).re) atTop atTop ∧
      ∃C:ℝ,∀t,|(L t).im-(v.im/v.re)*(L t).re|≤C:=by
  let E:ℝ→ℂ:=fun t=>L t-(t:ℂ)*v
  have hE:Continuous E:=by fun_prop
  have hPer:Function.Periodic E 1:=by
    intro t
    dsimp [E]
    rw [hStep,ofReal_add,ofReal_one]
    ring
  have hShift(j:ℤ)(t:ℝ):E (t+(j:ℝ))=E t:=by
    simpa using hPer.int_mul j t
  have hLshift(j:ℤ)(t:ℝ):L (t+(j:ℝ))=L t+(j:ℂ)*v:=by
    have h:=hShift j t
    dsimp [E] at h
    push_cast at h
    linear_combination h
  obtain ⟨M,hM⟩:=((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image (hE.norm)).bddAbove
  have hErr(t:ℝ):‖E t‖≤M:=by
    let j:ℤ:=⌊t⌋
    have h0:0≤t-(j:ℝ):=sub_nonneg.2 (Int.floor_le t)
    have h1:t-(j:ℝ)≤1:=(Int.fract_lt_one t).le
    have he:E (t-(j:ℝ))=E t:=by simpa [sub_eq_add_neg] using hShift (-j) t
    rw [←he]
    exact hM (mem_image_of_mem _ ⟨h0,h1⟩)
  have hRe(t:ℝ):|(L t).re-t*v.re|≤M:=by
    have h:= (abs_re_le_norm (E t)).trans (hErr t)
    simpa [E,mul_re] using h
  have hIm(t:ℝ):|(L t).im-t*v.im|≤M:=by
    have h:= (abs_im_le_norm (E t)).trans (hErr t)
    simpa [E,mul_im] using h
  refine ⟨hLshift,?_,?_,(1+|v.im/v.re|)*M,?_⟩
  · refine tendsto_atBot.2 ?_
    intro X
    filter_upwards [eventually_le_atBot ((X-M)/v.re)] with t ht
    have he:= (le_div_iff₀ hv).1 ht
    have hm: (L t).re-t*v.re≤M:=(abs_le.1 (hRe t)).2
    linarith
  · refine tendsto_atTop.2 ?_
    intro X
    filter_upwards [eventually_ge_atTop ((X+M)/v.re)] with t ht
    have he:= (div_le_iff₀ hv).1 ht
    have hm: -M≤(L t).re-t*v.re:=(abs_le.1 (hRe t)).1
    linarith
  · intro t
    have he:(L t).im-(v.im/v.re)*(L t).re=
      ((L t).im-t*v.im)-(v.im/v.re)*((L t).re-t*v.re):=by
      field_simp [hv.ne'];ring
    rw [he]
    calc
      _ ≤ |(L t).im-t*v.im|+|(v.im/v.re)*((L t).re-t*v.re)|:=abs_sub _ _
      _ ≤ M+ |v.im/v.re| * M:=by rw [abs_mul];exact add_le_add (hIm t) (mul_le_mul_of_nonneg_left (hRe t) (abs_nonneg _))
      _ = _:=by ring

/-- Invariant logarithmic accesses to a common connected set cannot
have different one-return deck increments. The relative winding is
computed by an explicit logarithmic lift of the small closed loop. -/
theorem actual_invariant_access_log_deck {g h:ℝ→ℂ}{v w:ℂ}
    (hg:Continuous g)(hh:Continuous h)(hgStep:∀t,g (t+1)=g t+v)
    (hhStep:∀t,h (t+1)=h t+w)(hv:0<v.re)(hw:v.re=w.re)
    (hLam:exp v=exp w)
    {K:Set ℂ}(hK:IsPreconnected K)(h0:(0:ℂ)∈K)
    {p:ℂ}(hp:p∈K)(hp0:p≠0)
    {T:ℝ}(hAvoidG:∀t≤T,exp (g t)∉K)(hAvoidH:∀t≤T,exp (h t)∉K):
    v=w:=by
  by_contra he
  have hwpos:0<w.re:=hw ▸ hv
  obtain ⟨hGS,hGB,hGT,C,hGC⟩:=actual_additive_log_line_bounds hg hgStep hv
  obtain ⟨hHS,hHB,hHT,D,hHC⟩:=actual_additive_log_line_bounds hh hhStep hwpos
  have hne:v.im/v.re≠w.im/w.re:=by
    intro h
    rw [←hw] at h
    exact he (Complex.ext hw ((div_left_inj₀ hv.ne').1 h))
  obtain ⟨a,b,hab⟩:=actual_distinct_log_slopes_intersect hg hh hGB hHB hGT hHT hGC hHC hne
  have hpN:0<‖p‖:=norm_pos_iff.2 hp0
  have hSmallG:∀ᶠ t:ℝ in atBot,t≤T∧‖exp (g t)‖<‖p‖:=by
    filter_upwards [eventually_le_atBot T,hGB.eventually_lt_atBot (Real.log ‖p‖)] with t ht h
    exact ⟨ht,by rw [norm_exp,←Real.exp_log hpN];exact Real.exp_lt_exp.2 h⟩
  have hSmallH:∀ᶠ t:ℝ in atBot,t≤T∧‖exp (h t)‖<‖p‖:=by
    filter_upwards [eventually_le_atBot T,hHB.eventually_lt_atBot (Real.log ‖p‖)] with t ht h
    exact ⟨ht,by rw [norm_exp,←Real.exp_log hpN];exact Real.exp_lt_exp.2 h⟩
  obtain ⟨A,hA⟩:=eventually_atBot.1 hSmallG
  obtain ⟨B,hB⟩:=eventually_atBot.1 hSmallH
  obtain ⟨N,hN⟩:=exists_nat_gt (max (a+1-A) (b+1-B))
  let x:=a-(N:ℝ)
  let y:=b-(N:ℝ)
  have hx:x+1≤A:=by dsimp [x];linarith [(le_max_left (a+1-A) (b+1-B)).trans_lt hN]
  have hy:y+1≤B:=by dsimp [y];linarith [(le_max_right (a+1-A) (b+1-B)).trans_lt hN]
  have hGE:g x=g a-(N:ℂ)*v:=by
    dsimp [x];simpa [sub_eq_add_neg,neg_mul] using hGS (-(N:ℤ)) a
  have hHE:h y=h b-(N:ℂ)*w:=by
    dsimp [y];simpa [sub_eq_add_neg,neg_mul] using hHS (-(N:ℤ)) b
  have hExp0:exp (g x)=exp (h y):=by
    rw [hGE,hHE,exp_sub,exp_sub,hab,exp_nat_mul,exp_nat_mul,hLam]
  have hExp1:exp (g (x+1))=exp (h (y+1)):=by rw [hgStep,hhStep,exp_add,exp_add,hExp0,hLam]
  let C:=g (x+1)-h (y+1)
  have hC:exp C=1:=by dsimp [C];rw [exp_sub,hExp1,div_self (exp_ne_zero _)]
  let L:ℝ→ℂ:=fun t=>if t≤1/2 then g (x+2*t) else h (y+2-2*t)+C
  have hLc:Continuous L:=by
    have hBranch:∀t∈frontier (Iic (1/2:ℝ)),g (x+2*t)=h (y+2-2*t)+C:=by
      intro t ht
      change t∈frontier (Iic (1/2:ℝ)) at ht
      rw [frontier_Iic] at ht
      have he:t=1/2:=ht
      subst t
      dsimp [C]
      ring_nf
    have he:L=(Iic (1/2:ℝ)).piecewise (fun t=>g (x+2*t)) (fun t=>h (y+2-2*t)+C):=rfl
    rw [he]
    exact Continuous.piecewise hBranch (hg.comp (by fun_prop)) (hh.comp (by fun_prop) |>.add continuous_const)
  let jLoop : ℝ → ℂ := fun t => exp (L t)
  have hJ:ContinuousOn jLoop (Icc 0 1):=(continuous_exp.comp hLc).continuousOn
  have hL0:L 0=g x:=by simp [L]
  have hL1:L 1=h y+C:=by
    unfold L;rw [if_neg (by norm_num:¬(1:ℝ)≤1/2)]
    rw [show y+2-2*(1:ℝ)=y by ring]
  have hJ01:jLoop 0=jLoop 1:=by
    change exp (L 0)=exp (L 1)
    rw [hL0,hL1,exp_add,hC,mul_one,hExp0]
  have hOff(t:ℝ)(ht:t∈Icc (0:ℝ) 1):jLoop t∉K∧‖jLoop t‖<‖p‖:=by
    change exp (L t)∉K∧‖exp (L t)‖<‖p‖
    by_cases he:t≤1/2
    · rw [show L t=g (x+2*t) from if_pos he]
      have h:=hA (x+2*t) (by linarith)
      exact ⟨hAvoidG _ h.1,h.2⟩
    · rw [show L t=h (y+2-2*t)+C from if_neg he,exp_add,hC,mul_one]
      have h:=hB (y+2-2*t) (by linarith [ht.2,lt_of_not_ge he])
      exact ⟨hAvoidH _ h.1,h.2⟩
  have hW:=wind_eq (J:=jLoop) (q:=0) hLc.continuousOn (fun t _=>by simp [jLoop])
  have hW0:wind jLoop 0=0:=(wind_const hJ hJ01 hK (fun z hz t ht he=>(hOff t ht).1 (he.symm ▸ hz)) h0 hp).trans
    (wind_far hJ hJ01 (fun t ht=>(hOff t ht).2))
  rw [hW0,mul_zero,hL0,hL1] at hW
  have hDifference:h y+C-g x=v-w:=by dsimp [C];rw [hgStep,hhStep];ring
  exact he (sub_eq_zero.1 (hDifference.symm.trans hW))

end GeneralMultibrot.ActualInvariantAccessWinding




open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ArcOrder
namespace GeneralMultibrot.ActualLocalAccessLogExtension
set_option maxHeartbeats 3500000

/-- A continuous local nonzero invariant access supplies an exact
additive logarithmic line on all of ℝ; no floor discontinuity. -/
theorem actual_local_invariant_log_line {η:ℝ→ℂ}{T:ℝ}{lam:ℂ}
    (hη:ContinuousOn η (Iic (T+1)))
    (hη0:∀t≤T+1,η t≠0)(hlam:lam≠0)
    (hMap:∀t≤T,η (t+1)=lam*η t):
    ∃L:ℝ→ℂ,∃v:ℂ,Continuous L∧exp v=lam∧
      (∀t,L (t+1)=L t+v)∧∀t≤T,exp (L t)=η t:=by
  let η':ℝ→ℂ:=fun t=>η (min t (T+1))
  have hη'c:Continuous η':=
    hη.comp_continuous (continuous_id.min continuous_const) (fun t=>min_le_right t (T+1))
  have hη'0(t:ℝ):η' t≠0:=hη0 _ (min_le_right _ _)
  obtain ⟨g,hg,hExp⟩:=exists_log1 hη'c hη'0
  have hLocal(t:ℝ)(ht:t≤T+1):exp (g t)=η t:=by
    rw [hExp]
    change η (min t (T+1))=η t
    rw [min_eq_left ht]
  let v:=g (T+1)-g T
  have hv:exp v=lam:=by
    dsimp [v]
    rw [exp_sub,hLocal _ le_rfl,hLocal _ (by linarith),hMap T le_rfl,
      mul_div_cancel_right₀ _ (hη0 T (by linarith))]
  have hgStep(t:ℝ)(ht:t≤T):g (t+1)=g t+v:=by
    let A:ℝ→ℂ:=fun s=>g (s+1)
    let B:ℝ→ℂ:=fun s=>g s+v
    have hA:ContinuousOn A (Iic T):=(hg.comp (by fun_prop)).continuousOn
    have hB:ContinuousOn B (Iic T):=(hg.add continuous_const).continuousOn
    have hSame(s:ℝ)(hs:s∈Iic T):exp (A s)=exp (B s):=by
      change s≤T at hs
      dsimp [A,B]
      rw [exp_add,hv,hLocal _ (by linarith: s+1≤T+1),hLocal _ (hs.trans (le_add_of_nonneg_right zero_le_one)),hMap _ hs,mul_comm]
    have he:=log_unique isPreconnected_Iic hA hB hSame (show T∈Iic T from le_rfl) ht
    dsimp [A,B,v] at he ⊢
    linear_combination he
  have hgN(n:ℕ)(t:ℝ)(ht:t+(n:ℝ)≤T):g (t+(n:ℝ))=g t+(n:ℂ)*v:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have htn:t+(n:ℝ)≤T:=by push_cast at ht;linarith
      push_cast
      rw [←add_assoc,hgStep _ htn,ih htn]
      ring
  have hN(t:ℝ):∃n:ℕ,t-(n:ℝ)≤T:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (t-T)
    exact ⟨n,by linarith⟩
  choose N hN using hN
  let L:ℝ→ℂ:=fun t=>g (t-(N t:ℝ))+(N t:ℂ)*v
  have hNind(t:ℝ)(m n:ℕ)(hm:t-(m:ℝ)≤T)(hn:t-(n:ℝ)≤T):
      g (t-(m:ℝ))+(m:ℂ)*v=g (t-(n:ℝ))+(n:ℂ)*v:=by
    wlog hmn:m≤n generalizing m n
    · exact (this n m hn hm (le_of_not_ge hmn)).symm
    have he:t-(n:ℝ)+((n-m:ℕ):ℝ)=t-(m:ℝ):=by rw [Nat.cast_sub hmn];ring
    have h:=hgN (n-m) (t-(n:ℝ)) (he.symm ▸ hm)
    rw [he,Nat.cast_sub hmn] at h
    rw [h];ring
  have hFormula(t:ℝ)(n:ℕ)(hn:t-(n:ℝ)≤T):L t=g (t-(n:ℝ))+(n:ℂ)*v:=
    hNind t (N t) n (hN t) hn
  have hL:Continuous L:=by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n,hn⟩:=exists_nat_gt (t-T)
    have htn:t-(n:ℝ)<T:=by linarith
    have hE:L=ᶠ[𝓝 t](fun s=>g (s-(n:ℝ))+(n:ℂ)*v):=by
      filter_upwards [(isOpen_lt (continuous_id.sub continuous_const) continuous_const).mem_nhds htn] with s hs
      exact hFormula s n hs.le
    exact ((hg.comp (continuous_id.sub continuous_const)).add continuous_const).continuousAt.congr hE.symm
  refine ⟨L,v,hL,hv,?_,?_⟩
  · intro t
    obtain ⟨n,hn⟩:=exists_nat_gt (t+1-T)
    have ht:t-(n:ℝ)≤T:=by linarith
    have ht':t+1-(n:ℝ)≤T:=by linarith
    rw [hFormula t n ht,hFormula _ n ht',show t+1-(n:ℝ)=t-(n:ℝ)+1 by ring,hgStep _ ht]
    ring
  · intro t ht
    rw [hFormula t 0 (by simpa using ht)]
    simp only [Nat.cast_zero,sub_zero,zero_mul,add_zero]
    exact hLocal t (by linarith)

end GeneralMultibrot.ActualLocalAccessLogExtension




open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAnalyticDiskQCExtension
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualAKLSFinitePhaseComparisons
namespace GeneralMultibrot.ActualAKLSOpenPhaseComparison
set_option maxHeartbeats 4000000

theorem actual_finite_little_phase_comparison_open {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(Ta:TrackedReturn d hd a n)(Tb:TrackedReturn d hd b n)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hImg:H '' littleFill Ta.L=littleFill Tb.L)
    {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill Ta.L⊆U)
    (hConj:∀z∈U,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))
    {i:ℕ}(hin:i < n):
    ∃J:ℂ→ℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic J bJ∧
      J '' ((criticalIter d a)^[i] '' littleFill Ta.L)=
        (criticalIter d b)^[i] '' littleFill Tb.L∧
      (∀z∈littleFill Ta.L,J ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H z))∧
      ∃W:Set ℂ,IsOpen W∧((criticalIter d a)^[i] '' littleFill Ta.L)⊆W∧
        ∀z∈W,(criticalIter d b)^[n] (J z)=J ((criticalIter d a)^[n] z):=by
  by_cases hi:i=0
  · subst i
    refine ⟨H,bH,hH,?_,?_,U,hU,?_,hConj⟩
    · simpa using hImg
    · simp
    · simpa using hKU
  have hip:0 < i:=Nat.pos_of_ne_zero hi
  obtain ⟨A,bA,hA,hAImg,Wa,hWao,hKa,hAeq⟩:=actual_global_little_phase_tail hd hn Ta hip hin.le
  obtain ⟨B,bB,hB,hBImg,Wb,hWbo,hKb,hBeq⟩:=actual_global_little_phase_tail hd hn Tb hip hin.le
  let EB:=hB.1.1.homeomorph B
  obtain ⟨bI,hI,_⟩:=actual_qc_inversion_K hB
  obtain ⟨bHA,hHA⟩:=qc_comp hH hA
  obtain ⟨bJ,hJ⟩:=qc_comp hI hHA
  let J:ℂ→ℂ:=EB.symm∘H∘A
  have hJeq(z:ℂ):B (J z)=H (A z):=EB.apply_symm_apply _
  have hTransfer(z:ℂ)(hz:z∈littleFill Ta.L):
      J ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H z):=by
    apply hB.1.1.injective
    have hzA:((criticalIter d a)^[i] z)∈Wa:=hKa (mem_image_of_mem _ hz)
    have hHz:H z∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hz
    have hzB:((criticalIter d b)^[i] (H z))∈Wb:=hKb (mem_image_of_mem _ hHz)
    rw [hJeq,hAeq hzA,hBeq hzB,←iterate_add_apply,Nat.sub_add_cancel hin.le,
      ←iterate_add_apply,Nat.sub_add_cancel hin.le]
    exact (hConj z (hKU hz)).symm
  have hImgJ:J '' ((criticalIter d a)^[i] '' littleFill Ta.L)=((criticalIter d b)^[i] '' littleFill Tb.L):=by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [hTransfer z hz]
      exact mem_image_of_mem _ (hImg ▸ mem_image_of_mem H hz)
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hu,rfl⟩:z∈H '' littleFill Ta.L:=hImg.symm ▸ hz
      exact ⟨_,mem_image_of_mem _ hu,hTransfer u hu⟩

  let f:=criticalIter d a
  let g:=criticalIter d b
  let Ka:=f^[i] '' littleFill Ta.L
  let Kb:=g^[i] '' littleFill Tb.L
  have hKaInv:MapsTo (f^[n]) Ka Ka:=by
    rintro _ ⟨u,hu,rfl⟩
    rw [←iterate_add_apply,add_comm n i,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant Ta.L hu)
  have hKbInv:MapsTo (g^[n]) Kb Kb:=by
    rintro _ ⟨u,hu,rfl⟩
    rw [←iterate_add_apply,add_comm n i,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant Tb.L hu)
  let W:=Wa∩(f^[n])⁻¹' Wa∩(A⁻¹' U)∩J⁻¹' (Wb∩(g^[n])⁻¹' Wb)
  have hW:IsOpen W:=((hWao.inter (hWao.preimage (return_continuous d a n))).inter
    (hU.preimage hA.1.1.continuous)).inter
      ((hWbo.inter (hWbo.preimage (return_continuous d b n))).preimage hJ.1.1.continuous)
  have hKW:Ka⊆W:=by
    intro z hz
    have hJz:J z∈Kb:=by change J z∈(criticalIter d b)^[i] '' littleFill Tb.L;exact hImgJ ▸ mem_image_of_mem J hz
    exact ⟨⟨⟨hKa hz,hKa (hKaInv hz)⟩,hKU (hAImg ▸ mem_image_of_mem A hz)⟩,
      hKb hJz,hKb (hKbInv hJz)⟩
  refine ⟨J,bJ,hJ,hImgJ,hTransfer,W,hW,hKW,?_⟩
  intro z hz
  apply hB.1.1.injective
  have hAz:A z=f^[n-i] z:=hAeq hz.1.1.1
  have hAF:A (f^[n] z)=f^[n] (A z):=by
    rw [hAeq hz.1.1.2,hAz,←iterate_add_apply,add_comm (n-i) n,iterate_add_apply]
  have hBZ:B (J z)=g^[n-i] (J z):=hBeq hz.2.1
  have hBF:B (g^[n] (J z))=g^[n] (B (J z)):=by
    rw [hBeq hz.2.2,hBZ,←iterate_add_apply,add_comm (n-i) n,iterate_add_apply]
  rw [hBF,hJeq,hJeq,hAF]
  exact hConj (A z) hz.1.2

end GeneralMultibrot.ActualAKLSOpenPhaseComparison




open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualLocalAccessLogExtension GeneralMultibrot.ActualInvariantAccessWinding
open GeneralMultibrot.UnboundedPLYLin
namespace GeneralMultibrot.ActualKoenigsCommonAccessDeck
set_option maxHeartbeats 4000000

theorem actual_koenigs_common_access_deck {F:ℂ→ℂ}{x lam:ℂ}
    (hF:AnalyticAt ℂ F x)(hFx:F x=x)(hDer:HasDerivAt F lam x)(hRep:1<‖lam‖)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hx:x∈K)(hKn:∃y∈K,y≠x)
    {A B:ℝ→ℂ}(hA:Continuous A)(hB:Continuous B)
    (hAL:Tendsto A atBot (𝓝 x))(hBL:Tendsto B atBot (𝓝 x))
    {T₀:ℝ}(hAoff:∀t≤T₀,A t∉K)(hBoff:∀t≤T₀,B t∉K)
    (hAS:∀t≤T₀,F (A t)=A (t+1))(hBS:∀t≤T₀,F (B t)=B (t+1)):
    ∃ψ:ℂ→ℂ,∃T:ℝ,∃L M:ℝ→ℂ,∃v:ℂ,
      AnalyticAt ℂ ψ x∧ψ x=0∧HasDerivAt ψ 1 x∧
      Continuous L∧Continuous M∧exp v=lam∧
      (∀t,L (t+1)=L t+v)∧(∀t,M (t+1)=M t+v)∧
      (∀t≤T,exp (L t)=ψ (A t))∧∀t≤T,exp (M t)=ψ (B t):=by
  obtain ⟨ψ,hψ,hψ0,hψD,hψLin⟩:=koenigs hF hFx hDer hRep
  obtain ⟨χ,_,_,_,hLeft,_⟩:=exists_local_inverse hψ hψ0 hψD one_ne_zero
  have hEv:∀ᶠ z in 𝓝 x,χ (ψ z)=z∧ContinuousAt ψ z∧ψ (F z)=lam*ψ z:=by
    filter_upwards [hLeft,hψ.eventually_analyticAt,hψLin] with z hz hc hlin
    exact ⟨hz,hc.continuousAt,hlin⟩
  obtain ⟨R,hR,hRB⟩:=Metric.mem_nhds_iff.1 hEv
  have hψInj:InjOn ψ (ball x R):=fun z hz w hw he=>by rw [←(hRB hz).1,←(hRB hw).1,he]
  have hψCont:ContinuousOn ψ (ball x R):=fun z hz=>(hRB hz).2.1.continuousWithinAt
  obtain ⟨y,hy,hyx⟩:=hKn
  let r:=min (R/2) (dist y x/2)
  have hr:0<r:=lt_min (by positivity) (half_pos (dist_pos.2 hyx))
  have hrR:r<R:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hry:r≤dist y x:=(min_le_right _ _).trans (by linarith [dist_nonneg (x:=y) (y:=x)])
  obtain ⟨K',hK'K,hK'c,hK'pc,hxK',hK'r,z,hz,he⟩:=GeneralMultibrot.WholeCopy.bump
    hK hKc (u:=fun c:ℂ=>dist c x) (by fun_prop) hx hy (by simpa using hr.le) hry
  have hK'R:K'⊆ball x R:=fun z hz=>mem_ball.2 ((hK'r z hz).trans_lt hrR)
  let K'' := ψ '' K'
  have hK''pc:IsPreconnected K'':=hK'pc.image _ (hψCont.mono hK'R)
  have hx'' : (0:ℂ)∈K'':=⟨x,hxK',hψ0⟩
  have hz'' : ψ z∈K'':=mem_image_of_mem ψ hz
  have hz0:ψ z≠0:=by
    intro h
    have e:z=x:=hψInj (hK'R hz) (mem_ball_self hR) (h.trans hψ0.symm)
    rw [e,dist_self] at he
    exact hr.ne' he.symm
  have hAEv:∀ᶠ t:ℝ in atBot,A t∈ball x R:=hAL.eventually (ball_mem_nhds _ hR)
  have hBEv:∀ᶠ t:ℝ in atBot,B t∈ball x R:=hBL.eventually (ball_mem_nhds _ hR)
  obtain ⟨T₁,hT₁⟩:=eventually_atBot.1 (hAEv.and hBEv)
  let T:=min T₀ T₁-2
  have hTT₀:T+1≤T₀:=by dsimp [T];linarith [min_le_left T₀ T₁]
  have hTT₁:T+1≤T₁:=by dsimp [T];linarith [min_le_right T₀ T₁]
  let ηA:=ψ∘A
  let ηB:=ψ∘B
  have hηA:ContinuousOn ηA (Iic (T+1)):=hψCont.comp hA.continuousOn
    (fun t ht=>(hT₁ _ (ht.trans hTT₁)).1)
  have hηB:ContinuousOn ηB (Iic (T+1)):=hψCont.comp hB.continuousOn
    (fun t ht=>(hT₁ _ (ht.trans hTT₁)).2)
  have hAavoid(t:ℝ)(ht:t≤T+1):ηA t∉K'':=by
    rintro ⟨w,hw,e⟩
    change ψ w=ψ (A t) at e
    exact hAoff t (ht.trans hTT₀) (hψInj (hK'R hw) (hT₁ _ (ht.trans hTT₁)).1 e ▸ hK'K hw)
  have hBavoid(t:ℝ)(ht:t≤T+1):ηB t∉K'':=by
    rintro ⟨w,hw,e⟩
    change ψ w=ψ (B t) at e
    exact hBoff t (ht.trans hTT₀) (hψInj (hK'R hw) (hT₁ _ (ht.trans hTT₁)).2 e ▸ hK'K hw)
  have hAstep(t:ℝ)(ht:t≤T):ηA (t+1)=lam*ηA t:=by
    change ψ (A (t+1))=lam*ψ (A t)
    have ht':t≤T+1:=ht.trans (le_add_of_nonneg_right zero_le_one)
    rw [←hAS t (ht'.trans hTT₀),(hRB (hT₁ t (ht'.trans hTT₁)).1).2.2]
  have hBstep(t:ℝ)(ht:t≤T):ηB (t+1)=lam*ηB t:=by
    change ψ (B (t+1))=lam*ψ (B t)
    have ht':t≤T+1:=ht.trans (le_add_of_nonneg_right zero_le_one)
    rw [←hBS t (ht'.trans hTT₀),(hRB (hT₁ t (ht'.trans hTT₁)).2).2.2]
  have hl0:lam≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  obtain ⟨L,v,hL,hvl,hLS,hLE⟩:=actual_local_invariant_log_line hηA
    (fun t ht e=>hAavoid t ht (e.symm ▸ hx'')) hl0 hAstep
  obtain ⟨M,w,hM,hwl,hMS,hME⟩:=actual_local_invariant_log_line hηB
    (fun t ht e=>hBavoid t ht (e.symm ▸ hx'')) hl0 hBstep
  have hv:Real.exp v.re=‖lam‖:=by rw [←hvl,norm_exp]
  have hw:Real.exp w.re=‖lam‖:=by rw [←hwl,norm_exp]
  have hvpos:0<v.re:=(Real.one_lt_exp_iff).1 (hv.symm ▸ hRep)
  have hvw:v.re=w.re:=Real.exp_injective (hv.trans hw.symm)
  have hvw':v=w:=actual_invariant_access_log_deck hL hM hLS hMS hvpos hvw (hvl.trans hwl.symm)
    hK''pc hx'' hz'' hz0 (fun t ht=>hLE t ht ▸ hAavoid t (ht.trans (le_add_of_nonneg_right zero_le_one)))
      (fun t ht=>hME t ht ▸ hBavoid t (ht.trans (le_add_of_nonneg_right zero_le_one)))
  exact ⟨ψ,T,L,M,v,hψ,hψ0,hψD,hL,hM,hvl,hLS,fun t=>hvw'.symm ▸ hMS t,hLE,hME⟩

end GeneralMultibrot.ActualKoenigsCommonAccessDeck
